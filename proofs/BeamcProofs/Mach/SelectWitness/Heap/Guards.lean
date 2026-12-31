import BeamcProofs.Mach.SelectWitness.Fixtures
import BeamcProofs.Mach.SelectChecks
import BeamcProofs.Mach.SelectConvert
import BeamcProofs.Mach.SelectHeap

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

private def redsFixture : mach.Sel :=
  { fixtureState [.I64, .I64, .I64] [.I64] (.RedsCheck 1#u32) (by scalar_tac) (by scalar_tac) with
    det := ⟨1#usize, fixtureVec [0#u32, 0#u32], fixtureVec [], fixtureVec [0#u32, 0#u32], fixtureVec [],
      fixtureVec [0#u32, 0#u32], fixtureVec []⟩ }

private def redsFixtureOption : Option mach.Sel :=
  match Aeneas.Std.Option.ofResult (mach.sel_instr redsFixture (.RedsCheck 1#u32)) with
  | some (.Ok (), out) => some out
  | _ => none

private theorem redsFixtureSucceeds : redsFixtureOption.isSome := by
  rcases System.Platform.numBits_eq with h | h <;> conv_lhs => cbv

private def redsFixtureOut := redsFixtureOption.get redsFixtureSucceeds

private theorem redsFixtureRun : mach.sel_instr redsFixture (.RedsCheck 1#u32) = ok (.Ok (), redsFixtureOut) := by
  apply resultOfSome
  have ready : redsFixtureOption = some redsFixtureOut := by simp [redsFixtureOut]
  unfold redsFixtureOption at ready
  split at ready
  · rename_i out found
    rw [Option.some.inj ready] at found
    exact found
  · contradiction

/-- A real selected reduction check starting at seven reductions spends one
    reduction and falls through to the next hot instruction. -/
theorem select_reds_fixture (m : MState) (tail : List mach.MachOp) (entry : m.pc = 0) (budget : m.regs 14 = 7#64) :
    ∃ finish, Star (machLTS (redsFixtureOut.ops.val ++ tail)) m [] finish ∧
      finish.pc = redsFixtureOut.ops.val.length ∧ finish.regs 14 = 6#64 ∧
      finish.mem = m.mem ∧ (∀ r, r ≠ 14 → finish.regs r = m.regs r) ∧
      redsFixtureOut.in_cold = false := by
  have reds : redsFixture.ri.reds = 14#u8 := by
    simp [redsFixture, fixtureState, answerBlockSel, mach.X86_REGS]
  have enough : (m.regs redsFixture.ri.reds.val).sle
      ((if (1#u32 : U32) > 4095#u32 then 4095#i32 else UScalar.hcast .I32 1#u32).bv.signExtend 64) = false := by
    rw [reds]
    change (m.regs 14).sle _ = false
    rw [budget]
    decide
  obtain ⟨finish, run, atFinish, debit, mem, regs, mode⟩ :=
    reds_check_fast_path (tail := tail) rfl (.inl rfl) redsFixtureRun entry (by rw [reds]; unfold Sim.IsGpr; decide) enough
  rw [reds] at debit
  change finish.regs 14 = m.regs 14 - _ at debit
  rw [budget] at debit
  have r14 : redsFixture.ri.reds.val = 14 := by rw [reds]; decide
  rw [r14] at regs
  exact ⟨finish, run, atFinish, debit.trans (by decide), mem, regs, mode⟩


private def heapFixture : mach.Sel :=
  { fixtureState [.I64, .I64, .I64] [.I64] (.HeapCheck 1#u32) (by scalar_tac) (by scalar_tac) with
    det := redsFixture.det }

private def heapFixtureOption : Option mach.Sel :=
  match Aeneas.Std.Option.ofResult (mach.sel_instr heapFixture (.HeapCheck 1#u32)) with
  | some (.Ok (), out) => some out
  | _ => none

private theorem heapFixtureSucceeds : heapFixtureOption.isSome := by
  rcases System.Platform.numBits_eq with h | h <;> conv_lhs => cbv

private def heapFixtureOut := heapFixtureOption.get heapFixtureSucceeds

private theorem heapFixtureRun :
    mach.sel_instr heapFixture (.HeapCheck 1#u32) = ok (.Ok (), heapFixtureOut) := by
  apply resultOfSome
  have ready : heapFixtureOption = some heapFixtureOut := by simp [heapFixtureOut]
  unfold heapFixtureOption at ready
  split at ready
  · rename_i out found
    rw [Option.some.inj ready] at found
    exact found
  · contradiction

private theorem heapFixtureBytes : 8#i32 * UScalar.hcast .I32 (1#u32 : U32) = ok 8#i32 := by
  conv_lhs => cbv
  rfl

/-- A one-word production heap check separates the available-heap and GC paths
    using the process context's actual heap limit. -/
theorem select_heap_fixture (m : MState) (entry : m.pc = 0) :
    let code := heapFixtureOut.ops.val ++ heapFixtureOut.cold.val
    (∃ slow back, heapFixtureOut.ops.val =
      heapCheckPrep heapFixture.ri 8#i32 ++ [.Jcc .Ugt slow, .Label back]) ∧
    (heapCheckExceeds heapFixture.ri 8#i32 m = false →
      ∃ next, Star (machLTS code) m [] next ∧ next.pc = heapFixtureOut.ops.val.length ∧
        next.mem = m.mem ∧ (∀ r, r ≠ 10 → r ≠ 11 → next.regs r = m.regs r) ∧
        heapFixtureOut.in_cold = false) ∧
    (heapCheckExceeds heapFixture.ri 8#i32 m = true →
      ∃ next slow back point, ∃ setup restores : List mach.MachOp, Star (machLTS code) m [] next ∧
        LabelAt code slow next.pc ∧
        code[next.pc + 1 + setup.length]? = some (.CallRt .GcAlloc point) ∧
        code[next.pc + 1 + setup.length + 1 + restores.length]? = some (.Jmp back) ∧
        LabelAt code back (heapFixtureOut.ops.val.length - 1) ∧
        heapFixtureOut.cold.val = heapFixture.cold.val ++ [.Label slow] ++ setup ++
          [.CallRt .GcAlloc point] ++ restores ++ [.Jmp back]) := by
  dsimp only
  have heapRetained : RetainedHeapCheck heapFixture 1#u32 := ⟨by fixture_run, by decide⟩
  have selected := sel_instr_heap_check rfl heapRetained heapFixtureRun
  obtain ⟨bytes, slow, back, _, _, _, amount, hotRows, _, _⟩ := selected
  have defBytes := Result.ok_injective (amount.symm.trans heapFixtureBytes)
  subst bytes
  have ri : heapFixture.ri = mach.X86_REGS := rfl
  have heap : Sim.IsGpr heapFixture.ri.heap := by
    rw [ri]
    unfold Sim.IsGpr mach.X86_REGS
    decide
  have ctx : Sim.IsGpr heapFixture.ri.ctx := by
    rw [ri]
    unfold Sim.IsGpr mach.X86_REGS
    decide
  have s0 : Sim.IsGpr heapFixture.ri.s0 := by
    rw [ri]
    unfold Sim.IsGpr mach.X86_REGS
    decide
  have s1 : Sim.IsGpr heapFixture.ri.s1 := by
    rw [ri]
    unfold Sim.IsGpr mach.X86_REGS
    decide
  have distinct : heapFixture.ri.s0.val ≠ heapFixture.ri.s1.val := by
    rw [ri]
    unfold mach.X86_REGS
    decide
  have ctxPreserved : heapFixture.ri.ctx.val ≠ heapFixture.ri.s0.val := by
    rw [ri]
    unfold mach.X86_REGS
    decide
  refine ⟨⟨slow, back, hotRows⟩, ?_, ?_⟩
  · intro enough
    obtain ⟨next, trace, pc, mem, regs, mode⟩ := heap_check_fast_path (tail := heapFixtureOut.cold.val)
      rfl heapRetained heapFixtureRun heapFixtureBytes entry heap ctx s0 s1 distinct ctxPreserved enough
    have t0 : heapFixture.ri.s0.val = 10 := by rw [ri]; unfold mach.X86_REGS; decide
    have t1 : heapFixture.ri.s1.val = 11 := by rw [ri]; unfold mach.X86_REGS; decide
    rw [t0, t1] at regs
    exact ⟨next, trace, pc, mem, regs, mode⟩
  · intro full
    obtain ⟨next, slow, back, point, setup, restores, trace, _, labelAt, callAt, jumpAt, backAt, coldRows⟩ :=
      heap_check_cold_path rfl heapRetained heapFixtureRun heapFixtureBytes entry
        heap ctx s0 s1 distinct ctxPreserved full
    exact ⟨next, slow, back, point, setup, restores, trace, labelAt, callAt, jumpAt, backAt, coldRows⟩

/-- With a zero reductions budget, the selected one-unit debit reaches the
    cold Yield entry with its safepoint and return-to-hot jump. -/
theorem select_reds_cold_fixture (m : MState) (entry : m.pc = 0) (budget : m.regs 14 = 0#64) :
    let code := redsFixtureOut.ops.val ++ redsFixtureOut.cold.val
    ∃ next slow back point, ∃ setup restores : List mach.MachOp, Star (machLTS code) m [] next ∧
      LabelAt code slow next.pc ∧ code[next.pc + 1 + setup.length]? = some (.CallRt .Yield point) ∧
      code[next.pc + 1 + setup.length + 1 + restores.length]? = some (.Jmp back) ∧
      LabelAt code back (redsFixtureOut.ops.val.length - 1) ∧
      redsFixtureOut.cold.val = redsFixture.cold.val ++ [.Label slow] ++ setup ++
        [.CallRt .Yield point] ++ restores ++ [.Jmp back] := by
  dsimp only
  have reds : redsFixture.ri.reds = 14#u8 := by
    simp [redsFixture, fixtureState, answerBlockSel, mach.X86_REGS]
  have spent : (m.regs redsFixture.ri.reds.val).sle
      ((if (1#u32 : U32) > 4095#u32 then 4095#i32 else UScalar.hcast .I32 1#u32).bv.signExtend 64) = true := by
    rw [reds]
    change (m.regs 14).sle _ = true
    rw [budget]
    decide
  obtain ⟨next, slow, back, point, setup, restores, trace, _, atLabel, atCall, atJump, backAt, coldRows⟩ :=
    reds_check_cold_path rfl (.inl rfl) redsFixtureRun entry (by rw [reds]; unfold Sim.IsGpr; decide) spent
  exact ⟨next, slow, back, point, setup, restores, trace, atLabel, atCall, atJump, backAt, coldRows⟩

private def guardedConstructorStart (op : ssa.SsaInstr) (ty : ssa.ValType) (words : U32) :
    mach.Sel :=
  let s := fixtureState [ty, ty, .Term] [.Term] op (by scalar_tac) (by scalar_tac)
  let body := { block with
    params := fixtureVec [0#u32, 1#u32]
    instrs := fixtureVec [.HeapCheck words, op]
    term := .Return (fixtureVec [2#u32]) }
  { s with f := { s.f with blocks := fixtureVec [body] }, det := redsFixture.det }

private def guardedCons : ssa.SsaInstr := .MakeCons 2#u32 0#u32 1#u32

private def guardedBox : ssa.SsaInstr := .BoxI64 2#u32 0#u32

private def guardedChoices (s : mach.Sel) (words : U32) (op : ssa.SsaInstr) :
    Option (mach.Sel × mach.Sel) :=
  match Aeneas.Std.Option.ofResult (mach.sel_instr s (.HeapCheck words)) with
  | some (.Ok (), after) =>
    match Aeneas.Std.Option.ofResult (mach.sel_instr after op) with
    | some (.Ok (), out) => some (after, out)
    | _ => none
  | _ => none

private theorem guardedChoices_run {s after out : mach.Sel} {words : U32} {op : ssa.SsaInstr}
    (choice : guardedChoices s words op = some (after, out)) :
    mach.sel_instr s (.HeapCheck words) = ok (.Ok (), after) ∧
      mach.sel_instr after op = ok (.Ok (), out) := by
  unfold guardedChoices at choice
  split at choice
  · rename_i checked hcheck
    split at choice
    · rename_i built hbuild
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj choice)
      exact ⟨resultOfSome hcheck, resultOfSome hbuild⟩
    · contradiction
  · contradiction

private def guardedConsChoice := guardedChoices (guardedConstructorStart guardedCons .Term 2#u32) 2#u32 guardedCons

private theorem guardedConsSucceeds : guardedConsChoice.isSome := by fixture_run

private def guardedConsOut := guardedConsChoice.get guardedConsSucceeds

private def guardedConsOps : List mach.MachOp :=
  [.Store 6#u8 13#u8 0#i32, .Store 2#u8 13#u8 8#i32, .Lea 0#u8 13#u8 1#i32, .AluRI .Add 13#u8 16#i32]

/-- From the real heap guard, two terms in registers are stored at the same
    heap cursor and the cons pointer and bumped cursor are observable. -/
theorem select_heap_then_cons_fixture (m : MState) (entry : m.pc = 0)
    (enough : heapCheckExceeds mach.X86_REGS 16#i32 m = false) :
    ∃ finish, Star (machLTS (guardedConsOut.2.ops.val ++ guardedConsOut.2.cold.val)) m [] finish ∧
      finish.pc = guardedConsOut.2.ops.val.length ∧
      finish.regs 0 = m.regs 13 + 1#64 ∧ finish.regs 13 = m.regs 13 + 16#64 ∧
      finish.mem = (m.mem.write64 (m.regs 13) (m.regs 6)).write64 (m.regs 13 + 8#64) (m.regs 2) := by
  have chosen : guardedConsChoice = some guardedConsOut := by simp [guardedConsOut]
  obtain ⟨check, choose⟩ := guardedChoices_run (show guardedConsChoice =
    some (guardedConsOut.1, guardedConsOut.2) from chosen)
  have rows : guardedConsOut.2.ops.val = guardedConsOut.1.ops.val ++ guardedConsOps := by fixture_run
  have mode : guardedConsOut.2.in_cold = false := by fixture_run
  have amount : 8#i32 * UScalar.hcast .I32 (2#u32 : U32) = ok 16#i32 := by fixture_run
  obtain ⟨heap, ctx, s0, s1, distinct, ctxPreserved⟩ := guarded_x86_registers
  have retained : RetainedHeapCheck (guardedConstructorStart guardedCons .Term 2#u32) 2#u32 :=
    ⟨by fixture_run, by decide⟩
  obtain ⟨_, _, finish, trace, pc, effect⟩ := heap_check_then_instruction (tail := guardedConsOut.2.cold.val)
    (Q := fun last => last.regs 0 = m.regs 13 + 1#64 ∧ last.regs 13 = m.regs 13 + 16#64 ∧
      last.mem = (m.mem.write64 (m.regs 13) (m.regs 6)).write64 (m.regs 13 + 8#64) (m.regs 2))
    rfl retained check amount entry heap ctx s0 s1 distinct ctxPreserved enough choose rows mode (by
      intro mid mem regs
      have hp := regs 13
        (by unfold guardedConstructorStart fixtureState answerBlockSel mach.X86_REGS; decide)
        (by unfold guardedConstructorStart fixtureState answerBlockSel mach.X86_REGS; decide)
      have fst := regs 6
        (by unfold guardedConstructorStart fixtureState answerBlockSel mach.X86_REGS; decide)
        (by unfold guardedConstructorStart fixtureState answerBlockSel mach.X86_REGS; decide)
      have snd := regs 2
        (by unfold guardedConstructorStart fixtureState answerBlockSel mach.X86_REGS; decide)
        (by unfold guardedConstructorStart fixtureState answerBlockSel mach.X86_REGS; decide)
      obtain ⟨written, tagged, bumped⟩ := make_cons_register_effect mid 6#u8 2#u8 13#u8 0#u8 (by decide)
      refine ⟨by simp [guardedConsOps, FragmentFallsThrough, FallsThrough, Sim.IsGpr],
        tagged.trans ?_, bumped.trans ?_, written.trans ?_⟩
      · rw [show (13#u8 : U8).val = 13 by decide, hp]
      · rw [show (13#u8 : U8).val = 13 by decide, hp]
      · rw [show (13#u8 : U8).val = 13 by decide, show (6#u8 : U8).val = 6 by decide,
          show (2#u8 : U8).val = 2 by decide, hp, fst, snd, mem])
  exact ⟨finish, trace, pc, effect⟩

private def guardedBoxChoice := guardedChoices (guardedConstructorStart guardedBox .I64 2#u32) 2#u32 guardedBox

private theorem guardedBoxSucceeds : guardedBoxChoice.isSome := by fixture_run

private def guardedBoxOut := guardedBoxChoice.get guardedBoxSucceeds

private def guardedBoxOps : List mach.MachOp :=
  [.MovRR 10#u8 6#u8] ++ boxSmallOps 10#u8 11#u8 3#u32 4#u32 ++ [.MovRR 0#u8 10#u8]

/-- A real BoxI64 after the heap check takes the small-integer arm for 42,
    preserves the heap, and returns the shared tagged representation. -/
theorem select_heap_then_box_fixture (m : MState) (entry : m.pc = 0)
    (word : m.regs 6 = 42#64)
    (enough : heapCheckExceeds mach.X86_REGS 16#i32 m = false) :
    ∃ finish, Star (machLTS (guardedBoxOut.2.ops.val ++ guardedBoxOut.2.cold.val)) m [] finish ∧
      finish.pc = guardedBoxOut.2.ops.val.length ∧
      finish.regs 0 = 687#64 ∧ finish.regs 13 = m.regs 13 ∧ finish.mem = m.mem := by
  have chosen : guardedBoxChoice = some guardedBoxOut := by simp [guardedBoxOut]
  obtain ⟨check, choose⟩ := guardedChoices_run (show guardedBoxChoice =
    some (guardedBoxOut.1, guardedBoxOut.2) from chosen)
  have rows : guardedBoxOut.2.ops.val = guardedBoxOut.1.ops.val ++ guardedBoxOps := by fixture_run
  have mode : guardedBoxOut.2.in_cold = false := by fixture_run
  have amount : 8#i32 * UScalar.hcast .I32 (2#u32 : U32) = ok 16#i32 := by fixture_run
  obtain ⟨heap, ctx, s0, s1, distinct, ctxPreserved⟩ := guarded_x86_registers
  have retained : RetainedHeapCheck (guardedConstructorStart guardedBox .I64 2#u32) 2#u32 :=
    ⟨by fixture_run, by decide⟩
  obtain ⟨_, _, finish, trace, pc, effect⟩ := heap_check_then_instruction
    (tail := guardedBoxOut.2.cold.val)
    (Q := fun last => last.regs 0 = 687#64 ∧ last.regs 13 = m.regs 13 ∧ last.mem = m.mem)
    rfl retained check amount entry heap ctx s0 s1 distinct ctxPreserved enough choose rows mode (by
      intro mid mem regs
      have hp := regs 13
        (by unfold guardedConstructorStart fixtureState answerBlockSel mach.X86_REGS; decide)
        (by unfold guardedConstructorStart fixtureState answerBlockSel mach.X86_REGS; decide)
      have value : mid.regs 6 = 42#64 := (regs 6
        (by unfold guardedConstructorStart fixtureState answerBlockSel mach.X86_REGS; decide)
        (by unfold guardedConstructorStart fixtureState answerBlockSel mach.X86_REGS; decide)).trans word
      constructor
      · simp [guardedBoxOps, boxSmallOps, FragmentFallsThrough, FallsThrough, Sim.IsGpr,
          effOp, Sim.effCmp, Sim.cmpCond, Sim.shiftVal, MState.shift_regs, MState.shift_flags, MState.shift_mulOverflow, MState.adv,
          MState.set, MState.setFlags, MState.condition, value]
      · simp [guardedBoxOps, boxSmallOps, fragmentState, effOp, Sim.effCmp, Sim.shiftVal,
          Sim.effAluRI, Sim.effAluRI3, Sim.aluVal, MState.shift_regs, MState.shift_flags, MState.shift_mulOverflow, MState.adv,
          MState.set, MState.setFlags, mem, hp, value])
  exact ⟨finish, trace, pc, effect⟩

end BeamcProofs.Mach.SelectRefinement
