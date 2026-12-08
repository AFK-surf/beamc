import BeamcProofs.Mach.SelectWitness.Subtract.Inputs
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

open BeamcProofs.Sim (MState MachStep LabelAt machLTS cmpCond aluVal aluFlags)
open BeamcProofs.Spec.Mach (Star)

theorem stepQuiet {code : List mach.MachOp} {m next last : MState}
    (step : MachStep code m next) (rest : Star (machLTS code) next [] last) :
    Star (machLTS code) m [] last :=
  Star.step (e := none) ⟨rfl, step⟩ rest

def subtractBlockStart : mach.Sel :=
  { answerBlockSel with
    prog := subtractProgram, f := subtractFunc, locs := subtractFinalLocs, plan := subtractPlan
    ops := alloc.vec.Vec.from [.FrameEnter 8#u32, .MovRR 1#u8 7#u8, .MovRR 0#u8 6#u8]
      (by scalar_tac)
    next_label := 3#u32, compact_cold := false }

def subtractSafepointRows : Slice U32 :=
  Slice.from [0#u32, 0#u32, 0#u32, 0#u32] (by scalar_tac)

private def subtractRawOrder : List Usize := [0#usize, 2#usize, 1#usize]

def subtractBlockCode : List mach.MachOp :=
  [.FrameEnter 8#u32, .MovRR 1#u8 7#u8, .MovRR 0#u8 6#u8, .Label 0#u32,
    .CmpRI 1#u8 0#i32, .Jcc .Ne 1#u32,
    .Label 2#u32, .FrameExit 8#u32, .Ret, .Label 1#u32,
    .AluRR .Sub 0#u8 2#u8, .FrameExit 8#u32, .Ret]

private def subtractBlockRun : Result (core.result.Result mach.Sel BeamcCore.Opt.CompileError) :=
  mach.select_function_blocks subtractBlockStart subtractLive subtractSafepointRows 0#usize

theorem subtractBlockCodeRun :
    (do
      let selected ← subtractBlockRun
      match selected with
      | .Ok out => ok (some out.ops.val)
      | .Err _ => ok none) = ok (some subtractBlockCode) := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl

private def subtractOrder : Slice Usize :=
  Slice.from subtractRawOrder (by simp [subtractRawOrder]; scalar_tac)

private def subtractEmit (state : mach.SelectionState) (b : Usize) (next : U32) :=
  mach.emit_selection_block subtractProgram subtractFunc subtractBlockStart.nothrow
    state subtractLive b next 0#u32 0#u32

private def subtractState0 : mach.SelectionState :=
  (Aeneas.Std.Option.ofResult (mach.Sel.into_state subtractBlockStart)).get (by rfl)

private def subtractState1 : mach.SelectionState :=
  { subtractState0 with
    ops := fixtureVec (subtractBlockCode.take 6) (by change 6 ≤ Usize.max; scalar_tac)
    det := ⟨0#usize, fixtureVec [0#u32, 3#u32], fixtureVec [0#u32, 1#u32, 2#u32],
      fixtureVec [0#u32], fixtureVec [], fixtureVec [0#u32], fixtureVec []⟩
    next_block := 2#u32 }

private def subtractState2 : mach.SelectionState :=
  { subtractState1 with
    ops := fixtureVec (subtractBlockCode.take 9) (by change 9 ≤ Usize.max; scalar_tac)
    det := ⟨0#usize, fixtureVec [0#u32, 1#u32], fixtureVec [1#u32],
      fixtureVec [0#u32], fixtureVec [], fixtureVec [0#u32], fixtureVec []⟩
    cur_b := 2#usize
    next_block := 1#u32 }

def subtractLastBlockLive : lower_rt.BlockLive :=
  ⟨1#usize, fixtureVec [0#u32, 1#u32, 3#u32], fixtureVec [3#u32, 1#u32, 2#u32],
    fixtureVec [0#u32, 1#u32], fixtureVec [3#u32], fixtureVec [0#u32, 0#u32], fixtureVec []⟩

private def subtractState3 : mach.SelectionState :=
  { subtractState2 with
    ops := fixtureVec subtractBlockCode (by change 13 ≤ Usize.max; scalar_tac)
    det := subtractLastBlockLive
    cur_b := 1#usize
    cur_k := 1#usize
    next_block := core.num.U32.MAX }

private theorem subtractEmit0 :
    subtractEmit subtractState0 0#usize 2#u32 = ok (subtractState1, .Ok true) := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> conv_rhs => cbv

private theorem subtractEmit1 :
    subtractEmit subtractState1 2#usize 1#u32 = ok (subtractState2, .Ok true) := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> conv_rhs => cbv

private theorem subtractEmit2 :
    subtractEmit subtractState2 1#usize core.num.U32.MAX = ok (subtractState3, .Ok true) := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> conv_rhs => cbv

private theorem subtractState1Rows : subtractState1.in_cold = false ∧
    subtractState1.ops.val = subtractState0.ops.val ++
      [.Label 0#u32, .CmpRI 1#u8 0#i32, .Jcc .Ne 1#u32] := ⟨rfl, rfl⟩

private theorem subtractState2Rows : subtractState2.in_cold = false ∧
    subtractState2.ops.val = subtractState1.ops.val ++
      [.Label 2#u32, .FrameExit 8#u32, .Ret] := ⟨rfl, rfl⟩

private theorem subtractState3Rows : subtractState3.in_cold = false ∧
    subtractState3.ops.val = subtractState2.ops.val ++
      [.Label 1#u32, .AluRR .Sub 0#u8 2#u8, .FrameExit 8#u32, .Ret] := ⟨rfl, rfl⟩

private def subtractBlockInvariant (s : mach.SelectionState) (i : Usize) : Prop :=
  i = 0#usize ∧ s = subtractState0 ∨ i = 1#usize ∧ s = subtractState1 ∨
    i = 2#usize ∧ s = subtractState2 ∨ i = 3#usize ∧ s = subtractState3

private theorem subtractCast0 : UScalar.cast .U32 (0#usize : Usize) = 0#u32 := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq]
  rfl

private theorem subtractCast1 : UScalar.cast .U32 (1#usize : Usize) = 1#u32 := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq]
  rfl

private theorem subtractCast2 : UScalar.cast .U32 (2#usize : Usize) = 2#u32 := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq]
  rfl

private theorem subtractIndexAdd (i j : Usize) (val : j.val = i.val + 1) (_inRange : i.val < 3 := by decide) :
    i + 1#usize = ok j := by
  have spec := UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac)
  cases added : (i + 1#usize : Result Usize) with
  | ret x =>
    rw [added] at spec
    have out := (WP.spec_ok x).mp spec
    exact congrArg ok (UScalar.eq_of_val_eq (by scalar_tac))
  | vis e f => rw [added] at spec; exact ((WP.spec_vis e f).mp spec).elim
  | div => rw [added] at spec; exact (WP.spec_div.mp spec).elim

private theorem subtractNext0 : mach.next_layout_block subtractOrder 0#usize = ok 2#u32 := by
  have inside : (1 : Nat) < subtractOrder.val.length := by decide
  have index := BeamcProofs.Sim.slice_index_ok' subtractOrder 1#usize 2#usize rfl
  simp [mach.next_layout_block, subtractIndexAdd 0#usize 1#usize rfl, bind_ok,
    inside, index, subtractCast2]

private theorem subtractNext1 : mach.next_layout_block subtractOrder 1#usize = ok 1#u32 := by
  have inside : (2 : Nat) < subtractOrder.val.length := by decide
  have index := BeamcProofs.Sim.slice_index_ok' subtractOrder 2#usize 1#usize rfl
  simp [mach.next_layout_block, subtractIndexAdd 1#usize 2#usize rfl, bind_ok,
    inside, index, subtractCast1]

private theorem subtractNext2 : mach.next_layout_block subtractOrder 2#usize = ok core.num.U32.MAX := by
  have stop : ¬ (3 : Nat) < subtractOrder.val.length := by decide
  simp [mach.next_layout_block, subtractIndexAdd 2#usize 3#usize rfl, bind_ok,
    stop]

private theorem subtractOrderedStep :
    OrderedBlockStep subtractProgram subtractFunc subtractBlockStart.nothrow subtractLive
      subtractOrder subtractSafepointRows subtractBlockInvariant := by
  intro state next i i' b nextBlock first last success inv within atIndex layout atFirst atLast run advance
  have consume : ∀ {priorState expectedState : mach.SelectionState} {j j' block nextIndex : Usize} {nextLabel : U32},
      Slice.index_usize subtractOrder j = ok block →
      mach.next_layout_block subtractOrder j = ok nextLabel →
      (j + 1#usize : Result Usize) = ok j' →
      (block + 1#usize : Result Usize) = ok nextIndex →
      Slice.index_usize subtractSafepointRows block = ok 0#u32 →
      Slice.index_usize subtractSafepointRows nextIndex = ok 0#u32 →
      subtractEmit priorState block nextLabel = ok (expectedState, .Ok true) →
      i = j → state = priorState → b = block ∧ nextBlock = nextLabel ∧ i' = j' ∧ next = expectedState := by
    intro priorState expectedState j j' block nextIndex nextLabel idx label step nextIdx safepoint endPoint emitted eqi eqs
    subst i
    subst state
    have eqb := Result.ok_injective (atIndex.symm.trans idx)
    have eql := Result.ok_injective (layout.symm.trans label)
    have eqj := Result.ok_injective (advance.symm.trans step)
    subst b
    have eqf := Result.ok_injective (atFirst.symm.trans safepoint)
    subst nextBlock
    subst first
    obtain ⟨endId, endInc, atEnd⟩ := atLast
    have eqEnd := Result.ok_injective (endInc.symm.trans nextIdx)
    subst endId
    have eqLast := Result.ok_injective (atEnd.symm.trans endPoint)
    subst last
    have eqOut := Result.ok_injective (run.symm.trans emitted)
    exact ⟨rfl, rfl, eqj, congrArg Prod.fst eqOut⟩
  rcases inv with ⟨hi, hs⟩ | ⟨hi, hs⟩ | ⟨hi, hs⟩ | ⟨hi, hs⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := consume
      (BeamcProofs.Sim.slice_index_ok' _ _ _ rfl) subtractNext0
      (subtractIndexAdd 0#usize 1#usize rfl) (subtractIndexAdd 0#usize 1#usize rfl)
      (BeamcProofs.Sim.slice_index_ok' _ _ _ rfl) (BeamcProofs.Sim.slice_index_ok' _ _ _ rfl)
      subtractEmit0 hi hs
    refine ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), subtractState1Rows.1, [.CmpRI 1#u8 0#i32, .Jcc .Ne 1#u32], ?_⟩
    rw [hs, subtractCast0]
    simpa only [List.append_assoc, List.singleton_append] using subtractState1Rows.2
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := consume
      (BeamcProofs.Sim.slice_index_ok' _ _ _ rfl) subtractNext1
      (subtractIndexAdd 1#usize 2#usize rfl) (subtractIndexAdd 2#usize 3#usize rfl)
      (BeamcProofs.Sim.slice_index_ok' _ _ _ rfl) (BeamcProofs.Sim.slice_index_ok' _ _ _ rfl)
      subtractEmit1 hi hs
    refine ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), subtractState2Rows.1, [.FrameExit 8#u32, .Ret], ?_⟩
    rw [hs, subtractCast2]
    simpa only [List.append_assoc, List.singleton_append] using subtractState2Rows.2
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := consume
      (BeamcProofs.Sim.slice_index_ok' _ _ _ rfl) subtractNext2
      (subtractIndexAdd 2#usize 3#usize rfl) (subtractIndexAdd 1#usize 2#usize rfl)
      (BeamcProofs.Sim.slice_index_ok' _ _ _ rfl) (BeamcProofs.Sim.slice_index_ok' _ _ _ rfl)
      subtractEmit2 hi hs
    refine ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), subtractState3Rows.1, [.AluRR .Sub 0#u8 2#u8, .FrameExit 8#u32, .Ret], ?_⟩
    rw [hs, subtractCast1]
    simpa only [List.append_assoc, List.singleton_append] using subtractState3Rows.2
  · rw [hi] at within
    change (3#usize : Usize) < 3#usize at within
    exact (lt_irrefl _ within).elim

private def subtractLayoutVector : alloc.vec.Vec Usize :=
  alloc.vec.Vec.from subtractRawOrder (by simp [subtractRawOrder]; scalar_tac)

private def subtractElisionMarks : alloc.vec.Vec Bool :=
  alloc.vec.Vec.from [false, false, false] (by scalar_tac)

private theorem subtractLayoutRead :
    mach.block_layout subtractBlockStart.f subtractBlockStart.leaf_skip subtractBlockStart.elide_leaf =
      ok subtractLayoutVector := by
  apply resultOfSome
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> conv_rhs => cbv

private theorem subtractMarksRead :
    alloc.vec.Vec.resize core.clone.CloneBool (alloc.vec.Vec.new Bool) subtractBlockStart.f.blocks.len false =
      ok subtractElisionMarks := by
  apply resultOfSome
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> conv_rhs => cbv

private theorem subtractPlanRead :
    mach.select_function_blocks_loop0 subtractPlan subtractBlockStart.leaf_skip subtractSafepointRows
      subtractFunc.id subtractFunc.mod_atom subtractFunc.fun_atom subtractFunc.arity subtractFunc.conv
      subtractFunc.param_types subtractFunc.ret_types subtractFunc.blocks subtractFunc.val_types
      subtractLayoutVector subtractElisionMarks 0#usize = ok (subtractPlan, subtractElisionMarks) := by
  apply resultOfSome
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> conv_rhs => cbv

private theorem subtractFilterRead :
    mach.select_function_blocks_loop1 subtractLayoutVector subtractElisionMarks
      (alloc.vec.Vec.with_capacity Usize subtractLayoutVector.len) 0#usize = ok subtractLayoutVector := by
  apply resultOfSome
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> conv_rhs => cbv

private theorem subtractLayoutResolved {filtered : Slice Usize} {entry : mach.SelectionState}
    (receipt : FunctionBlockLayout subtractBlockStart subtractSafepointRows filtered entry) :
    filtered = subtractOrder ∧ entry = subtractState0 := by
  obtain ⟨order, filteredVec, marks, elided, plan, horder, hmarks, hplan, hfilter, hentry, hfiltered⟩ := receipt
  have orderEq := Result.ok_injective (horder.symm.trans subtractLayoutRead)
  have marksEq := Result.ok_injective (hmarks.symm.trans subtractMarksRead)
  subst order
  subst marks
  have planMark := Result.ok_injective (hplan.symm.trans subtractPlanRead)
  have planEq : plan = subtractPlan := congrArg Prod.fst planMark
  have elidedEq : elided = subtractElisionMarks := congrArg Prod.snd planMark
  subst plan
  subst elided
  have filteredEq := Result.ok_injective (hfilter.symm.trans subtractFilterRead)
  subst filteredVec
  have entryEq := Result.ok_injective (hentry.symm.trans (show
    mach.Sel.into_state subtractBlockStart = ok subtractState0 from rfl))
  exact ⟨hfiltered.symm.trans rfl, entryEq⟩

private theorem subtractBlockIndex (b : Usize) (inside : b < subtractFunc.blocks.len) :
    b = 0#usize ∨ b = 1#usize ∨ b = 2#usize := by
  change b.val < 3 at inside
  rcases show b.val = 0 ∨ b.val = 1 ∨ b.val = 2 by omega with hb | hb | hb
  · exact Or.inl (UScalar.eq_of_val_eq hb)
  · exact Or.inr (Or.inl (UScalar.eq_of_val_eq hb))
  · exact Or.inr (Or.inr (UScalar.eq_of_val_eq hb))

private theorem subtractLayoutCoverage (b : Usize) (inside : b < subtractFunc.blocks.len) :
    ∃ j : Nat, subtractOrder.val[j]? = some b := by
  rcases subtractBlockIndex b inside with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨1, rfl⟩

theorem subtractBlockLabels {label : U32} {pc : Nat}
    (atLabel : LabelAt subtractBlockCode label pc) :
    (pc = 3 ∧ label = 0#u32) ∨ (pc = 6 ∧ label = 2#u32) ∨ (pc = 9 ∧ label = 1#u32) := by
  have bound := BeamcProofs.Sim.getSome_lt atLabel
  change pc < 13 at bound
  interval_cases pc <;> simp [LabelAt, subtractBlockCode] at atLabel ⊢ <;>
    exact atLabel.symm

private theorem subtractBlockLabelsUnique (pc pc' : Nat) (label : U32)
    (atLabel : LabelAt subtractBlockCode label pc)
    (atLabel' : LabelAt subtractBlockCode label pc') : pc = pc' := by
  rcases subtractBlockLabels atLabel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases subtractBlockLabels atLabel' with ⟨rfl, tag⟩ | ⟨rfl, tag⟩ | ⟨rfl, tag⟩ <;>
    first | rfl | contradiction

private def subtractDestination (taken : Bool) : Usize :=
  if taken then 1#usize else 2#usize

private def subtractEdge (blk : ssa.SsaBlock) (taken : Bool) (dst : Usize) (after : Bool) :=
  blk = subtractEntry ∧ dst = subtractDestination taken ∧ after = taken

private def subtractRelated (left right : BitVec 64) (_ : Usize) (taken : Bool) (m : MState) : Prop :=
  taken = decide (m.regs 1 ≠ 0#64) ∧ m.regs 0 = left ∧ m.regs 2 = right

private theorem subtractDispatch {left right : BitVec 64} (taken : Bool) (m : MState)
    (initial : subtractRelated left right 0#usize taken m) (labelPC : m.pc = 3) :
    ∃ next, Star (machLTS subtractBlockCode) m [] next ∧
      subtractRelated left right (subtractDestination taken) taken next ∧
      LabelAt subtractBlockCode (UScalar.cast .U32 (subtractDestination taken)) next.pc := by
  let atCmp := m.adv
  let atBranch := (atCmp.setFlags (some (atCmp.regs 1, 0))).adv
  have labelStep : MachStep subtractBlockCode m atCmp :=
    MachStep.label (by rw [labelPC]; rfl)
  have compare : MachStep subtractBlockCode atCmp atBranch := by
    apply MachStep.cmpRI (a := 1#u8) (imm := 0#i32)
    · show subtractBlockCode[m.pc + 1]? = _
      rw [labelPC]
      rfl
    · unfold BeamcProofs.Sim.IsGpr
      decide
  have atJcc : subtractBlockCode[atBranch.pc]? = some (.Jcc .Ne 1#u32) := by
    show subtractBlockCode[m.pc + 1 + 1]? = _
    rw [labelPC]
    rfl
  have flags : atBranch.condition .Ne = some taken := by
    have takenIf := initial.1
    simp [atBranch, atCmp, MState.condition, MState.adv, MState.setFlags, cmpCond, takenIf]
  cases taken
  · have jump : MachStep subtractBlockCode atBranch atBranch.adv := MachStep.jccNot atJcc flags
    refine ⟨_, stepQuiet labelStep (stepQuiet compare (stepQuiet jump (.refl _))), initial, ?_⟩
    rw [show subtractDestination false = 2#usize from rfl, subtractCast2]
    show LabelAt subtractBlockCode 2#u32 (m.pc + 1 + 1 + 1)
    rw [labelPC]
    rfl
  · let dest := atBranch.goto 9
    have target : LabelAt subtractBlockCode 1#u32 9 := rfl
    have jump : MachStep subtractBlockCode atBranch dest := MachStep.jccTaken atJcc flags target
    refine ⟨dest, stepQuiet labelStep (stepQuiet compare (stepQuiet jump (.refl _))), initial, ?_⟩
    rw [show subtractDestination true = 1#usize from rfl, subtractCast1]
    exact target

private theorem subtractLocalStep {left right : BitVec 64}
    (src dst : Usize × Bool) (row : AlignedBlock subtractFunc subtractBlockCode src.1)
    (m : MState) (edge : subtractEdge row.selected.block src.2 dst.1 dst.2)
    (related : subtractRelated left right src.1 src.2 m) (pc : m.pc = row.selected.before.ops.val.length) :
    ∃ B, BlockRefinement row.selected.entry src.1 row.selected.block row.selected.after
      subtractBlockCode m B (fun _ next => subtractRelated left right dst.1 dst.2 next ∧
        LabelAt subtractBlockCode (UScalar.cast .U32 dst.1) next.pc) := by
  rcases edge with ⟨block, destination, nextTaken⟩
  have srcInside : src.1 < subtractFunc.blocks.len := by
    have read := BeamcProofs.Sim.getSome_lt row.selected.blockAt
    exact read
  have srcZero : src.1 = 0#usize := by
    have atRow := congrArg (Option.map ssa.SsaBlock.id) (row.selected.blockAt.trans (congrArg some block))
    rcases subtractBlockIndex _ srcInside with zero | one | two
    · exact zero
    · rw [one] at atRow
      have : some 1#u32 = some 0#u32 := atRow
      contradiction
    · rw [two] at atRow
      have : some 2#u32 = some 0#u32 := atRow
      contradiction
  have labelAt := row.entryAt
  rw [← pc, srcZero] at labelAt
  rw [subtractCast0] at labelAt
  have labelPC : m.pc = 3 := by
    rcases subtractBlockLabels labelAt with ⟨pos, _⟩ | ⟨_, tag⟩ | ⟨_, tag⟩
    · exact pos
    · exact (by decide : (0#u32 : U32) ≠ 2#u32) tag |>.elim
    · exact (by decide : (0#u32 : U32) ≠ 1#u32) tag |>.elim
  let B := fun (_ : mach.SelectionState) (k : Usize) (mid : MState) => k = 0#usize ∧ mid = m
  refine ⟨B, ?_⟩
  intro fk bound prelude inputs entry _ _ _ _
  refine ⟨⟨m, .refl _, rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro state next k k' mid _ within _ _ _
    rw [block] at within
    change k.val < 0 at within
    omega
  · intro state k k' mid _ within _ _
    rw [block] at within
    change k.val < 0 at within
    omega
  · rintro mid termIn termOut k before ⟨_, same⟩ _ _ _ _
    subst before
    obtain ⟨after, trace, relatedNext, atLabel⟩ := subtractDispatch src.2 m related labelPC
    refine ⟨after, trace, ?_, ?_⟩
    · simpa only [destination, nextTaken] using relatedNext
    · rw [destination]
      exact atLabel

/-- Both source branch edges of the actual three-block function reach their
    corresponding labels in the production block stream. -/
theorem subtract_if_blocks_refine
    (m : MState) (entry : m.pc = 3) {out : mach.Sel}
    (run : mach.select_function_blocks subtractBlockStart subtractLive subtractSafepointRows 0#usize = ok (.Ok out))
    (code : out.ops.val = subtractBlockCode) :
    let taken := decide (m.regs 1 ≠ 0#64)
    (∀ b, b < subtractFunc.blocks.len → Nonempty (AlignedBlock subtractFunc out.ops.val b)) ∧
      ∃ target, Star (machLTS out.ops.val) m [] target ∧
        subtractRelated (m.regs 0) (m.regs 2) (subtractDestination taken) taken target ∧
        LabelAt out.ops.val (UScalar.cast .U32 (subtractDestination taken)) target.pc := by
  let taken := decide (m.regs 1 ≠ 0#64)
  have path : Relation.ReflTransGen (SourceBlockEdge subtractFunc subtractEdge)
      (0#usize, taken) (subtractDestination taken, taken) := by
    apply Relation.ReflTransGen.single
    exact ⟨subtractEntry, rfl, by cases taken <;> change _ < 3#usize <;> decide, rfl, rfl, rfl⟩
  refine select_function_blocks_refines run subtractBlockInvariant ?_ ?_ subtractEdge
    (subtractRelated (m.regs 0) (m.regs 2)) ?_ (first := (0#usize, taken)) (m := m) ?_ path
  · intro filtered initial receipt
    obtain ⟨rfl, rfl⟩ := subtractLayoutResolved receipt
    exact ⟨Or.inl ⟨rfl, rfl⟩, rfl, subtractOrderedStep, subtractLayoutCoverage⟩
  · rw [code]
    exact subtractBlockLabelsUnique
  · rw [code]
    exact fun src dst row before _ edge related atRow =>
      subtractLocalStep src dst row before edge related atRow
  · refine ⟨⟨rfl, rfl, rfl⟩, ?_⟩
    rw [subtractCast0, code, entry]
    rfl

/-- Starting at its selected entry block, the actual three-block function
    reaches the correct return sequence for both branch outcomes. -/
theorem subtract_if_blocks_return (m : MState) (entry : m.pc = 3) :
    ∃ (out : mach.Sel) (last : MState),
      mach.select_function_blocks subtractBlockStart subtractLive subtractSafepointRows 0#usize = ok (.Ok out) ∧
      (∀ b, b < subtractFunc.blocks.len → Nonempty (AlignedBlock subtractFunc out.ops.val b)) ∧
      Star (machLTS out.ops.val) m [] last ∧
      out.ops.val[last.pc]? = some (.FrameExit 8#u32) ∧
      out.ops.val[last.pc + 1]? = some .Ret ∧
      last.regs 0 = if m.regs 1 = 0#64 then m.regs 0 else m.regs 0 - m.regs 2 := by
  obtain ⟨selected, selectedAt, selectedCode⟩ :=
    (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp subtractBlockCodeRun
  cases selected with
  | Err err => cases Result.ok_injective selectedCode
  | Ok out =>
    have code : out.ops.val = subtractBlockCode := Option.some.inj (Result.ok_injective selectedCode)
    obtain ⟨aligned, atTarget, trace, related, labelAt⟩ :=
      subtract_if_blocks_refine m entry selectedAt code
    have trace' : Star (machLTS subtractBlockCode) m [] atTarget :=
      Eq.mp (congrArg (fun ops : List mach.MachOp => Star (machLTS ops) m [] atTarget) code) trace
    rw [code] at labelAt
    let returns (code : List mach.MachOp) (last : MState) :=
      Star (machLTS code) m [] last ∧
      code[last.pc]? = some (.FrameExit 8#u32) ∧ code[last.pc + 1]? = some .Ret ∧
      last.regs 0 = if m.regs 1 = 0#64 then m.regs 0 else m.regs 0 - m.regs 2
    have finish : ∃ last, returns subtractBlockCode last := by
      by_cases zero : m.regs 1 = 0#64
      · have target : LabelAt subtractBlockCode 2#u32 atTarget.pc := by
          simpa [zero, subtractDestination, subtractCast2] using labelAt
        have pc : atTarget.pc = 6 := by
          rcases subtractBlockLabels target with ⟨_, impossible⟩ | ⟨pc, _⟩ | ⟨_, impossible⟩
          · contradiction
          · exact pc
          · contradiction
        let last := atTarget.adv
        have labelStep : MachStep subtractBlockCode atTarget last := MachStep.label target
        refine ⟨last, trace'.trans (stepQuiet labelStep (.refl _)), ?_, ?_, ?_⟩
        · show subtractBlockCode[atTarget.pc + 1]? = _
          rw [pc]
          rfl
        · show subtractBlockCode[atTarget.pc + 1 + 1]? = _
          rw [pc]
          rfl
        · simpa [last, MState.adv, zero] using related.2.1
      · have target : LabelAt subtractBlockCode 1#u32 atTarget.pc := by
          simpa [zero, subtractDestination, subtractCast1] using labelAt
        have pc : atTarget.pc = 9 := by
          rcases subtractBlockLabels target with ⟨_, impossible⟩ | ⟨_, impossible⟩ | ⟨pc, _⟩
          · contradiction
          · contradiction
          · exact pc
        let body := atTarget.adv
        let last := ((body.set 0 (body.regs 0 - body.regs 2)).setFlags
          (some (body.regs 0, body.regs 2))).adv
        have labelStep : MachStep subtractBlockCode atTarget body := MachStep.label target
        have sub : MachStep subtractBlockCode body last := by
          apply MachStep.aluRR (op := .Sub) (d := 0#u8) (s := 2#u8)
          · show subtractBlockCode[atTarget.pc + 1]? = _
            rw [pc]
            rfl
          · unfold BeamcProofs.Sim.IsGpr
            decide
          · unfold BeamcProofs.Sim.IsGpr
            decide
        refine ⟨last, trace'.trans (stepQuiet labelStep (stepQuiet sub (.refl _))), ?_, ?_, ?_⟩
        · show subtractBlockCode[atTarget.pc + 1 + 1]? = _
          rw [pc]
          rfl
        · show subtractBlockCode[atTarget.pc + 1 + 1 + 1]? = _
          rw [pc]
          rfl
        · simp [last, body, MState.adv, MState.set, MState.setFlags, related.2.1, related.2.2, zero]
    obtain ⟨last, finished⟩ := finish
    exact ⟨out, last, selectedAt, aligned,
      Eq.mpr (congrArg (fun ops => returns ops last) code) finished⟩

end BeamcProofs.Mach.SelectRefinement
