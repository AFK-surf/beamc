import BeamcProofs.Sim.BeamToSsa.LiftFrameAdvance

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

private theorem index_some {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (run : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  obtain ⟨inside, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ run
  exact List.getElem?_eq_getElem inside

private theorem clone_stack (stack : alloc.vec.Vec (U32 × U32 × Bool)) :
    alloc.vec.CloneVec.clone (BuiltinClone (U32 × U32 × Bool)) stack = ok stack := by
  obtain ⟨copy, run, equal⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (Slice.clone_spec (s := stack.slice) (clone := (BuiltinClone (U32 × U32 × Bool)).clone) (fun _ _ => rfl))
  subst copy
  unfold alloc.vec.CloneVec.clone
  change Std.bind (Slice.clone (BuiltinClone (U32 × U32 × Bool)).clone stack.slice) _ = _
  rw [run, bind_ok]

/-- Each dispatcher step strictly advances the bytecode cursor, so a walk that
ends at its starting index is empty. -/
theorem emission_steps_index {input : LiftInput} {block : Usize} {start finish : FnLift × Usize}
    (steps : LiftCfgSim.EmissionSteps input block start finish) :
    start.2.val ≤ finish.2.val ∧ (finish.2.val = start.2.val → finish = start) := by
  induction steps with
  | refl => exact ⟨le_refl _, fun _ => rfl⟩
  | next _ _ _ width ih =>
    obtain ⟨le, _⟩ := ih
    exact ⟨by omega, fun same => absurd same (by omega)⟩

private theorem rank_marks (map : List U32) (i : Nat) :
    LiftNumbering.reachableRank map i =
      ((List.range i).filter fun j => BeamcProofs.Ssa.slot map j != ssa.verify.NONE).length := by
  unfold LiftNumbering.reachableRank
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.take_add_one, List.filter_append, List.length_append, ih, List.range_succ, List.filter_append,
      List.length_append]
    congr 1
    unfold BeamcProofs.Ssa.slot
    cases found : map[i]? with
    | none => simp [found]
    | some x => by_cases none : x = ssa.verify.NONE <;> simp [found, none]

/-- The rank of a row depends only on which rows are marked. -/
theorem rank_congr {left right : List U32} (same : ∀ j, BeamcProofs.Ssa.marked left j ↔ BeamcProofs.Ssa.marked right j)
    (i : Nat) : LiftNumbering.reachableRank left i = LiftNumbering.reachableRank right i := by
  rw [rank_marks, rank_marks]
  congr 1
  refine List.filter_congr fun j _ => ?_
  have iff := same j
  unfold BeamcProofs.Ssa.marked at iff
  rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]
  exact iff

/-- The production block start keeps the compiler tables, activates the
block's own row and resumes after its label. -/
theorem block_start_shape {state : FnLift} {block : Usize} {start : FnLift × Usize}
    (started : LiftLiteral.BlockStarts state block start) :
    ∃ (number : U32) (label : Usize) (regs : alloc.vec.Vec (Option ssa.ValId))
      (hstack : alloc.vec.Vec (U32 × U32 × Bool)),
      state.ssa_of.val[block.val]? = some number ∧ state.bstart.val[block.val]? = some label ∧
      start.2.val = label.val + 1 ∧ start.1 = { state with regs, cur := some number, hstack } ∧
      ∀ stack, state.entry_state.val[block.val]? = some (some stack) → hstack = stack := by
  obtain ⟨cleared, _, setup⟩ := started
  change Std.bind (alloc.vec.Vec.index _ state.ssa_of block) _ = _ at setup
  obtain ⟨number, numbered, setup⟩ := (bind_eq_ok _ _ _).mp setup
  simp only [lift, bind_ok] at setup
  obtain ⟨row, atRow, setup⟩ := (bind_eq_ok _ _ _).mp setup
  rw [LiftEmissionGrowth.clone_names, bind_ok] at setup
  obtain ⟨regs, bound, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨handlers, handlersAt, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨hstack, cloned, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨current, again, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨label, labelled, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨index, added, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain rfl := Result.ok_injective setup
  have first := index_some again
  have width := UScalar.add_equiv label 1#usize
  rw [added] at width
  refine ⟨current, label, regs, hstack, first, index_some labelled, by simpa using width.2.1, rfl, ?_⟩
  intro stack entered
  rw [index_some handlersAt] at entered
  obtain rfl := Option.some.inj entered
  change alloc.vec.CloneVec.clone _ stack = ok hstack at cloned
  rw [clone_stack] at cloned
  exact (Result.ok_injective cloned).symm

/-- Every block index the function schedule passes is visited exactly at
one step. The prefix reaches it, the step skips or emits it, and the rest of
the schedule continues from its output. -/
theorem function_steps_split {input : LiftInput} {start final : FnLift × Usize}
    (steps : LiftCfgSim.FunctionEmissionSteps input start final) {b : Usize}
    (lower : start.2.val ≤ b.val) (upper : b.val < final.2.val) :
    ∃ (blockIn after : FnLift) (next : Usize),
      LiftCfgSim.FunctionEmissionSteps input start (blockIn, b) ∧ next.val = b.val + 1 ∧
      ((blockIn.ssa_of.val[b.val]? = some BeamcCore.Lift.ssa.program.NONE ∧ after = blockIn) ∨
        ((∃ id, blockIn.ssa_of.val[b.val]? = some id ∧ id ≠ BeamcCore.Lift.ssa.program.NONE) ∧
          FnLift.lift_block blockIn input b = ok (.Ok (), after))) ∧
      LiftCfgSim.FunctionEmissionSteps input (after, next) final := by
  induction steps with
  | refl => omega
  | @skip state b0 next prev none width ih =>
    by_cases here : b.val = b0.val
    · obtain rfl := UScalar.eq_of_val_eq here
      exact ⟨state, state, next, prev, width, .inl ⟨none, rfl⟩, .refl⟩
    · obtain ⟨blockIn, after, next', before, width', step, suffix⟩ := ih (by change b.val < b0.val; change b.val < next.val at upper; omega)
      exact ⟨blockIn, after, next', before, width', step, .skip suffix none width⟩
  | @emit state emitted b0 next prev numbered run width ih =>
    by_cases here : b.val = b0.val
    · obtain rfl := UScalar.eq_of_val_eq here
      exact ⟨state, emitted, next, prev, width, .inr ⟨numbered, run⟩, .refl⟩
    · obtain ⟨blockIn, after, next', before, width', step, suffix⟩ := ih (by change b.val < b0.val; change b.val < next.val at upper; omega)
      exact ⟨blockIn, after, next', before, width', step, .emit suffix numbered run width⟩

/-- A live emission cursor keeps the block parameter registers, the block
numbers and the layout of the schedule start. -/
theorem LinkedLift.emitsIn_frame {core : ssa.SsaProgram} {f : ssa.SsaFunction} (lifted : LinkedLift core f)
    {block index : Usize} {state : FnLift} (emission : lifted.emitsIn block index state) :
    state.param_regs = lifted.start.param_regs ∧ state.ssa_of = lifted.start.ssa_of ∧
      state.lay = lifted.start.lay := by
  obtain ⟨_, _, _, _, _, path, _, _, _, started, before, _, _⟩ := emission
  have pathFrame := LiftEmissionGrowth.function_steps_frame path
  have pathLay := (LiftEmissionGrowth.function_steps_grow path).1
  have startFrame := LiftEmissionGrowth.block_start_frame started
  have startLay := (LiftEmissionGrowth.block_start_fields started).1
  have walked := LiftEmissionGrowth.emission_steps_grow before
  exact ⟨walked.params.trans (startFrame.1.trans pathFrame.1), walked.numbers.trans (startFrame.2.trans pathFrame.2),
    walked.lay.trans (startLay.trans pathLay)⟩

/-- Every numbered block before the schedule's stop is emitted from its
own production block start, which is a live emission cursor. -/
theorem LinkedLift.block_start_emits {core : ssa.SsaProgram} {f : ssa.SsaFunction} (lifted : LinkedLift core f)
    {b : Usize} {id : U32} (numbered : lifted.start.ssa_of.val[b.val]? = some id)
    (present : id ≠ BeamcCore.Lift.ssa.program.NONE) (inside : b.val < lifted.stop.val) :
    ∃ (blockIn : FnLift) (start : FnLift × Usize),
      LiftCfgSim.FunctionEmissionSteps lifted.input (lifted.start, 0#usize) (blockIn, b) ∧
      LiftLiteral.BlockStarts blockIn b start ∧ lifted.emitsIn b start.2 start.1 := by
  obtain ⟨blockIn, after, next, path, width, step, suffix⟩ :=
    function_steps_split lifted.schedule (b := b) (by simp) inside
  have numbers := (LiftEmissionGrowth.function_steps_frame path).2
  change blockIn.ssa_of = lifted.start.ssa_of at numbers
  rcases step with ⟨skipped, _⟩ | ⟨_, run⟩
  · rw [numbers, numbered] at skipped
    exact (present (Option.some.inj skipped)).elim
  · obtain ⟨start, finish, started, steps, last⟩ := LiftLiteral.block_start_emission run
    exact ⟨blockIn, start, path, started,
      next, blockIn, after, start, finish, path, run, width, suffix, started, .refl, steps, last⟩

private theorem header_width (header : Bool) (instructions : List ssa.SsaInstr) :
    instructions.length ≤ (LiftCompaction.headerInstructions header instructions).length ∧
      (LiftCompaction.headerInstructions header instructions).length ≤ instructions.length + 1 := by
  cases header
  · simp [LiftCompaction.headerInstructions]
  · cases instructions with
    | nil => simp [LiftCompaction.headerInstructions]
    | cons first rest => cases first <;> simp [LiftCompaction.headerInstructions]

/-- A production edge out of a live placement enters its destination block at
the block's label. The destination's own block start supplies the compiler
state; the edge carries the live registers into the block parameters; the
analysed handler stack at the block entry equals the stack at the edge; and
the production compactor fixes the destination's dense row. The landing frame
is the target after the edge writes. Loop headers, whose compacted row starts
with an inserted reduction check, land one instruction later. -/
theorem FramePlacement.edge_label {core : ssa.SsaProgram} {s t : Frame} (site : FramePlacement core s t)
    {dest index bytecode label : Usize} {arguments : alloc.vec.Vec ssa.ValId} {id : U32}
    {destState : FnLift} {before original : ssa.SsaBlock} {instruction : beam.BeamInstr}
    {writes : List (Nat × FullVal)} {sLabel tLanding : Frame}
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    (edge : FnLift.edge_args site.state site.lifted.input dest none index = ok (.Ok arguments))
    (destEmission : site.lifted.emitsIn dest bytecode destState)
    (labelAt : destState.bstart.val[dest.val]? = some label) (atLabel : bytecode.val = label.val + 1)
    (numbered : destState.ssa_of.val[dest.val]? = some id)
    (fresh : destState.blocks.val[id.val]? = some before) (empty : before.instrs.val = [])
    (originalAt : site.lifted.emitted.blocks.val[id.val]? = some original)
    (reached : LiftReachability.Reachable site.lifted.emitted.blocks id.val)
    (entryStack : destState.entry_state.val[dest.val]? = some (some site.state.hstack))
    (destSized : LiftFrame.RegistersSized destState)
    (distinctParams : original.params.val.Nodup) (arity : original.params.val.length = arguments.val.length)
    (read : ((original.params.val.zip arguments.val).map fun (d, a) =>
        (CoreToFullSsa.slot site.entry.params.val d, CoreToFullSsa.operand site.entry.params.val a)).mapM
        (fun (slot, value) => (value.read t.regs).map (slot, ·)) = some writes)
    (labelPc : site.context.offsets[label.val]? = some sLabel.point.pc)
    (nextPc : site.context.offsets[label.val + 1]? = some (sLabel.point.pc + 1))
    (labelCode : site.lifted.input.m.code.val[label.val]? = some instruction) (labelOp : instruction.opcode = 1#u16)
    (sourceFrame : sLabel = { s with point := sLabel.point }) (sourceMod : sLabel.point.modAtom = s.point.modAtom)
    (landing : ∀ (dense : U32) (final : ssa.SsaBlock),
      dense.val = LiftNumbering.reachableRank site.visited.val id.val → site.fn.blocks.val[dense.val]? = some final →
      tLanding.point = ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val +
        (final.instrs.val.length - original.instrs.val.length)⟩)
    (landingFrame : tLanding = { t with point := tLanding.point, regs := tLanding.regs })
    (landingRegs : tLanding.regs = writes.foldl (fun rs (slot, value) => rs.write slot value) t.regs) :
    PendingBlockLabel core sLabel tLanding := by
  -- The destination block start on the schedule.
  obtain ⟨next, blockIn, blockOut, start, finish, path, run, width, suffix, started, walked, rest, last⟩ :=
    destEmission
  obtain ⟨number, label', regs, hstack, numberAt, labelAt', startIndex, startShape, stackOf⟩ :=
    block_start_shape started
  -- The block walk keeps the tables the block start read.
  have walkedEntries := LiftEmissionEffects.emission_block_entries walked
  have walkedNumbers := (LiftEmissionGrowth.emission_steps_grow walked).numbers
  change destState.bstart = start.1.bstart ∧ destState.entry_state = start.1.entry_state at walkedEntries
  change destState.ssa_of = start.1.ssa_of at walkedNumbers
  have startEntries := LiftEmissionEffects.block_start_entries started
  have startNumbers := (LiftEmissionGrowth.block_start_frame started).2
  have starts : destState.bstart = blockIn.bstart := walkedEntries.1.trans startEntries.1
  have entries : destState.entry_state = blockIn.entry_state := walkedEntries.2.trans startEntries.2
  have numbers : destState.ssa_of = blockIn.ssa_of := walkedNumbers.trans startNumbers
  rw [← numbers, numbered] at numberAt
  obtain rfl := Option.some.inj numberAt
  rw [← starts, labelAt] at labelAt'
  obtain rfl := Option.some.inj labelAt'
  have atStart : (destState, bytecode) = start :=
    (emission_steps_index walked).2 (by change bytecode.val = start.2.val; omega)
  have stateEq : destState = { blockIn with regs, cur := some id, hstack } :=
    (congrArg Prod.fst atStart).trans startShape
  have stackEq : hstack = site.state.hstack := stackOf _ (by rw [← entries]; exact entryStack)
  have siteFrame := site.lifted.emitsIn_frame site.emission
  -- The destination row keeps its parameters in the final emission.
  have blockRows : blockIn.blocks = destState.blocks := by rw [stateEq]
  have rowsGrow : LiftEmissionGrowth.RowsGrow blockIn.blocks.val site.lifted.emitted.blocks.val :=
    (LiftEmissionGrowth.function_steps_grow
      (LiftCfgSim.FunctionEmissionSteps.emit (start := (blockIn, dest)) .refl ⟨id, by rw [← numbers]; exact numbered, fun same => by
        have inside := (List.getElem?_eq_some_iff.mp originalAt).1
        rw [same] at inside
        have equal : BeamcCore.Lift.ssa.program.NONE.val = ssa.verify.NONE.val := by
          rw [BeamcProofs.Ssa.none_val]
          unfold BeamcCore.Lift.ssa.program.NONE
          simp [Aeneas.Std.core.num.U32.MAX, U32.max, U32.rMax, U32.numBits]
        omega⟩ run width)).2.2.trans
      (LiftEmissionGrowth.function_steps_grow suffix).2.2
  obtain ⟨kept, keptAt, paramsSame, _⟩ := rowsGrow.1 id.val before (by rw [blockRows]; exact fresh)
  rw [originalAt] at keptAt
  have keptEq : original = kept := Option.some.inj keptAt
  rw [← keptEq] at paramsSame
  -- The production compactor places the destination row.
  obtain ⟨visited, _, _, _, _, _, marked, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits site.lifted.compaction
  obtain ⟨dense, moved, final, header, _, rank, remapped, atFinal, _, _, _, body⟩ :=
    retained id.val original originalAt reached
  obtain ⟨widthMoved, _⟩ := LiftEdges.remap_instructions remapped.2.2.1
  obtain ⟨lower, upper⟩ := header_width header moved.instrs.val
  rw [← body, widthMoved] at lower upper
  have siteRank : dense.val = LiftNumbering.reachableRank site.visited.val id.val := by
    rw [rank]
    exact rank_congr (fun j => (marked j).trans (site.visitedRows j).symm) _
  -- The edge carries the live registers into the destination parameters.
  have registers := site.lifted.entry_registers site.registers siteFrame.1 edge path started
    (by rw [← numbers]; exact numbered) (by rw [blockRows]; exact fresh) siteFrame.2.2
    (fun k parameter argument parameterAt argumentAt =>
      edge_entry_writes distinctParams arity read k parameter argument (by rw [paramsSame]; exact parameterAt)
        argumentAt)
  have startState : start.1 = destState := (congrArg Prod.fst atStart).symm
  have sourceRegs : ({ sLabel with point := { sLabel.point with pc := sLabel.point.pc + 1 } } : Frame).regs = s.regs := by
    rw [sourceFrame]
  refine ⟨{
    fn := site.fn
    lifted := site.lifted
    context := site.context
    block := dest
    bytecode := bytecode
    state := destState
    base := site.base
    offset := before.instrs.val.length + (final.instrs.val.length - original.instrs.val.length)
    current := id
    dense := dense
    original := original
    prefixRow := before
    row := final
    entry := site.entry
    visited := site.visited
    sameModule := site.sameModule
    sourcePc := by rw [atLabel]; exact nextPc
    emission := ⟨next, blockIn, blockOut, start, finish, path, run, width, suffix, started, walked, rest, last⟩
    active := by rw [stateEq]
    prefixAt := fresh
    originalAt := originalAt
    reachable := reached
    visitedWidth := site.visitedWidth
    visitedRows := site.visitedRows
    rank := siteRank
    sourceMod := sourceMod.trans site.sourceMod
    functionMod := site.functionMod
    linked := site.linked
    rowAt := atFinal
    entryAt := site.entryAt
    instructionPrefix := by rw [empty]; exact List.nil_prefix
    widthLower := lower
    widthUpper := upper
    offsetEq := rfl
    targetPc := by rw [landing dense final siteRank atFinal, empty]; simp
    registers := by rw [sourceRegs, landingRegs, ← startState]; exact registers
    registerWidth := destSized
    handlers := by
      rw [stateEq, stackEq, sourceFrame, landingFrame]
      exact site.handlers }, label, instruction, ?_, atLabel.symm, labelPc, labelCode, labelOp⟩
  exact labelAt

end BeamcProofs.Sim.BeamToSsa.LiftMixed
