import BeamcProofs.Sim.BeamToSsa.LiftMixed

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

private theorem clone_names (params : alloc.vec.Vec ssa.ValId) :
    alloc.vec.CloneVec.clone ssa.ValId.Insts.CoreCloneClone params = ok params := by
  obtain ⟨copy, run, equal⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (Slice.clone_spec (s := params.slice) (clone := ssa.ValId.Insts.CoreCloneClone.clone) (fun _ _ => rfl))
  subst copy
  unfold alloc.vec.CloneVec.clone
  change Std.bind (Slice.clone ssa.ValId.Insts.CoreCloneClone.clone params.slice) _ = _
  rw [run, bind_ok]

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
  rw [clone_names, bind_ok] at setup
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
theorem LinkedLift.emitsIn_frame {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction} (lifted : LinkedLift core f)
    {block index : Usize} {state : FnLift} (emission : lifted.emitsIn block index state) :
    state.param_regs = lifted.start.param_regs ∧ state.ssa_of = lifted.start.ssa_of ∧
      state.lay = lifted.start.lay := by
  obtain ⟨_, _, _, _, _, path, _, _, _, started, before, _, _⟩ := emission
  have pathFrame := LiftEmissionEffects.function_emission_frame path
  have startFrame := LiftEmissionEffects.block_start_frame started
  have walked := LiftEmissionEffects.emission_frame before
  exact ⟨walked.params.trans (startFrame.params.trans pathFrame.params),
    walked.numbers.trans (startFrame.numbers.trans pathFrame.numbers),
    walked.lay.trans (startFrame.lay.trans pathFrame.lay)⟩

/-- Every numbered block before the schedule's stop is emitted from its
own production block start, which is a live emission cursor. -/
theorem LinkedLift.block_start_emits {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction} (lifted : LinkedLift core f)
    {b : Usize} {id : U32} (numbered : lifted.start.ssa_of.val[b.val]? = some id)
    (present : id ≠ BeamcCore.Lift.ssa.program.NONE) (inside : b.val < lifted.stop.val) :
    ∃ (blockIn : FnLift) (start : FnLift × Usize),
      LiftCfgSim.FunctionEmissionSteps lifted.input (lifted.start, 0#usize) (blockIn, b) ∧
      LiftLiteral.BlockStarts blockIn b start ∧ lifted.emitsIn b start.2 start.1 := by
  obtain ⟨blockIn, after, next, path, width, step, suffix⟩ :=
    function_steps_split lifted.schedule (b := b) (by simp) inside
  have numbers := (LiftEmissionEffects.function_emission_frame path).numbers
  change blockIn.ssa_of = lifted.start.ssa_of at numbers
  rcases step with ⟨skipped, _⟩ | ⟨_, run⟩
  · rw [numbers, numbered] at skipped
    exact (present (Option.some.inj skipped)).elim
  · obtain ⟨start, finish, started, steps, last⟩ := LiftLiteral.block_start_emission run
    exact ⟨blockIn, start, path, started,
      next, blockIn, after, start, finish, path, run, width, suffix, started, .refl, steps, last⟩

/-- A production jump edge enters the destination block with its initial
compiler state. The edge passes the current binding of every parameter
register, and the target writes those values to the parameter slots, so the
unchanged source registers agree with the new target registers. -/
theorem block_entry_registers {state blockIn : FnLift} {start : FnLift × Usize} {input : LiftInput}
    {dest index : Usize} {arguments : alloc.vec.Vec ssa.ValId} {entry : List ssa.ValId}
    {source target written : RegFile} {id : U32} {row : ssa.SsaBlock} {slots : alloc.vec.Vec U32}
    (current : LiftFrame.RegistersAgree state entry source target)
    (edge : FnLift.edge_args state input dest none index = ok (.Ok arguments))
    (started : LiftLiteral.BlockStarts blockIn dest start)
    (numbered : blockIn.ssa_of.val[dest.val]? = some id) (atRow : blockIn.blocks.val[id.val]? = some row)
    (atSlots : blockIn.param_regs.val[dest.val]? = some slots) (distinct : slots.val.Nodup)
    (sameSlots : state.param_regs.val[dest.val]? = some slots) (sameLayout : blockIn.lay = state.lay)
    (writes : ∀ (k : Nat) parameter argument, row.params.val[k]? = some parameter →
      arguments.val[k]? = some argument →
      written (CoreToFullSsa.slot entry parameter) = target (CoreToFullSsa.slot entry argument)) :
    LiftFrame.RegistersAgree start.1 entry source written := by
  obtain ⟨layout, _, reverse⟩ := LiftLiteral.block_start_registers started numbered atRow atSlots distinct
  obtain ⟨registers, recorded, width, bound⟩ := LiftCfgSim.lifted_edge_arguments edge
  obtain rfl := Option.some.inj (recorded.symm.trans sameSlots)
  have through (position : Nat) (parameter : ssa.ValId)
      (found : start.1.regs.val[position]? = some (some parameter)) :
      ∃ argument, state.regs.val[position]? = some (some argument) ∧
        written (CoreToFullSsa.slot entry parameter) = target (CoreToFullSsa.slot entry argument) := by
    obtain ⟨k, slot, rfl, slotAt, parameterAt⟩ := reverse position parameter found
    have inside : k < arguments.val.length := by
      rw [width]
      exact (List.getElem?_eq_some_iff.mp slotAt).1
    obtain ⟨argument, argumentAt⟩ : ∃ argument, arguments.val[k]? = some argument :=
      ⟨_, List.getElem?_eq_getElem inside⟩
    exact ⟨argument, bound k slot argument slotAt argumentAt, writes k parameter argument parameterAt argumentAt⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [layout, sameLayout]
  · intro i inside parameter found
    obtain ⟨argument, before, moved⟩ := through i parameter found
    rw [moved]
    exact current.1 i inside argument before
  · intro i inside parameter found
    obtain ⟨argument, before, moved⟩ := through _ parameter found
    rw [moved]
    exact current.y_agree i inside argument before
  · intro i inside parameter found
    obtain ⟨argument, before, _⟩ := through i parameter found
    exact current.x_defined i inside argument before
  · intro i inside parameter found
    obtain ⟨argument, before, _⟩ := through _ parameter found
    exact current.y_defined i inside argument before
  · intro i inside parameter found
    obtain ⟨argument, before, moved⟩ := through _ parameter found
    rw [moved]
    exact current.f_agree i inside argument before
  · intro i inside parameter found
    obtain ⟨argument, before, _⟩ := through _ parameter found
    exact current.f_defined i inside argument before

/-- Within a production lift, the block parameter registers are those of the
schedule start, which lists each block's registers without repetition. So the
entry relation needs only the jump state, the edge and the destination start. -/
theorem LinkedLift.entry_registers {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction}
    (lifted : LinkedLift core f) {state blockIn : FnLift} {start : FnLift × Usize}
    {dest index : Usize} {arguments : alloc.vec.Vec ssa.ValId} {entry : List ssa.ValId}
    {source target written : RegFile} {id : U32} {row : ssa.SsaBlock}
    (current : LiftFrame.RegistersAgree state entry source target)
    (stateRows : state.param_regs = lifted.start.param_regs)
    (edge : FnLift.edge_args state lifted.input dest none index = ok (.Ok arguments))
    (path : LiftCfgSim.FunctionEmissionSteps lifted.input (lifted.start, 0#usize) (blockIn, dest))
    (started : LiftLiteral.BlockStarts blockIn dest start)
    (numbered : blockIn.ssa_of.val[dest.val]? = some id) (atRow : blockIn.blocks.val[id.val]? = some row)
    (stateLay : state.lay = lifted.start.lay)
    (writes : ∀ (k : Nat) parameter argument, row.params.val[k]? = some parameter →
      arguments.val[k]? = some argument →
      written (CoreToFullSsa.slot entry parameter) = target (CoreToFullSsa.slot entry argument)) :
    LiftFrame.RegistersAgree start.1 entry source written := by
  have sameLayout : blockIn.lay = state.lay := (LiftEmissionEffects.function_emission_frame path).lay.trans stateLay.symm
  obtain ⟨slots, recorded, _, _⟩ := LiftCfgSim.lifted_edge_arguments edge
  have blockRows := (LiftEmissionEffects.function_emission_frame path).params
  have atSlots : blockIn.param_regs.val[dest.val]? = some slots := by
    rw [show blockIn.param_regs = state.param_regs from blockRows.trans stateRows.symm]
    exact recorded
  have distinct : slots.val.Nodup := by
    rw [stateRows] at recorded
    exact lifted.startSlots slots (List.mem_of_getElem? recorded)
  exact block_entry_registers current edge started numbered atRow atSlots distinct recorded sameLayout writes

private theorem foldl_write_other {pairs : List (Nat × FullVal)} {regs : RegFile} {slot : Nat}
    (absent : slot ∉ pairs.map Prod.fst) :
    pairs.foldl (fun rs (slot, value) => rs.write slot value) regs slot = regs slot := by
  induction pairs generalizing regs with
  | nil => rfl
  | cons head rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at absent
    simp only [List.foldl_cons]
    rw [ih absent.2]
    simp [RegFile.write, Ne.symm absent.1]

private theorem foldl_write_at {pairs : List (Nat × FullVal)} {regs : RegFile}
    (distinct : (pairs.map Prod.fst).Nodup) {k slot : Nat} {value : FullVal}
    (found : pairs[k]? = some (slot, value)) :
    pairs.foldl (fun rs (slot, value) => rs.write slot value) regs slot = some value := by
  induction pairs generalizing regs k with
  | nil => cases found
  | cons head rest ih =>
    simp only [List.map_cons, List.nodup_cons] at distinct
    simp only [List.foldl_cons]
    rcases k with _ | k
    · obtain rfl := Option.some.inj found
      rw [foldl_write_other distinct.1]
      simp [RegFile.write]
    · exact ih distinct.2 found

private theorem edge_reads {edges : List (Nat × FullSsa.Operand)} {regs : RegFile}
    {values : List (Nat × FullVal)}
    (read : edges.mapM (fun (slot, value) => (value.read regs).map (slot, ·)) = some values) :
    values.map Prod.fst = edges.map Prod.fst ∧
      ∀ (k slot : Nat) operand, edges[k]? = some (slot, operand) →
        ∃ value, operand.read regs = some value ∧ values[k]? = some (slot, value) := by
  induction edges generalizing values with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at read
    subst values
    exact ⟨rfl, fun _ _ _ found => nomatch found⟩
  | cons head rest ih =>
    obtain ⟨slot, operand⟩ := head
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at read
    cases first : operand.read regs with
    | none => simp [first] at read
    | some value =>
      cases tail : rest.mapM (fun (slot, value) => (value.read regs).map (slot, ·)) with
      | none => simp [first, tail] at read
      | some others =>
        simp only [first, tail, Option.map_some, Option.bind_some, Option.some.injEq] at read
        subst values
        obtain ⟨names, later⟩ := ih tail
        refine ⟨by simp [names], fun k slot' operand' found => ?_⟩
        rcases k with _ | k
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj found)
          exact ⟨value, first, rfl⟩
        · exact later k slot' operand' found

/-- The target of a linked edge writes each destination parameter slot with
the value its argument had before the edge. -/
theorem edge_entry_writes {entry params args : List ssa.ValId} {regs : RegFile} {values : List (Nat × FullVal)}
    (distinct : params.Nodup) (length : params.length = args.length)
    (read : ((params.zip args).map fun (dst, arg) => (CoreToFullSsa.slot entry dst, CoreToFullSsa.operand entry arg)).mapM
      (fun (slot, value) => (value.read regs).map (slot, ·)) = some values) :
    ∀ (k : Nat) parameter argument, params[k]? = some parameter → args[k]? = some argument →
      values.foldl (fun rs (slot, value) => rs.write slot value) regs (CoreToFullSsa.slot entry parameter) =
        regs (CoreToFullSsa.slot entry argument) := by
  obtain ⟨names, reads⟩ := edge_reads read
  intro k parameter argument parameterAt argumentAt
  have paired : ((params.zip args).map fun (dst, arg) =>
      (CoreToFullSsa.slot entry dst, CoreToFullSsa.operand entry arg))[k]? =
      some (CoreToFullSsa.slot entry parameter, CoreToFullSsa.operand entry argument) := by
    simp [List.getElem?_zip_eq_some, parameterAt, argumentAt]
  obtain ⟨value, operandRead, valueAt⟩ := reads k _ _ paired
  have unique : (values.map Prod.fst).Nodup := by
    rw [names, List.map_map]
    have zipped : (params.zip args).map (Prod.fst ∘ fun (dst, arg) =>
        (CoreToFullSsa.slot entry dst, CoreToFullSsa.operand entry arg)) =
        params.map (CoreToFullSsa.slot entry) := by
      rw [show (Prod.fst ∘ fun (x : ssa.ValId × ssa.ValId) =>
          (CoreToFullSsa.slot entry x.1, CoreToFullSsa.operand entry x.2)) =
          CoreToFullSsa.slot entry ∘ Prod.fst from rfl, ← List.map_map, List.map_fst_zip (by omega)]
    rw [zipped]
    exact List.Nodup.map (fun _ _ same => CoreToFullSsa.slot_injective entry same) distinct
  rw [foldl_write_at unique valueAt]
  simpa [CoreToFullSsa.operand, FullSsa.Operand.read] using operandRead.symm


/-- A compacted row has at most one inserted reduction check. -/
theorem header_width (header : Bool) (instructions : List ssa.SsaInstr) :
    instructions.length ≤ (LiftCompaction.headerInstructions header instructions).length ∧
      (LiftCompaction.headerInstructions header instructions).length ≤ instructions.length + 1 := by
  cases header
  · simp [LiftCompaction.headerInstructions]
  · cases instructions with
    | nil => simp [LiftCompaction.headerInstructions]
    | cons first rest => cases first <;> simp [LiftCompaction.headerInstructions]

/-- **A label edge at any state of a placement's function** (`edge_label` with the placement's
function-level fields and an arbitrary compiler state `st`: the cursor of a `bs_match` piece). The state
needs the function's parameter-register table and layout, and the register and handler relations
with the frames `s`, `t`. -/
theorem FramePlacement.edge_label_row {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s0 t0 : Frame}
    (site : FramePlacement core s0 t0) {s t : Frame} {st : FnLift}
    (stRows : st.param_regs = site.lifted.start.param_regs) (stLay : st.lay = site.lifted.start.lay)
    (stRegisters : LiftFrame.RegistersAgree st site.entry.params.val s.regs t.regs)
    (stHandlers : FrameHandlersAgree site.context st s t) (sMod : s.point.modAtom = site.context.modAtom)
    {dest index bytecode label : Usize} {arguments : alloc.vec.Vec ssa.ValId} {id : U32}
    {destState : FnLift} {before original : ssa.SsaBlock} {instruction : beam.BeamInstr}
    {writes : List (Nat × FullVal)} {sLabel tLanding : Frame}
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    (edge : FnLift.edge_args st site.lifted.input dest none index = ok (.Ok arguments))
    (destEmission : site.lifted.emitsIn dest bytecode destState)
    (labelAt : destState.bstart.val[dest.val]? = some label) (atLabel : bytecode.val = label.val + 1)
    (numbered : destState.ssa_of.val[dest.val]? = some id)
    (fresh : destState.blocks.val[id.val]? = some before) (empty : before.instrs.val = [])
    (originalAt : site.lifted.emitted.blocks.val[id.val]? = some original)
    (reached : LiftReachability.Reachable site.lifted.emitted.blocks id.val)
    (entryStack : destState.entry_state.val[dest.val]? = some (some st.hstack))
    (destSized : LiftFrame.RegistersSized destState)
    (distinctParams : before.params.val.Nodup) (arity : before.params.val.length = arguments.val.length)
    (read : ((before.params.val.zip arguments.val).map fun (d, a) =>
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
  have walkedFrame := LiftEmissionEffects.emission_frame walked
  have startFrame := LiftEmissionEffects.block_start_frame started
  have starts : destState.bstart = blockIn.bstart := walkedFrame.starts.trans startFrame.starts
  have entries : destState.entry_state = blockIn.entry_state := walkedFrame.entries.trans startFrame.entries
  have numbers : destState.ssa_of = blockIn.ssa_of := walkedFrame.numbers.trans startFrame.numbers
  rw [← numbers, numbered] at numberAt
  obtain rfl := Option.some.inj numberAt
  rw [← starts, labelAt] at labelAt'
  obtain rfl := Option.some.inj labelAt'
  have atStart : (destState, bytecode) = start :=
    (emission_steps_index walked).2 (by change bytecode.val = start.2.val; omega)
  have stateEq : destState = { blockIn with regs, cur := some id, hstack } :=
    (congrArg Prod.fst atStart).trans startShape
  have stackEq : hstack = st.hstack := stackOf _ (by rw [← entries]; exact entryStack)
  have blockRows : blockIn.blocks = destState.blocks := by rw [stateEq]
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
  have registers := site.lifted.entry_registers stRegisters stRows edge path started
    (by rw [← numbers]; exact numbered) (by rw [blockRows]; exact fresh) stLay
    (fun k parameter argument parameterAt argumentAt =>
      edge_entry_writes distinctParams arity read k parameter argument parameterAt argumentAt)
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
    sourceMod := sourceMod.trans sMod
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
      exact stHandlers
    contextOrigin := site.contextOrigin }, label, instruction, ?_, atLabel.symm, labelPc, labelCode, labelOp⟩
  exact labelAt

/-- A production edge out of a live placement enters its destination block at
the block's label. The destination's own block start supplies the compiler
state; the edge carries the live registers into the block parameters; the
analysed handler stack at the block entry equals the stack at the edge; and
the production compactor fixes the destination's dense row. The landing frame
is the target after the edge writes. Loop headers, whose compacted row starts
with an inserted reduction check, land one instruction later. -/
theorem FramePlacement.edge_label {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : Frame} (site : FramePlacement core s t)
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
    (distinctParams : before.params.val.Nodup) (arity : before.params.val.length = arguments.val.length)
    (read : ((before.params.val.zip arguments.val).map fun (d, a) =>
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
  have frame := site.lifted.emitsIn_frame site.emission
  exact site.edge_label_row frame.1 frame.2.2 site.registers site.handlers site.sourceMod fits edge destEmission
    labelAt atLabel numbered fresh empty originalAt reached entryStack destSized distinctParams arity read labelPc
    nextPc labelCode labelOp sourceFrame sourceMod landing landingFrame landingRegs


/-- `FramePlacement.edge_label` for an edge read in any register state `state` agreeing with source
registers `sRegs` and target registers `tRegs` (the site's own, or the site's with X0 replaced by a
catch value). -/
theorem FramePlacement.edge_label_with {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : Frame} (site : FramePlacement core s t)
    {dest index bytecode label : Usize} {arguments : alloc.vec.Vec ssa.ValId} {id : U32}
    {destState : FnLift} {before original : ssa.SsaBlock} {instruction : beam.BeamInstr}
    {writes : List (Nat × FullVal)} {sLabel tLanding : Frame}
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {state : FnLift} {sRegs tRegs : RegFile}
    (current : LiftFrame.RegistersAgree state site.entry.params.val sRegs tRegs)
    (stateRows : state.param_regs = site.lifted.start.param_regs) (stateLay : state.lay = site.lifted.start.lay)
    (edge : FnLift.edge_args state site.lifted.input dest none index = ok (.Ok arguments))
    (destEmission : site.lifted.emitsIn dest bytecode destState)
    (labelAt : destState.bstart.val[dest.val]? = some label) (atLabel : bytecode.val = label.val + 1)
    (numbered : destState.ssa_of.val[dest.val]? = some id)
    (fresh : destState.blocks.val[id.val]? = some before) (empty : before.instrs.val = [])
    (originalAt : site.lifted.emitted.blocks.val[id.val]? = some original)
    (reached : LiftReachability.Reachable site.lifted.emitted.blocks id.val)
    (entryStack : destState.entry_state.val[dest.val]? = some (some site.state.hstack))
    (destSized : LiftFrame.RegistersSized destState)
    (distinctParams : before.params.val.Nodup) (arity : before.params.val.length = arguments.val.length)
    (read : ((before.params.val.zip arguments.val).map fun (d, a) =>
        (CoreToFullSsa.slot site.entry.params.val d, CoreToFullSsa.operand site.entry.params.val a)).mapM
        (fun (slot, value) => (value.read tRegs).map (slot, ·)) = some writes)
    (labelPc : site.context.offsets[label.val]? = some sLabel.point.pc)
    (nextPc : site.context.offsets[label.val + 1]? = some (sLabel.point.pc + 1))
    (labelCode : site.lifted.input.m.code.val[label.val]? = some instruction) (labelOp : instruction.opcode = 1#u16)
    (sourceFrame : sLabel = { s with point := sLabel.point, regs := sRegs }) (sourceMod : sLabel.point.modAtom = s.point.modAtom)
    (landing : ∀ (dense : U32) (final : ssa.SsaBlock),
      dense.val = LiftNumbering.reachableRank site.visited.val id.val → site.fn.blocks.val[dense.val]? = some final →
      tLanding.point = ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val +
        (final.instrs.val.length - original.instrs.val.length)⟩)
    (landingFrame : tLanding = { t with point := tLanding.point, regs := tLanding.regs })
    (landingRegs : tLanding.regs = writes.foldl (fun rs (slot, value) => rs.write slot value) tRegs) :
    PendingBlockLabel core sLabel tLanding := by
  -- The destination block start on the schedule.
  obtain ⟨next, blockIn, blockOut, start, finish, path, run, width, suffix, started, walked, rest, last⟩ :=
    destEmission
  obtain ⟨number, label', regs, hstack, numberAt, labelAt', startIndex, startShape, stackOf⟩ :=
    block_start_shape started
  -- The block walk keeps the tables the block start read.
  have walkedFrame := LiftEmissionEffects.emission_frame walked
  have startFrame := LiftEmissionEffects.block_start_frame started
  have starts : destState.bstart = blockIn.bstart := walkedFrame.starts.trans startFrame.starts
  have entries : destState.entry_state = blockIn.entry_state := walkedFrame.entries.trans startFrame.entries
  have numbers : destState.ssa_of = blockIn.ssa_of := walkedFrame.numbers.trans startFrame.numbers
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
  have blockRows : blockIn.blocks = destState.blocks := by rw [stateEq]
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
  have registers := site.lifted.entry_registers current stateRows edge path started
    (by rw [← numbers]; exact numbered) (by rw [blockRows]; exact fresh) stateLay
    (fun k parameter argument parameterAt argumentAt =>
      edge_entry_writes distinctParams arity read k parameter argument parameterAt argumentAt)
  have startState : start.1 = destState := (congrArg Prod.fst atStart).symm
  have sourceRegs : ({ sLabel with point := { sLabel.point with pc := sLabel.point.pc + 1 } } : Frame).regs = sRegs := by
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
      exact site.handlers
    contextOrigin := site.contextOrigin }, label, instruction, ?_, atLabel.symm, labelPc, labelCode, labelOp⟩
  exact labelAt


/-- **EDGE-ARGS-READ.** Every argument the lifter passes along an edge names a value the target
frame holds: the lifter reads each argument from a mapped register (`lifted_edge_arguments`), the
register lies in the X, Y or F bank (`RegistersSized`), and a mapped register's SSA name is
defined in the target frame (`RegistersAgree.mapped_defined_x/_y/_f`). -/
theorem edge_args_read_row {core : ssa.SsaProgram} [ProgOf core] {f : ssa.SsaFunction}
    (lifted : LinkedLift core f) {st : FnLift} {entry : List ssa.ValId} {source target : RegFile}
    (registers : LiftFrame.RegistersAgree st entry source target) (sized : LiftFrame.RegistersSized st)
    {dest index : Usize} {arguments : alloc.vec.Vec ssa.ValId}
    (edge : FnLift.edge_args st lifted.input dest none index = ok (.Ok arguments)) :
    ∀ a ∈ arguments.val, ((CoreToFullSsa.operand entry a).read target).isSome := by
  intro a member
  obtain ⟨slots, _, width, bound⟩ := LiftCfgSim.lifted_edge_arguments edge
  obtain ⟨k, atK⟩ := List.mem_iff_getElem?.mp member
  have inside : k < slots.val.length := by
    rw [← width]
    exact (List.getElem?_eq_some_iff.mp atK).1
  obtain ⟨register, registerAt⟩ : ∃ register, slots.val[k]? = some register :=
    ⟨_, List.getElem?_eq_getElem inside⟩
  have mapped := bound k register a registerAt atK
  have below : register.val < st.lay.nx.val + st.lay.ny.val + st.lay.nf.val := by
    rw [← sized.1]
    exact (List.getElem?_eq_some_iff.mp mapped).1
  have held : ∃ value, target (CoreToFullSsa.slot entry a) = some value := by
    by_cases inX : register.val < st.lay.nx.val
    · obtain ⟨value, _, read⟩ := registers.mapped_defined_x inX mapped
      exact ⟨value, read⟩
    by_cases inY : register.val < st.lay.nx.val + st.lay.ny.val
    · have position : st.lay.nx.val + (register.val - st.lay.nx.val) = register.val := by
        omega
      obtain ⟨value, _, read⟩ := registers.mapped_defined_y (i := register.val - st.lay.nx.val)
        (by omega) (by rw [position]; exact mapped)
      exact ⟨value, read⟩
    · have position : st.lay.nx.val + st.lay.ny.val +
          (register.val - (st.lay.nx.val + st.lay.ny.val)) = register.val := by
        omega
      obtain ⟨value, _, read⟩ := registers.mapped_defined_f
        (i := register.val - (st.lay.nx.val + st.lay.ny.val))
        (by omega) (by rw [position]; exact mapped)
      exact ⟨value, read⟩
  obtain ⟨value, read⟩ := held
  simp [CoreToFullSsa.operand, FullSsa.Operand.read, read]

/-- **EDGE-ARGS-READ** at a frame placement (`edge_args_read_row` at the placement's state). -/
theorem FramePlacement.edge_args_read {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t) {dest index : Usize} {arguments : alloc.vec.Vec ssa.ValId}
    (edge : FnLift.edge_args site.state site.lifted.input dest none index = ok (.Ok arguments)) :
    ∀ a ∈ arguments.val, ((CoreToFullSsa.operand site.entry.params.val a).read t.regs).isSome :=
  edge_args_read_row site.lifted site.registers site.registerWidth edge

end BeamcProofs.Sim.BeamToSsa.LiftMixed
