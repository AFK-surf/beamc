import BeamcProofs.Sim.BeamToSsa.LiftEmissionDispatch
import BeamcProofs.Sim.BeamToSsa.LiftLiteral

namespace BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

/-- One state extends another. Live register names stay allocated for every
floor that already covered them. -/
structure Grows (before after : FnLift) : Prop where
  lay : after.lay = before.lay
  values : count before ≤ count after
  rows : RowsGrow before.blocks.val after.blocks.val
  names : ∀ floor, Names floor (count before) before.regs.val → Names floor (count after) after.regs.val
  params : after.param_regs = before.param_regs
  numbers : after.ssa_of = before.ssa_of
  /-- Rows other than the open one are never written again. -/
  frozen : Frozen before after.blocks.val after.cur
  /-- Value types and literal nodes only grow at their ends. -/
  types : before.val_types.val <+: after.val_types.val
  lits : before.new_lits.val <+: after.new_lits.val
  /-- The number of BEAM register slots is fixed. -/
  width : after.regs.val.length = before.regs.val.length

theorem frozen_refl (state : FnLift) : Frozen state state.blocks.val state.cur :=
  .inr fun _ _ away => ⟨away, rfl⟩

theorem Frozen.trans {first second : FnLift} {blocks : List ssa.SsaBlock} {cur : Option U32}
    (grown : RowsGrow first.blocks.val second.blocks.val) (later : RowsGrow second.blocks.val blocks)
    (left : Frozen first second.blocks.val second.cur) (right : Frozen second blocks cur) :
    Frozen first blocks cur := by
  have wider := grown.length_le
  have widest := later.length_le
  rcases left with full | left
  · exact .inl (by omega)
  rcases right with full | right
  · exact .inl full
  refine .inr fun c inside away => ?_
  obtain ⟨moved, same⟩ := left c inside away
  obtain ⟨moved', same'⟩ := right c (by omega) moved
  exact ⟨moved', same'.trans same⟩

theorem Grows.refl (state : FnLift) : Grows state state :=
  ⟨rfl, le_refl _, .refl _, fun _ held => held, rfl, rfl, frozen_refl state, List.prefix_rfl, List.prefix_rfl, rfl⟩

theorem Grows.trans {first second third : FnLift} (left : Grows first second) (right : Grows second third) :
    Grows first third :=
  ⟨right.lay.trans left.lay, left.values.trans right.values, left.rows.trans right.rows,
    fun floor held => right.names floor (left.names floor held), right.params.trans left.params,
    right.numbers.trans left.numbers, Frozen.trans left.rows right.rows left.frozen right.frozen,
    left.types.trans right.types, left.lits.trans right.lits,
    right.width.trans left.width⟩

/-- A step that keeps every floor the state already keeps grows the emission. -/
theorem grows_of_keeps {before after : FnLift}
    (kept : ∀ floor, Keeps floor before before → Keeps floor before after) : Grows before after := by
  have start (floor : Nat) (names : Names floor (count before) before.regs.val) : Keeps floor before before :=
    ⟨rfl, le_refl _, .refl _, ⟨names, rfl⟩, rfl, rfl, frozen_refl before, List.prefix_rfl, List.prefix_rfl⟩
  have wide : Names (2 ^ 32) (count before) before.regs.val := by
    intro _ id _
    have : id.val < 2 ^ 32 := by scalar_tac
    omega
  obtain ⟨lay, values, rows, ⟨_, width⟩, params, numbers, frozen, types, lits⟩ := kept _ (start _ wide)
  exact ⟨lay, values, rows, fun floor names => (kept floor (start floor names)).names, params, numbers, frozen,
    types, lits, width⟩

/-- The complete production dispatcher only extends the emitter state. This
covers all opcodes, including their error results. -/
theorem lift_instr_grows {input : LiftInput} {before after : FnLift} {index block : Usize}
    {out : core.result.Result Usize CompileError}
    (run : FnLift.lift_instr before input index block = ok (out, after)) : Grows before after :=
  grows_of_keeps fun _ held => (Worker.lift_instr before input index block held _ run).1

theorem emission_steps_grow {input : LiftInput} {block : Usize} {start finish : FnLift × Usize}
    (steps : LiftCfgSim.EmissionSteps input block start finish) : Grows start.1 finish.1 := by
  induction steps with
  | refl => exact .refl _
  | next _ _ dispatch _ ih => exact ih.trans (lift_instr_grows dispatch)

theorem block_finish_grows {input : LiftInput} {block index : Usize} {before after : FnLift}
    {out : core.result.Result Unit CompileError}
    (run : FnLift.lift_block_loop2.body input.atoms input.extra input.m input.mc input.lits
      block before index = ok (.done (out, after))) : Grows before after :=
  grows_of_keeps fun _ held =>
    (Worker.lift_block_loop2.body input.atoms input.extra input.m input.mc input.lits block before index held _ run).1

/-- Cloning a name vector returns it unchanged. -/
theorem clone_names (params : alloc.vec.Vec ssa.ValId) :
    alloc.vec.CloneVec.clone ssa.ValId.Insts.CoreCloneClone params = ok params := by
  obtain ⟨copy, run, equal⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (Slice.clone_spec (s := params.slice) (clone := ssa.ValId.Insts.CoreCloneClone.clone) (fun _ _ => rfl))
  subst copy
  unfold alloc.vec.CloneVec.clone
  change Std.bind (Slice.clone ssa.ValId.Insts.CoreCloneClone.clone params.slice) _ = _
  rw [run, bind_ok]

private theorem cleared_registers (state : FnLift) :
    Post (FnLift.lift_block_loop0 state 0#usize) (fun out => ∀ (i : Nat) (id : ssa.ValId),
      out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.val[i]? ≠ some (some id)) := by
  unfold FnLift.lift_block_loop0
  refine post_loop (invariant := fun cursor => ∀ i < cursor.2.val, ∀ id : ssa.ValId,
    cursor.1.regs.val[i]? ≠ some (some id)) (fun i inside => (Nat.not_lt_zero i inside).elim) ?_
  rintro ⟨current, r⟩ cleared
  change Post (FnLift.lift_block_loop0.body current r) _
  unfold FnLift.lift_block_loop0.body
  refine post_ite (fun _ => ?_) (fun ended => post_ok fun i id bound => ?_)
  · refine post_bind (index_mut_post _ _) ?_
    rintro ⟨_, put⟩ ⟨_, rfl⟩
    intro out run
    obtain ⟨next, advance, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run
    have step := BeamcProofs.Ssa.add1_ok _ _ advance
    intro i inside id bound
    change i < next.val at inside
    change (current.regs.set r none).val[i]? = _ at bound
    have old := (updated_entry bound).resolve_left nofun
    by_cases last : i = r.val
    · rw [alloc.vec.Vec.set_val_eq, last, List.getElem?_set_self'] at bound
      rw [← last, old] at bound
      cases bound
    · exact cleared i (by change i < r.val; omega) id old
  · have inside := (List.getElem?_eq_some_iff.mp bound).1
    have limit : ¬ r.val < current.regs.val.length := ended
    exact cleared i (by change i < r.val; change i < current.regs.val.length at inside; omega) id bound

/-- Block setup keeps the rows and allocations. It clears the registers and
binds only parameters of an existing row. -/
theorem block_start_fields {state : FnLift} {block : Usize} {start : FnLift × Usize}
    (started : LiftLiteral.BlockStarts state block start) :
    start.1.lay = state.lay ∧ start.1.val_types = state.val_types ∧ start.1.blocks = state.blocks ∧
    ∃ row ∈ state.blocks.val, ∀ (i : Nat) id, start.1.regs.val[i]? = some (some id) → id ∈ row.params.val := by
  obtain ⟨cleared, reset, setup⟩ := started
  have absent := cleared_registers state _ reset
  change ∀ (i : Nat) (id : ssa.ValId), cleared.val[i]? ≠ some (some id) at absent
  change Std.bind (alloc.vec.Vec.index _ state.ssa_of block) _ = _ at setup
  obtain ⟨number, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  simp only [lift, bind_ok] at setup
  obtain ⟨row, atRow, setup⟩ := (bind_eq_ok _ _ _).mp setup
  rw [clone_names, bind_ok] at setup
  obtain ⟨regs, bound, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain rfl := Result.ok_injective setup
  obtain ⟨inside, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ atRow
  refine ⟨rfl, rfl, rfl, _, List.getElem_mem inside, ?_⟩
  refine (post_loop (invariant := fun cursor => ∀ (i : Nat) id, cursor.1.val[i]? = some (some id) →
    id ∈ (state.blocks.val[(UScalar.cast .Usize number).val]).params.val) (property := fun out => ∀ (i : Nat) id,
      out.val[i]? = some (some id) → id ∈ (state.blocks.val[(UScalar.cast .Usize number).val]).params.val)
    (fun i id found => (absent i id found).elim) ?_) _ bound
  rintro ⟨current, k⟩ named
  change Post (FnLift.lift_block_loop1.body _ _ _ current k) _
  unfold FnLift.lift_block_loop1.body
  refine post_ite (fun _ => ?_) (fun _ => post_ok named)
  intro out run
  obtain ⟨id, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨⟨_, put⟩, update, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective run
  obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ update
  obtain ⟨member, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ read
  intro i other found
  rcases updated_entry found with fresh | old
  · obtain rfl := Option.some.inj fresh
    exact List.getElem_mem member
  · exact named i other old

private theorem cleared_width (state : FnLift) :
    Post (FnLift.lift_block_loop0 state 0#usize) (fun out =>
      out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.val.length = state.regs.val.length) := by
  unfold FnLift.lift_block_loop0
  refine post_loop (invariant := fun cursor => cursor.1.regs.val.length = state.regs.val.length) rfl ?_
  rintro ⟨current, r⟩ width
  change current.regs.val.length = state.regs.val.length at width
  change Post (FnLift.lift_block_loop0.body current r) _
  unfold FnLift.lift_block_loop0.body
  refine post_ite (fun _ => ?_) (fun _ => post_ok width)
  refine post_bind (index_mut_post _ _) ?_
  rintro ⟨_, put⟩ ⟨_, rfl⟩
  intro out run
  obtain ⟨next, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective run
  change (current.regs.set r none).val.length = _
  rw [alloc.vec.Vec.set_val_eq, List.length_set]
  exact width

/-- Block setup keeps the number of BEAM register slots. -/
theorem block_start_width {state : FnLift} {block : Usize} {start : FnLift × Usize}
    (started : LiftLiteral.BlockStarts state block start) :
    start.1.regs.val.length = state.regs.val.length := by
  obtain ⟨cleared, reset, setup⟩ := started
  have clearedWidth := cleared_width state _ reset
  change cleared.val.length = state.regs.val.length at clearedWidth
  change Std.bind (alloc.vec.Vec.index _ state.ssa_of block) _ = _ at setup
  obtain ⟨number, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  simp only [lift, bind_ok] at setup
  obtain ⟨row, atRow, setup⟩ := (bind_eq_ok _ _ _).mp setup
  rw [clone_names, bind_ok] at setup
  obtain ⟨regs, bound, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain rfl := Result.ok_injective setup
  change regs.val.length = _
  refine (post_loop (invariant := fun cursor => cursor.1.val.length = cleared.val.length)
    (property := fun out => out.val.length = cleared.val.length) rfl ?_ _ bound).trans clearedWidth
  rintro ⟨current, k⟩ width
  change current.val.length = cleared.val.length at width
  change Post (FnLift.lift_block_loop1.body _ _ _ current k) _
  unfold FnLift.lift_block_loop1.body
  refine post_ite (fun _ => ?_) (fun _ => post_ok width)
  intro out run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨⟨_, put⟩, update, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective run
  obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ update
  change (current.set _ _).val.length = _
  rw [alloc.vec.Vec.set_val_eq, List.length_set]
  exact width

/-- Block setup keeps the block parameter registers and block numbers. -/
theorem block_start_frame {state : FnLift} {block : Usize} {start : FnLift × Usize}
    (started : LiftLiteral.BlockStarts state block start) :
    start.1.param_regs = state.param_regs ∧ start.1.ssa_of = state.ssa_of ∧ start.1.new_lits = state.new_lits := by
  obtain ⟨cleared, _, setup⟩ := started
  change Std.bind (alloc.vec.Vec.index _ state.ssa_of block) _ = _ at setup
  obtain ⟨number, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  simp only [lift, bind_ok] at setup
  obtain ⟨row, atRow, setup⟩ := (bind_eq_ok _ _ _).mp setup
  rw [clone_names, bind_ok] at setup
  obtain ⟨regs, bound, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain rfl := Result.ok_injective setup
  exact ⟨rfl, rfl, rfl⟩

/-- The whole schedule keeps the block parameter registers and block numbers. -/
theorem function_steps_frame {input : LiftInput} {start finish : FnLift × Usize}
    (steps : LiftCfgSim.FunctionEmissionSteps input start finish) :
    finish.1.param_regs = start.1.param_regs ∧ finish.1.ssa_of = start.1.ssa_of := by
  induction steps with
  | refl => exact ⟨rfl, rfl⟩
  | skip _ _ _ ih => exact ih
  | emit _ _ run _ ih =>
    obtain ⟨first, last, setup, walked, stop⟩ := LiftLiteral.block_start_emission run
    obtain ⟨params, numbers, _⟩ := block_start_frame setup
    have grown := (emission_steps_grow walked).trans (block_finish_grows stop)
    exact ⟨grown.params.trans (params.trans ih.1), grown.numbers.trans (numbers.trans ih.2)⟩

/-- The remaining schedule keeps every row and allocation of a cursor. Register
names are reset at each block and need no cross-block relation. -/
theorem function_steps_grow {input : LiftInput} {start finish : FnLift × Usize}
    (steps : LiftCfgSim.FunctionEmissionSteps input start finish) :
    finish.1.lay = start.1.lay ∧ count start.1 ≤ count finish.1 ∧
      RowsGrow start.1.blocks.val finish.1.blocks.val := by
  induction steps with
  | refl => exact ⟨rfl, le_refl _, .refl _⟩
  | skip _ _ _ ih => exact ih
  | emit _ _ run _ ih =>
    obtain ⟨first, last, setup, walked, stop⟩ := LiftLiteral.block_start_emission run
    obtain ⟨lay, values, blocks, _⟩ := block_start_fields setup
    have grown := (emission_steps_grow walked).trans (block_finish_grows stop)
    obtain ⟨priorLay, priorValues, priorRows⟩ := ih
    refine ⟨grown.lay.trans (lay.trans priorLay), priorValues.trans ?_, priorRows.trans ?_⟩
    · simpa only [count, values] using grown.values
    · simpa only [blocks] using grown.rows

/-- The remaining schedule only appends value types and literal nodes. -/
theorem function_steps_kept {input : LiftInput} {start finish : FnLift × Usize}
    (steps : LiftCfgSim.FunctionEmissionSteps input start finish) :
    start.1.val_types.val <+: finish.1.val_types.val ∧ start.1.new_lits.val <+: finish.1.new_lits.val := by
  induction steps with
  | refl => exact ⟨List.prefix_rfl, List.prefix_rfl⟩
  | skip _ _ _ ih => exact ih
  | emit _ _ run _ ih =>
    obtain ⟨first, last, setup, walked, stop⟩ := LiftLiteral.block_start_emission run
    obtain ⟨_, values, _, _⟩ := block_start_fields setup
    obtain ⟨_, _, lits⟩ := block_start_frame setup
    have grown := (emission_steps_grow walked).trans (block_finish_grows stop)
    obtain ⟨priorTypes, priorLits⟩ := ih
    refine ⟨priorTypes.trans ?_, priorLits.trans ?_⟩
    · simpa only [values] using grown.types
    · simpa only [lits] using grown.lits


/-- The whole schedule keeps the number of BEAM register slots. -/
theorem function_steps_width {input : LiftInput} {start finish : FnLift × Usize}
    (steps : LiftCfgSim.FunctionEmissionSteps input start finish) :
    finish.1.regs.val.length = start.1.regs.val.length := by
  induction steps with
  | refl => rfl
  | skip _ _ _ ih => exact ih
  | emit _ _ run _ ih =>
    obtain ⟨first, last, setup, walked, stop⟩ := LiftLiteral.block_start_emission run
    have grown := (emission_steps_grow walked).trans (block_finish_grows stop)
    exact grown.width.trans ((block_start_width setup).trans ih)

end BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth
