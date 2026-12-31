import BeamcProofs.Sim.BeamToSsa.LiftEmissionEffectsData

namespace BeamcProofs.Sim.BeamToSsa.LiftEmissionEffects

set_option maxRecDepth 2048
set_option maxHeartbeats 3000000

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

namespace Worker

theorem lift_get_map_elements (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (idx : Usize) :
    Preserves (FnLift.lift_get_map_elements self input a idx) (fun out => effectTable out.2) (effectTable
      self) := by
  unfold FnLift.lift_get_map_elements
  emission_effects

theorem read_record_keys_loop.body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule) (mc
    : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg) (idx : Usize) (self :
    FnLift) (keys : alloc.vec.Vec U32) (dsts : alloc.vec.Vec ssa.ValId) (k : Usize) :
    Preserves (FnLift.read_record_keys_loop.body s a bm mc s1 entries idx self keys dsts k) (flowTable
      (fun cursor => effectTable cursor.1) (fun out => effectTable out.2.1)) (effectTable self) := by
  unfold FnLift.read_record_keys_loop.body
  emission_effects

theorem read_record_keys_loop (self : FnLift) (s : Slice String) (a : Array U32 7#usize) (bm :
    beam.BeamModule) (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg)
    (keys : alloc.vec.Vec U32) (dsts : alloc.vec.Vec ssa.ValId) (idx : Usize) (k : Usize) :
    Preserves (FnLift.read_record_keys_loop self s a bm mc s1 entries keys dsts idx k) (fun out =>
      effectTable out.2.1) (effectTable self) := by
  unfold FnLift.read_record_keys_loop
  apply preserves_loop (cursor := fun (cursor : FnLift × (alloc.vec.Vec U32) × (alloc.vec.Vec ssa.ValId)
    × Usize) => effectTable cursor.1)
  rintro ⟨x0, x1, x2, x3⟩
  apply read_record_keys_loop.body

theorem read_record_keys (self : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg) (keys :
    alloc.vec.Vec U32) (dsts : alloc.vec.Vec ssa.ValId) (idx : Usize) :
    Preserves (FnLift.read_record_keys self input entries keys dsts idx) (fun out => effectTable out.2.1)
      (effectTable self) := by
  unfold FnLift.read_record_keys
  emission_effects

theorem lift_get_record_elements (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (idx : Usize) :
    Preserves (FnLift.lift_get_record_elements self input a idx) (fun out => effectTable out.2)
      (effectTable self) := by
  unfold FnLift.lift_get_record_elements
  emission_effects

theorem read_record_fields_loop.body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule)
    (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg) (size : Option U32)
    (idx : Usize) (self : FnLift) (args : alloc.vec.Vec ssa.ValId) (keys : alloc.vec.Vec U32) (k : Usize)
    :
    Preserves (FnLift.read_record_fields_loop.body s a bm mc s1 entries size idx self args keys k)
      (flowTable (fun cursor => effectTable cursor.1) (fun out => effectTable out.2.1)) (effectTable
      self) := by
  unfold FnLift.read_record_fields_loop.body
  emission_effects

theorem read_record_fields_loop (self : FnLift) (s : Slice String) (a : Array U32 7#usize) (bm :
    beam.BeamModule) (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg)
    (size : Option U32) (args : alloc.vec.Vec ssa.ValId) (idx : Usize) (keys : alloc.vec.Vec U32) (k :
    Usize) :
    Preserves (FnLift.read_record_fields_loop self s a bm mc s1 entries size args idx keys k) (fun out =>
      effectTable out.2.1) (effectTable self) := by
  unfold FnLift.read_record_fields_loop
  apply preserves_loop (cursor := fun (cursor : FnLift × (alloc.vec.Vec ssa.ValId) × (alloc.vec.Vec U32)
    × Usize) => effectTable cursor.1)
  rintro ⟨x0, x1, x2, x3⟩
  apply read_record_fields_loop.body

theorem read_record_fields (self : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg) (size :
    Option U32) (args : alloc.vec.Vec ssa.ValId) (idx : Usize) :
    Preserves (FnLift.read_record_fields self input entries size args idx) (fun out => effectTable
      out.2.1) (effectTable self) := by
  unfold FnLift.read_record_fields
  emission_effects

theorem lift_put_record (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (idx : Usize) :
    Preserves (FnLift.lift_put_record self input a idx) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.lift_put_record
  emission_effects

theorem lift_update_record (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (idx : Usize) :
    Preserves (FnLift.lift_update_record self input a idx) (fun out => effectTable out.2) (effectTable
      self) := by
  unfold FnLift.lift_update_record
  emission_effects

theorem lift_map_or_record (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx :
    Usize) :
    Preserves (FnLift.lift_map_or_record self input a op idx) (fun out => effectTable out.2) (effectTable
      self) := by
  unfold FnLift.lift_map_or_record
  emission_effects

theorem lift_nif_start (self : FnLift) (input : LiftInput) (idx : Usize) :
    Preserves (FnLift.lift_nif_start self input idx) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.lift_nif_start
  emission_effects

theorem lift_metadata (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize) :
    Preserves (FnLift.lift_metadata self input a op idx) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.lift_metadata
  emission_effects

theorem call_target (self : FnLift) (callee : ssa.program.Callee) :
    Preserves (FnLift.call_target self callee) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.call_target
  emission_effects

theorem lift_bif (self : FnLift) (input : LiftInput) (fail1 : beam.BeamArg) («bif» : beam.BeamArg)
    (args_a : Slice beam.BeamArg) (dst : beam.BeamArg) («at» : Usize) :
    Preserves (FnLift.lift_bif self input fail1 «bif» args_a dst «at») (fun out => effectTable out.2)
      (effectTable self) := by
  unfold FnLift.lift_bif
  emission_effects

theorem lift_named_call (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize) :
    Preserves (FnLift.lift_named_call self input a op idx) (fun out => effectTable out.2) (effectTable
      self) := by
  unfold FnLift.lift_named_call
  emission_effects

theorem lift_receive (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize) :
    Preserves (FnLift.lift_receive self input a op idx) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.lift_receive
  emission_effects

theorem lift_runtime (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize) :
    Preserves (FnLift.lift_runtime self input a op idx) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.lift_runtime
  emission_effects

theorem init_y_nil_loop.body (n : U32) (self : FnLift) (y : U32) :
    Preserves (FnLift.init_y_nil_loop.body n self y) (flowTable (fun cursor => effectTable cursor.1)
      effectTable) (effectTable self) := by
  unfold FnLift.init_y_nil_loop.body
  emission_effects

theorem init_y_nil_loop (self : FnLift) (n : U32) (y : U32) :
    Preserves (FnLift.init_y_nil_loop self n y) effectTable (effectTable self) := by
  unfold FnLift.init_y_nil_loop
  apply preserves_loop (cursor := fun (cursor : FnLift × U32) => effectTable cursor.1)
  rintro ⟨x0, x1⟩
  apply init_y_nil_loop.body

theorem init_y_nil (self : FnLift) (n : U32) :
    Preserves (FnLift.init_y_nil self n) effectTable (effectTable self) := by
  unfold FnLift.init_y_nil
  emission_effects

theorem kill_y_loop.body (self : FnLift) (y : U32) :
    Preserves (FnLift.kill_y_loop.body self y) (flowTable (fun cursor => effectTable cursor.1)
      stackLoopFields) (effectTable self) := by
  unfold FnLift.kill_y_loop.body
  emission_effects

theorem kill_y_loop (self : FnLift) (y : U32) :
    Preserves (FnLift.kill_y_loop self y) stackLoopFields (effectTable self) := by
  unfold FnLift.kill_y_loop
  apply preserves_loop (cursor := fun (cursor : FnLift × U32) => effectTable cursor.1)
  rintro ⟨x0, x1⟩
  apply kill_y_loop.body

theorem kill_y (self : FnLift) :
    Preserves (FnLift.kill_y self) effectTable (effectTable self) := by
  unfold FnLift.kill_y
  emission_effects

theorem lift_init_yregs_loop.body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule) (mc :
    ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (idx : Usize) (l : Slice beam.BeamArg) (self : FnLift)
    (k : Usize) :
    Preserves (FnLift.lift_init_yregs_loop.body s a bm mc s1 idx l self k) (flowTable (fun cursor =>
      effectTable cursor.1) (fun out => effectTable out.2)) (effectTable self) := by
  unfold FnLift.lift_init_yregs_loop.body
  emission_effects

theorem lift_init_yregs_loop (self : FnLift) (s : Slice String) (a : Array U32 7#usize) (bm :
    beam.BeamModule) (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (idx : Usize) (l : Slice
    beam.BeamArg) (k : Usize) :
    Preserves (FnLift.lift_init_yregs_loop self s a bm mc s1 idx l k) (fun out => effectTable out.2)
      (effectTable self) := by
  unfold FnLift.lift_init_yregs_loop
  apply preserves_loop (cursor := fun (cursor : FnLift × Usize) => effectTable cursor.1)
  rintro ⟨x0, x1⟩
  apply lift_init_yregs_loop.body

theorem lift_init_yregs (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (idx : Usize) :
    Preserves (FnLift.lift_init_yregs self input a idx) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.lift_init_yregs
  emission_effects

theorem lift_stack (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize) :
    Preserves (FnLift.lift_stack self input a op idx) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.lift_stack
  emission_effects

theorem lift_instr (self : FnLift) (input : LiftInput) (idx : Usize) (b : Usize) :
    Preserves (FnLift.lift_instr self input idx b) (fun out => effectTable out.2) (effectTable self) := by
  delta FnLift.lift_instr
  emission_effects

theorem lift_block_loop2.body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule) (mc :
    ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (b : Usize) (self : FnLift) (i : Usize) :
    Preserves (FnLift.lift_block_loop2.body s a bm mc s1 b self i) (flowTable (fun cursor => effectTable
      cursor.1) (fun out => effectTable out.2)) (effectTable self) := by
  unfold FnLift.lift_block_loop2.body
  emission_effects

end Worker

private theorem handler_fields {before after : FnLift}
    (same : effectTable after = effectTable before) :
    LiftLiteral.HandlerEffects after = LiftLiteral.HandlerEffects before := by
  have index := congrArg Prod.fst same
  have effects := congrArg (fun table => table.2.1) same
  change after.fi.start = before.fi.start at index
  change after.effs = before.effs at effects
  unfold LiftLiteral.HandlerEffects
  rw [index, effects]

/-- The real instruction dispatcher preserves the complete cached effect
table and the function-relative address used to read it. -/
theorem lift_instr_effect_table {input : LiftInput} {before after : FnLift} {index block : Usize}
    {out : core.result.Result Usize CompileError}
    (run : FnLift.lift_instr before input index block = ok (out, after)) :
    after.fi.start = before.fi.start ∧ after.effs = before.effs := by
  have same := Worker.lift_instr before input index block (out, after) run
  exact ⟨congrArg Prod.fst same, congrArg (fun table => table.2.1) same⟩

theorem lift_instr_handler_effects {input : LiftInput} {before after : FnLift} {index block : Usize}
    {out : core.result.Result Usize CompileError}
    (run : FnLift.lift_instr before input index block = ok (out, after)) :
    LiftLiteral.HandlerEffects after = LiftLiteral.HandlerEffects before :=
  handler_fields (Worker.lift_instr before input index block (out, after) run)

private theorem instruction_path_table {input : LiftInput} {block : Usize} {start finish : FnLift × Usize}
    (steps : LiftCfgSim.EmissionSteps input block start finish) :
    effectTable finish.1 = effectTable start.1 := by
  induction steps with
  | refl => rfl
  | next _ _ dispatch _ ih => exact (Worker.lift_instr _ _ _ _ _ dispatch).trans ih

theorem emission_steps_effect_table {input : LiftInput} {block : Usize} {start finish : FnLift × Usize}
    (steps : LiftCfgSim.EmissionSteps input block start finish) :
    finish.1.fi.start = start.1.fi.start ∧ finish.1.effs = start.1.effs :=
  ⟨congrArg Prod.fst (instruction_path_table steps), congrArg (fun table => table.2.1) (instruction_path_table steps)⟩

theorem emission_steps_handler_effects {input : LiftInput} {block : Usize} {start finish : FnLift × Usize}
    (steps : LiftCfgSim.EmissionSteps input block start finish) :
    LiftLiteral.HandlerEffects finish.1 = LiftLiteral.HandlerEffects start.1 :=
  handler_fields (instruction_path_table steps)

private theorem block_finish_effect_table {input : LiftInput} {block index : Usize}
    {before after : FnLift} {out : core.result.Result Unit CompileError}
    (run : FnLift.lift_block_loop2.body input.atoms input.extra input.m input.mc input.lits
      block before index = ok (.done (out, after))) :
    effectTable after = effectTable before :=
  Worker.lift_block_loop2.body input.atoms input.extra input.m input.mc input.lits
    block before index (.done (out, after)) run

private theorem block_start_table {state : FnLift} {block : Usize} {start : FnLift × Usize}
    (started : LiftLiteral.BlockStarts state block start) : effectTable start.1 = effectTable state := by
  obtain ⟨_, _, setup⟩ := started
  change Std.bind (alloc.vec.Vec.index _ state.ssa_of block) _ = _ at setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  simp only [lift, bind_ok] at setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain rfl := Result.ok_injective setup
  rfl

private theorem full_block_effect_table {input : LiftInput} {block : Usize} {before after : FnLift}
    (run : FnLift.lift_block before input block = ok (.Ok (), after)) :
    effectTable after = effectTable before := by
  obtain ⟨start, finish, setup, walked, stop⟩ := LiftLiteral.block_start_emission run
  exact (block_finish_effect_table stop).trans
    ((instruction_path_table walked).trans (block_start_table setup))

theorem lift_block_handler_effects {input : LiftInput} {block : Usize} {before after : FnLift}
    (run : FnLift.lift_block before input block = ok (.Ok (), after)) :
    LiftLiteral.HandlerEffects after = LiftLiteral.HandlerEffects before :=
  handler_fields (full_block_effect_table run)

private theorem block_path_table {input : LiftInput} {start finish : FnLift × Usize}
    (steps : LiftCfgSim.FunctionEmissionSteps input start finish) :
    effectTable finish.1 = effectTable start.1 := by
  induction steps with
  | refl => rfl
  | skip _ _ _ ih => exact ih
  | emit _ _ run _ ih => exact (full_block_effect_table run).trans ih

/-- The emission frame: the fields every emission step reads but never
writes, other than the handler effect table. -/
structure EmissionFrame (after before : FnLift) : Prop where
  starts : after.bstart = before.bstart
  entries : after.entry_state = before.entry_state
  params : after.param_regs = before.param_regs
  numbers : after.ssa_of = before.ssa_of
  lay : after.lay = before.lay
  litBase : after.lit_base = before.lit_base

private theorem table_frame {before after : FnLift} (same : effectTable after = effectTable before) :
    EmissionFrame after before :=
  ⟨congrArg (fun table => table.2.2.1) same, congrArg (fun table => table.2.2.2.1) same,
    congrArg (fun table => table.2.2.2.2.1) same, congrArg (fun table => table.2.2.2.2.2.1) same,
    congrArg (fun table => table.2.2.2.2.2.2.1) same, congrArg (fun table => table.2.2.2.2.2.2.2) same⟩

/-- The function schedule keeps the emission frame. -/
theorem function_emission_frame {input : LiftInput} {start finish : FnLift × Usize}
    (steps : LiftCfgSim.FunctionEmissionSteps input start finish) : EmissionFrame finish.1 start.1 :=
  table_frame (block_path_table steps)

/-- A block's dispatcher walk keeps the emission frame. -/
theorem emission_frame {input : LiftInput} {block : Usize} {start finish : FnLift × Usize}
    (steps : LiftCfgSim.EmissionSteps input block start finish) : EmissionFrame finish.1 start.1 :=
  table_frame (instruction_path_table steps)

/-- A production block start keeps the emission frame. -/
theorem block_start_frame {state : FnLift} {block : Usize} {start : FnLift × Usize}
    (started : LiftLiteral.BlockStarts state block start) : EmissionFrame start.1 state :=
  table_frame (block_start_table started)

theorem function_emission_effect_table {input : LiftInput} {start finish : FnLift × Usize}
    (steps : LiftCfgSim.FunctionEmissionSteps input start finish) :
    finish.1.fi.start = start.1.fi.start ∧ finish.1.effs = start.1.effs :=
  ⟨congrArg Prod.fst (block_path_table steps), congrArg (fun table => table.2.1) (block_path_table steps)⟩

theorem function_emission_handler_effects {input : LiftInput} {start finish : FnLift × Usize}
    (steps : LiftCfgSim.FunctionEmissionSteps input start finish) :
    LiftLiteral.HandlerEffects finish.1 = LiftLiteral.HandlerEffects start.1 :=
  handler_fields (block_path_table steps)

end BeamcProofs.Sim.BeamToSsa.LiftEmissionEffects
