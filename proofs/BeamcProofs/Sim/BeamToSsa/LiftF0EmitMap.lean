import BeamcProofs.Sim.BeamToSsa.LiftF0EmitBif
import BeamcProofs.Opt.Extracted.LiftConstructors

/-! The lifter's emitters on the map instructions: `put_map_assoc` (154), `put_map_exact` (155),
`has_map_fields` (157) and `get_map_elements` (158). A `put_map` has fail label 0
(`LiftAdmit.putMapShape`) and no handler is open, so its row has no failure edge; `has_map_fields` is a
test like the type tests; `get_map_elements` is the one row with an edge, to the jump block `trampoline`
appends (`LiftF0Compact.F0EdgePrim`). `LiftF0EmitFlow.lean` collects these cases with the other opcodes
(`emits_wide`). -/

namespace BeamcProofs.Sim.BeamToSsa.LiftF0Rows

set_option maxHeartbeats 3000000
set_option maxRecDepth 2048

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth (Post)
open BeamcProofs.Sim.BeamToSsa.LiftF0Compact (F0Emit)
open BeamcProofs.Sim.BeamToSsa.LiftAdmit

variable {direct made : ssa.FuncId → Nat → Prop}

open private first_operand from BeamcProofs.Sim.BeamToSsa.LiftF0EmitBif

/-! ## `put_map_assoc` and `put_map_exact` -/

/-- The row of a `put_map` without a failure edge is an F0 row. -/
theorem map_put_instr_f0 {d : ssa.ValId} {args : alloc.vec.Vec ssa.ValId} {isExact : Bool} {ins : ssa.SsaInstr}
    (built : ssa.lift.map_put_instr d args none isExact = ok ins) : F0Emit direct made ins := by
  obtain ⟨_, rfl, _⟩ := BeamcProofs.Opt.Extracted.LiftConstructors.map_put_emission built
  cases isExact <;> simp [F0Emit, LiftF0Compact.F0Prim]

/-- The map and the pairs read, one fresh value, the row and the write. -/
theorem lift_put_map_steps {avoid rows : Nat} (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    {op : U16} (idx : Usize) (opIs : op = 154#u16 ∨ op = 155#u16) (noFail : a.val[0]? = some (.Label 0#u32))
    (good : Good direct made avoid rows s) (noHandler : s.hstack.val = []) :
    Post (FnLift.lift_map_or_record s input a op idx) (fun out => Steps direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_map_or_record at run
  rcases opIs with rfl | rfl
  all_goals
    reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r, s1⟩, readRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have first := read_steps s input _ idx good _ readRun
    have stack1 : s1.hstack = s.hstack := LiftStackFields.Worker.read s input _ idx _ readRun
    try_ok r val else first
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r1, s2⟩, listRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have second := first.trans (read_list_steps s1 input _ idx first.1 _ listRun)
    have stack2 : s2.hstack = s1.hstack := LiftStackFields.Worker.read_list s1 input _ idx _ listRun
    try_ok r1 values else second
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨failure, failRead, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r2, s3⟩, failRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have edge : FnLift.fail_edge s2 input (.Label 0#u32) idx = ok (.Ok none, s2) := by
      unfold FnLift.fail_edge
      exact exc_edge_empty s2 input idx (by rw [stack2, stack1]; exact noHandler)
    rw [first_operand noFail failRead, edge] at failRun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective failRun)
    obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨⟨d, s4⟩, newRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have third := second.trans (new_val_steps s2 _ second.1 _ newRun)
    obtain ⟨si, siRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨s5, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have fourth := third.trans (emit_f0 s4 si (map_put_instr_f0 siRun) third.1 s5 emitRun)
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r3, s6⟩, writeRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have fifth := fourth.trans (write_steps s5 input _ d idx fourth.1 _ writeRun)
    try_ok r3 _u else fifth
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact fifth

/-! ## `has_map_fields` -/

/-- The map and the keys read, the test row and `branch_on`. -/
theorem lift_map_fields_f0 {avoid rows : Nat} (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (idx : Usize) (good : Good direct made avoid rows s) :
    Post (FnLift.lift_guard s input a 157#u16 idx) (fun out => Lifted direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_guard at run
  reduce_at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨r, s1⟩, readRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have first := read_steps s input _ idx good _ readRun
  try_ok r val else first.lifted
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨r1, s2⟩, listRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have second := first.trans (read_list_steps s1 input _ idx first.1 _ listRun)
  try_ok r1 keys else second.lifted
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨r2, s3⟩, testRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have third := second.then_lifted (test_f0 s2 input _ _ _ idx (by trivial) second.1 _ testRun)
  try_ok r2 _u else third
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact third

/-! ## `get_map_elements` -/

/-- `trampoline` appends a block of no rows that jumps to the label's block. -/
theorem trampoline_steps {avoid rows : Nat} (s : FnLift) (input : LiftInput) (lab : U32) (at' : Usize)
    (good : Good direct made avoid rows s) :
    Post (FnLift.trampoline s input lab at') (fun out => Steps direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.trampoline at run
  obtain ⟨r, _, run⟩ := (bind_eq_ok _ _ _).mp run
  try_ok r val else (Steps.refl good)
  obtain ⟨tb, args⟩ := val
  reduce_at run
  obtain ⟨⟨t, s1⟩, newRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have first := (new_block_good s good _ newRun).1
  obtain ⟨i, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨sb, back⟩, idxRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact first.trans (rows_set_term_at s1 i first.1 idxRun (.Jump tb args) trivial)

/-- `read_map_keys`: the keys read, a fresh value per pair. -/
theorem read_map_keys_steps {avoid rows : Nat} (s : FnLift) (input : LiftInput) (l : Slice beam.BeamArg)
    (keys dsts : alloc.vec.Vec ssa.ValId) (at' : Usize) (good : Good direct made avoid rows s) :
    Post (FnLift.read_map_keys s input l keys dsts at') (fun out => Steps direct made avoid rows s out.2.1) := by
  rintro ⟨res, after, keysOut, dstsOut⟩ run
  unfold FnLift.read_map_keys FnLift.read_map_keys_loop at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun state : FnLift × alloc.vec.Vec ssa.ValId × alloc.vec.Vec ssa.ValId × Usize =>
      Steps direct made avoid rows s state.1)
    (fun out : (core.result.Result Unit CompileError) × FnLift × alloc.vec.Vec ssa.ValId ×
      alloc.vec.Vec ssa.ValId => Steps direct made avoid rows s out.2.1) ?_ ?_ _ _ (Steps.refl good) run
  · rintro ⟨cur, ks, ds, k⟩ next held step
    simp only [FnLift.read_map_keys_loop.body] at step
    obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · obtain ⟨ba, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, s1⟩, readRun, step⟩ := (bind_eq_ok _ _ _).mp step
      have second := held.trans (read_steps cur _ ba at' held.1 _ readRun)
      obtain ⟨cf, cfRun, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Ok val =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        reduce_at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨vi, s2⟩, newRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        exact second.trans (new_val_steps s1 _ second.1 _ newRun)
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        reduce_at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · cases Result.ok_injective step
  · rintro ⟨cur, ks, ds, k⟩ final held step
    simp only [FnLift.read_map_keys_loop.body] at step
    obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · obtain ⟨ba, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, s1⟩, readRun, step⟩ := (bind_eq_ok _ _ _).mp step
      have second := held.trans (read_steps cur _ ba at' held.1 _ readRun)
      obtain ⟨cf, cfRun, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Ok val =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        reduce_at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        reduce_at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        exact second
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact held

/-- `write_element_dsts`: one write per pair. -/
theorem write_element_dsts_steps {avoid rows : Nat} (s : FnLift) (input : LiftInput) (l : Slice beam.BeamArg)
    (dsts : Slice ssa.ValId) (at' : Usize) (good : Good direct made avoid rows s) :
    Post (FnLift.write_element_dsts s input l dsts at') (fun out => Steps direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.write_element_dsts FnLift.write_element_dsts_loop at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun state : FnLift × Usize => Steps direct made avoid rows s state.1)
    (fun out : (core.result.Result Unit CompileError) × FnLift =>
      Steps direct made avoid rows s out.2) ?_ ?_ _ _ (Steps.refl good) run
  · rintro ⟨cur, k⟩ next held step
    simp only [FnLift.write_element_dsts_loop.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨ba, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨vi, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, s1⟩, writeRun, step⟩ := (bind_eq_ok _ _ _).mp step
      have second := held.trans (write_steps cur _ ba vi at' held.1 _ writeRun)
      obtain ⟨cf, cfRun, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        reduce_at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        exact second
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        reduce_at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · cases Result.ok_injective step
  · rintro ⟨cur, k⟩ final held step
    simp only [FnLift.write_element_dsts_loop.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨ba, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨vi, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, s1⟩, writeRun, step⟩ := (bind_eq_ok _ _ _).mp step
      have second := held.trans (write_steps cur _ ba vi at' held.1 _ writeRun)
      obtain ⟨cf, cfRun, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        reduce_at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        reduce_at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        exact second
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact held

/-- The map and the keys read, the jump block, the row with its edge and the writes. -/
theorem lift_get_map_steps {avoid rows : Nat} (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (idx : Usize) (good : Good direct made avoid rows s) :
    Post (FnLift.lift_get_map_elements s input a idx) (fun out => Steps direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_get_map_elements at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨l, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨r, s1⟩, readRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have first := read_steps s input _ idx good _ readRun
  try_ok r val else first
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨r1, s2, keys, dsts⟩, keysRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have second := first.trans (read_map_keys_steps s1 input l _ _ idx first.1 _ keysRun)
  try_ok r1 _u else second
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨r2, s3⟩, jumpRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have third := second.trans (trampoline_steps s2 input _ idx second.1 _ jumpRun)
  try_ok r2 edge else third
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨s4, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have fourth := third.trans (emit_f0 s3 _ (by trivial) third.1 s4 emitRun)
  exact fourth.trans (write_element_dsts_steps s4 input l _ idx fourth.1 _ run)

/-! ## The `emits` field -/

theorem emit_putMap {code : U16} (opIs : code = 154#u16 ∨ code = 155#u16) : EmitOk ⟨code.val, putMapShape⟩ := by
  emit_start
  have h : ins.opcode = code := UScalar.eq_of_val_eq op
  rw [h] at run
  have noFail : (alloc.vec.Vec.deref ins.args).val[0]? = some (.Label 0#u32) := by
    obtain ⟨_, _, _, _, args, _⟩ := shape
    rw [BeamcProofs.Ssa.deref_val, args]
    rfl
  have put := lift_put_map_steps s input (alloc.vec.Vec.deref ins.args) idx opIs noFail good noHandler
  rcases opIs with rfl | rfl
  all_goals
    reduce_at run
    obtain ⟨⟨r, s1⟩, putRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step := put _ putRun
    forward_state <;> exact step.lifted

theorem emit_mapFields {operands : beam.BeamInstr → Prop} : EmitOk ⟨157, operands⟩ := by
  emit_start
  have h : ins.opcode = 157#u16 := UScalar.eq_of_val_eq (by simpa using op)
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, guardRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step := lift_map_fields_f0 s input _ idx good _ guardRun
  forward_state <;> exact step

theorem emit_getMap {operands : beam.BeamInstr → Prop} : EmitOk ⟨158, operands⟩ := by
  emit_start
  have h : ins.opcode = 158#u16 := UScalar.eq_of_val_eq (by simpa using op)
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, mapRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step : Steps direct made avoid rows s s1 := by
    unfold FnLift.lift_map_or_record at mapRun
    reduce_at mapRun
    obtain ⟨⟨r1, s2⟩, getRun, mapRun⟩ := (bind_eq_ok _ _ _).mp mapRun
    have get := lift_get_map_steps s input _ idx good _ getRun
    obtain ⟨cf, cfRun, mapRun⟩ := (bind_eq_ok _ _ _).mp mapRun
    cases r1 <;> simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun <;>
      obtain rfl := Result.ok_injective cfRun <;> reduce_at mapRun
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective mapRun)
      exact get
    · obtain ⟨_, _, mapRun⟩ := (bind_eq_ok _ _ _).mp mapRun
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective mapRun)
      exact get
  forward_state <;> exact step.lifted

theorem emit_putMap_wide {code : U16} (opIs : code = 154#u16 ∨ code = 155#u16) :
    EmitOk ⟨code.val, wideShape code.val⟩ := by
  have shape : wideShape code.val = putMapShape := by
    rcases opIs with rfl | rfl <;> simp [wideShape, bifOpcodes]
  rw [shape]
  exact @emit_putMap code opIs

/-! ## `update_record` -/

/-- The row of an `update_record` without a failure edge is an F0 row. -/
theorem record_update_instr_f0 {d : ssa.ValId} {args : alloc.vec.Vec ssa.ValId} {size : U32}
    {indices : alloc.vec.Vec U32} {inplace : Bool} {ins : ssa.SsaInstr}
    (built : ssa.lift.record_update_instr d args size indices inplace = ok ins) :
    F0Emit direct made ins := by
  obtain ⟨_, rfl, _⟩ := BeamcProofs.Opt.Extracted.LiftConstructors.record_update_emission built
  simp [F0Emit, LiftF0Compact.F0Prim]

/-- Reading the field pairs of `update_record` only appends reads and leaves the handler stack alone. -/
theorem read_record_fields_steps {avoid rows : Nat} (s : FnLift) (input : LiftInput)
    (entries : Slice beam.BeamArg) (size : Option U32) (args : alloc.vec.Vec ssa.ValId) (idx : Usize)
    (good : Good direct made avoid rows s) :
    Post (FnLift.read_record_fields s input entries size args idx)
      (fun out => Steps direct made avoid rows s out.2.1 ∧ out.2.1.hstack = s.hstack) := by
  rintro ⟨res, after, vals⟩ run
  unfold FnLift.read_record_fields FnLift.read_record_fields_loop at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun state : FnLift × alloc.vec.Vec ssa.ValId × alloc.vec.Vec U32 × Usize =>
      Steps direct made avoid rows s state.1 ∧ state.1.hstack = s.hstack)
    (fun out : (core.result.Result (alloc.vec.Vec U32) CompileError) × FnLift × alloc.vec.Vec ssa.ValId =>
      Steps direct made avoid rows s out.2.1 ∧ out.2.1.hstack = s.hstack)
    ?_ ?_ _ _ ⟨Steps.refl good, rfl⟩ run
  · rintro ⟨cur, curArgs, keys, k⟩ next ⟨held, hs⟩ step
    simp only [FnLift.read_record_fields_loop.body] at step
    obtain ⟨i, _, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · obtain ⟨ba, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨r, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨cf, cfRun, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Ok val =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        reduce_at step
        obtain ⟨keys1, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨ba1, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨r1, s1⟩, readRun, step⟩ := (bind_eq_ok _ _ _).mp step
        have second := held.trans (read_steps cur _ ba1 idx held.1 _ readRun)
        have stack1 : s1.hstack = cur.hstack := LiftStackFields.Worker.read cur _ ba1 idx _ readRun
        obtain ⟨cf1, cf1Run, step⟩ := (bind_eq_ok _ _ _).mp step
        cases r1 with
        | Ok val1 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
          obtain rfl := Result.ok_injective cf1Run
          reduce_at step
          obtain ⟨args1, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨k1, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain rfl := ControlFlow.cont.inj (Result.ok_injective step)
          exact ⟨second, stack1.trans hs⟩
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
          obtain rfl := Result.ok_injective cf1Run
          reduce_at step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          exact absurd step (by simp)
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        reduce_at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        exact absurd step (by simp)
    · exact absurd step (by simp)
  · rintro ⟨cur, curArgs, keys, k⟩ out ⟨held, hs⟩ step
    simp only [FnLift.read_record_fields_loop.body] at step
    obtain ⟨i, _, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · obtain ⟨ba, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨r, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨cf, cfRun, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Ok val =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        reduce_at step
        obtain ⟨keys1, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨ba1, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨r1, s1⟩, readRun, step⟩ := (bind_eq_ok _ _ _).mp step
        have second := held.trans (read_steps cur _ ba1 idx held.1 _ readRun)
        have stack1 : s1.hstack = cur.hstack := LiftStackFields.Worker.read cur _ ba1 idx _ readRun
        obtain ⟨cf1, cf1Run, step⟩ := (bind_eq_ok _ _ _).mp step
        cases r1 with
        | Ok val1 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
          obtain rfl := Result.ok_injective cf1Run
          reduce_at step
          obtain ⟨args1, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨k1, _, step⟩ := (bind_eq_ok _ _ _).mp step
          exact absurd step (by simp)
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
          obtain rfl := Result.ok_injective cf1Run
          reduce_at step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
          exact ⟨second, stack1.trans hs⟩
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        reduce_at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
        exact ⟨held, hs⟩
    · obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
      exact ⟨held, hs⟩

/-- The tuple source and the field pairs read, one fresh value, the row and the write. -/
theorem lift_update_record_steps {avoid rows : Nat} (s : FnLift) (input : LiftInput)
    (a : Slice beam.BeamArg) (idx : Usize) (good : Good direct made avoid rows s)
    (noHandler : s.hstack.val = []) :
    Post (FnLift.lift_update_record s input a idx) (fun out => Steps direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_update_record at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact Steps.refl good
  · obtain ⟨size, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨l, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r, s1⟩, readRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have first := read_steps s input _ idx good _ readRun
    have stack1 : s1.hstack = s.hstack := LiftStackFields.Worker.read s input _ idx _ readRun
    try_ok r val else first
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r1, s2, ret1⟩, fieldsRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨second0, stack2⟩ := read_record_fields_steps s1 input l (some size) _ idx first.1 _ fieldsRun
    have second := first.trans second0
    try_ok r1 val1 else second
    obtain ⟨⟨r2, s3⟩, excRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have edge : FnLift.exc_edge s2 input idx = ok (.Ok none, s2) :=
      exc_edge_empty s2 input idx (by rw [stack2, stack1]; exact noHandler)
    rw [edge] at excRun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective excRun)
    obtain ⟨cf2, cf2Run, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf2Run
    obtain rfl := Result.ok_injective cf2Run
    reduce_at run
    obtain ⟨⟨d, s4⟩, newRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have third := second.trans (new_val_steps s2 _ second.1 _ newRun)
    obtain ⟨si, siRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl, _⟩ := BeamcProofs.Opt.Extracted.LiftConstructors.record_update_emission siRun
    reduce_at run
    obtain ⟨s5, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have fourth := third.trans (emit_f0 s4 _ (record_update_instr_f0 siRun) third.1 s5 emitRun)
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r3, s6⟩, writeRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have fifth := fourth.trans (write_steps s5 input _ d idx fourth.1 _ writeRun)
    try_ok r3 _u else fifth
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact fifth

theorem emit_updateRecord {operands : beam.BeamInstr → Prop} : EmitOk ⟨181, operands⟩ := by
  emit_start
  have h : ins.opcode = 181#u16 := UScalar.eq_of_val_eq (by simpa using op)
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, mapRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step : Steps direct made avoid rows s s1 := by
    unfold FnLift.lift_map_or_record at mapRun
    reduce_at mapRun
    obtain ⟨⟨r1, s2⟩, updRun, mapRun⟩ := (bind_eq_ok _ _ _).mp mapRun
    have upd := lift_update_record_steps s input _ idx good noHandler _ updRun
    obtain ⟨cf, cfRun, mapRun⟩ := (bind_eq_ok _ _ _).mp mapRun
    cases r1 <;> simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun <;>
      obtain rfl := Result.ok_injective cfRun <;> reduce_at mapRun
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective mapRun)
      exact upd
    · obtain ⟨_, _, mapRun⟩ := (bind_eq_ok _ _ _).mp mapRun
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective mapRun)
      exact upd
  forward_state <;> exact step.lifted

/-! ## `bs_create_bin` -/

/-- The row of a `bs_create_bin` without a failure edge is an F0 row. -/
theorem bitstring_create_instr_f0 {d : ssa.ValId} {args : alloc.vec.Vec ssa.ValId} {unit : U32}
    {segments : alloc.vec.Vec ssa.BsSegment} {ins : ssa.SsaInstr}
    (built : ssa.lift.bitstring_create_instr d args none unit segments = ok ins) :
    F0Emit direct made ins := by
  obtain ⟨_, rfl, _⟩ := BeamcProofs.Opt.Extracted.LiftConstructors.bitstring_create_emission built
  simp [F0Emit, LiftF0Compact.F0Prim]

/-- Reading one `bs_create_bin` segment only appends reads and leaves the handler stack alone. -/
private def segOffsetArg (entries : Slice beam.BeamArg) (k off : Usize) : Result beam.BeamArg := do
  let slot ← k + off
  Slice.index_usize entries slot

private def segChecked {α : Type} (status : Result (core.result.Result α CompileError)) (state : FnLift) :
    Result (core.result.Result α CompileError × FnLift) := do
  let r ← status
  ok (r, state)

private def segCont {α : Type} (first : Result (core.result.Result α CompileError × FnLift))
    (args : alloc.vec.Vec ssa.ValId)
    (next : α → FnLift → Result (core.result.Result ssa.BsSegment CompileError × FnLift × alloc.vec.Vec ssa.ValId)) :
    Result (core.result.Result ssa.BsSegment CompileError × FnLift × alloc.vec.Vec ssa.ValId) := do
  let (result, state) ← first
  let flow ← core.result.Result.Insts.CoreOpsTry.branch result
  match flow with
  | .Continue value => next value state
  | .Break residual =>
    let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      ssa.BsSegment (core.convert.FromSame CompileError) residual
    ok (error, state, args)

private def segKind (tagText : Str) : Result (Option ssa.BsKind) := do
  let integer ← Str.Insts.CoreCmpPartialEqStr.eq tagText (toStr "integer")
  if integer then ok (some .Integer)
  else
    let binary ← Str.Insts.CoreCmpPartialEqStr.eq tagText (toStr "binary")
    if binary then ok (some .Binary)
    else
      let real ← Str.Insts.CoreCmpPartialEqStr.eq tagText (toStr "float")
      if real then ok (some .Float)
      else
        let string ← Str.Insts.CoreCmpPartialEqStr.eq tagText (toStr "string")
        if string then ok (some .String)
        else
          let utf8 ← Str.Insts.CoreCmpPartialEqStr.eq tagText (toStr "utf8")
          if utf8 then ok (some .Utf8)
          else
            let utf16 ← Str.Insts.CoreCmpPartialEqStr.eq tagText (toStr "utf16")
            if utf16 then ok (some .Utf16)
            else
              let utf32 ← Str.Insts.CoreCmpPartialEqStr.eq tagText (toStr "utf32")
              if utf32 then ok (some .Utf32)
              else
                let append ← Str.Insts.CoreCmpPartialEqStr.eq tagText (toStr "append")
                if append then ok (some .Append)
                else
                  let privateAppend ← Str.Insts.CoreCmpPartialEqStr.eq tagText (toStr "private_append")
                  if privateAppend then ok (some .PrivateAppend)
                  else ok none

private def segBytes (state : FnLift) (input : LiftInput) (desc : ssa.BsSegment)
    (off len : Usize) (args : alloc.vec.Vec ssa.ValId) (index : Usize) :
    Result (core.result.Result ssa.BsSegment CompileError × FnLift × alloc.vec.Vec ssa.ValId) := do
  if off > input.m.strings.len then
    let error ← FnLift.err state input (toStr "bs_create_bin string outside the string table") index
    ok (.Err error, state, args)
  else
    let available ← input.m.strings.len - off
    if len > available then
      let error ← FnLift.err state input (toStr "bs_create_bin string outside the string table") index
      ok (.Err error, state, args)
    else
      let stop ← off + len
      let source ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
        input.m.strings { start := off, «end» := stop }
      let bytes ← alloc.slice.Slice.to_vec core.clone.CloneU8 source
      ok (.Ok { desc with bytes }, state, args)

private def segReadString (state : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg)
    (k : Usize) (desc : ssa.BsSegment) (sizeSlot : Result Usize) (args : alloc.vec.Vec ssa.ValId)
    (index : Usize) :
    Result (core.result.Result ssa.BsSegment CompileError × FnLift × alloc.vec.Vec ssa.ValId) := do
  let offArg ← segOffsetArg entries k 4#usize
  segCont (segChecked (FnLift.uarg state input offArg index) state) args fun off _ => do
    let lenSlot ← sizeSlot
    let lenArg ← Slice.index_usize entries lenSlot
    segCont (segChecked (FnLift.uarg state input lenArg index) state) args fun len _ =>
      segBytes state input desc (UScalar.cast .Usize off) (UScalar.cast .Usize len) args index

private def segReadValues (state : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg)
    (k : Usize) (desc : ssa.BsSegment) (sizeSlot : Result Usize) (args : alloc.vec.Vec ssa.ValId)
    (index : Usize) :
    Result (core.result.Result ssa.BsSegment CompileError × FnLift × alloc.vec.Vec ssa.ValId) := do
  let valueArg ← segOffsetArg entries k 4#usize
  segCont (FnLift.read state input valueArg index) args fun value ready => do
    let args ← alloc.vec.Vec.push args value
    let slot ← sizeSlot
    let sizeArg ← Slice.index_usize entries slot
    segCont (FnLift.read ready input sizeArg index) args fun size ready => do
      let args ← alloc.vec.Vec.push args size
      ok (.Ok desc, ready, args)

private def segReadKind (state : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg)
    (k : Usize) (kind : ssa.BsKind) (unit : U64) (flags : U32) (sizeSlot : Result Usize)
    (args : alloc.vec.Vec ssa.ValId) (index : Usize) :
    Result (core.result.Result ssa.BsSegment CompileError × FnLift × alloc.vec.Vec ssa.ValId) := do
  let desc : ssa.BsSegment := { kind, unit := UScalar.cast .U32 unit, flags, bytes := alloc.vec.Vec.new U8 }
  let isString ← BeamcCore.Lift.ssa.BsKind.Insts.CoreCmpPartialEqBsKind.eq kind .String
  if isString then segReadString state input entries k desc sizeSlot args index
  else segReadValues state input entries k desc sizeSlot args index

private def segDefault (kind : ssa.BsKind) : Result (Option Str) := do
  let binary ← BeamcCore.Lift.ssa.BsKind.Insts.CoreCmpPartialEqBsKind.eq kind .Binary
  if binary then ok (some (toStr "all")) else do
    let utf8 ← BeamcCore.Lift.ssa.BsKind.Insts.CoreCmpPartialEqBsKind.eq kind .Utf8
    if utf8 then ok (some (toStr "undefined")) else do
      let utf16 ← BeamcCore.Lift.ssa.BsKind.Insts.CoreCmpPartialEqBsKind.eq kind .Utf16
      if utf16 then ok (some (toStr "undefined")) else do
        let utf32 ← BeamcCore.Lift.ssa.BsKind.Insts.CoreCmpPartialEqBsKind.eq kind .Utf32
        if utf32 then ok (some (toStr "undefined")) else ok none

private def segRead (state : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg)
    (k : Usize) (kind : ssa.BsKind) (args : alloc.vec.Vec ssa.ValId) (index : Usize) :
    Result (core.result.Result ssa.BsSegment CompileError × FnLift × alloc.vec.Vec ssa.ValId) := do
  let unitArg ← segOffsetArg entries k 2#usize
  segCont (segChecked (FnLift.uarg state input unitArg index) state) args fun unit _ => do
    let flagArg ← segOffsetArg entries k 3#usize
    segCont (segChecked (FnLift.bs_flags state input flagArg index) state) args fun flags _ => do
      let notString ← core.cmp.PartialEq.ne.trait_default
        BeamcCore.Lift.ssa.BsKind.Insts.CoreCmpPartialEqBsKind kind .String
      if notString then do
        let notAppend ← core.cmp.PartialEq.ne.trait_default
          BeamcCore.Lift.ssa.BsKind.Insts.CoreCmpPartialEqBsKind kind .Append
        if notAppend then do
          let notPrivate ← core.cmp.PartialEq.ne.trait_default
            BeamcCore.Lift.ssa.BsKind.Insts.CoreCmpPartialEqBsKind kind .PrivateAppend
          if notPrivate then do
            let default ← segDefault kind
            let sizeSlot ← k + 5#usize
            let sizeArg ← Slice.index_usize entries sizeSlot
            segCont (segChecked (FnLift.bs_default_size_flag state input sizeArg default index) state)
              args fun sizeFlag _ =>
                segReadKind state input entries k kind unit (flags ||| sizeFlag) (ok sizeSlot) args index
          else segReadKind state input entries k kind unit flags (k + 5#usize) args index
        else segReadKind state input entries k kind unit flags (k + 5#usize) args index
      else segReadKind state input entries k kind unit flags (k + 5#usize) args index

private def segLift (state : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg)
    (k : Usize) (args : alloc.vec.Vec ssa.ValId) (index : Usize) :
    Result (core.result.Result ssa.BsSegment CompileError × FnLift × alloc.vec.Vec ssa.ValId) := do
  let tag ← Slice.index_usize entries k
  let tagName ← FnLift.atom_name state input tag
  let kind ← segKind tagName
  match kind with
  | some kind => segRead state input entries k kind args index
  | none =>
    let error ← FnLift.err state input (toStr "unknown bs_create_bin segment type") index
    ok (.Err error, state, args)

private theorem seg_bind_if {α β : Type} (c : Prop) [Decidable c] (t e : Result α) (f : α → Result β) :
    (if c then t else e) >>= f = if c then t >>= f else e >>= f := by
  split <;> rfl

private theorem seg_ite_congr {α : Type} {c : Prop} [Decidable c] {t1 t2 e1 e2 : α}
    (ht : c → t1 = t2) (he : ¬ c → e1 = e2) :
    (if c then t1 else e1) = (if c then t2 else e2) := by
  by_cases h : c <;> simp [h, ht, he]

set_option maxHeartbeats 900000 in
private theorem seg_lift_eq (state : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg)
    (k : Usize) (args : alloc.vec.Vec ssa.ValId) (index : Usize) :
    FnLift.lift_bs_segment state input entries k args index = segLift state input entries k args index := by
  simp only [FnLift.lift_bs_segment, segLift, segKind, segRead, segOffsetArg, segReadKind,
    segReadString, segReadValues, segBytes, segDefault, segCont, segChecked,
    Std.bind_assoc, seg_bind_if, lift, bind_ok, uncurry_apply_pair]
  repeat' first
    | rfl
    | (apply congrArg; funext _)
    | (apply seg_ite_congr <;> intro _)
    | (split)
    | (exact by_cases (p := _) (by simp) (by simp))
  all_goals first
    | rfl
    | (apply congrArg; funext _; rfl)
    | (simp only [core.result.Result.Insts.CoreOpsTry.branch,
        BeamcCore.Lift.ssa.BsKind.Insts.CoreCmpPartialEqBsKind.eq,
        core.cmp.PartialEq.ne.trait_default, bind_ok, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_true]
       repeat' first | rfl | (apply congrArg; funext _) | (apply seg_ite_congr <;> intro _) | split)

private theorem seg_cont_steps {avoid rows : Nat} {α : Type} {s : FnLift}
    {first : Result (core.result.Result α CompileError × FnLift)} {args : alloc.vec.Vec ssa.ValId}
    {next : α → FnLift → Result (core.result.Result ssa.BsSegment CompileError × FnLift × alloc.vec.Vec ssa.ValId)}
    (hfirst : Post first (fun out => Steps direct made avoid rows s out.2))
    (hnext : ∀ v st, Steps direct made avoid rows s st →
      Post (next v st) (fun out => Steps direct made avoid rows s out.2.1)) :
    Post (segCont first args next) (fun out => Steps direct made avoid rows s out.2.1) := by
  rintro out run
  unfold segCont at run
  obtain ⟨⟨r, st⟩, hst, run⟩ := (bind_eq_ok _ _ _).mp run
  have hst' := hfirst (r, st) hst
  cases r with
  | Ok v =>
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    exact hnext v st hst' out run
  | Err e =>
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run
    exact hst'

private theorem seg_checked_steps {avoid rows : Nat} {α : Type} {s st : FnLift}
    {status : Result (core.result.Result α CompileError)} (hst : Steps direct made avoid rows s st) :
    Post (segChecked status st) (fun out => Steps direct made avoid rows s out.2) := by
  rintro out run
  unfold segChecked at run
  obtain ⟨r, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective run
  exact hst

private theorem seg_bytes_steps {avoid rows : Nat} {s st : FnLift} {input : LiftInput}
    {desc : ssa.BsSegment} {off len : Usize} {args : alloc.vec.Vec ssa.ValId} {idx : Usize}
    (hst : Steps direct made avoid rows s st) :
    Post (segBytes st input desc off len args idx) (fun out => Steps direct made avoid rows s out.2.1) := by
  rintro out run
  unfold segBytes at run
  split at run
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run; exact hst
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run
    · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain rfl := Result.ok_injective run; exact hst
    · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain rfl := Result.ok_injective run; exact hst

private theorem seg_read_string_steps {avoid rows : Nat} {s st : FnLift} {input : LiftInput}
    {entries : Slice beam.BeamArg} {k : Usize} {desc : ssa.BsSegment} {sizeSlot : Result Usize}
    {args : alloc.vec.Vec ssa.ValId} {idx : Usize} (hst : Steps direct made avoid rows s st) :
    Post (segReadString st input entries k desc sizeSlot args idx)
      (fun out => Steps direct made avoid rows s out.2.1) := by
  rintro out run
  unfold segReadString at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  refine seg_cont_steps (seg_checked_steps hst) (fun _ _ _ out1 run1 => ?_) out run
  obtain ⟨_, _, run1⟩ := (bind_eq_ok _ _ _).mp run1
  obtain ⟨_, _, run1⟩ := (bind_eq_ok _ _ _).mp run1
  exact seg_cont_steps (seg_checked_steps hst) (fun _ _ _ => seg_bytes_steps hst) out1 run1

private theorem seg_read_values_steps {avoid rows : Nat} {s st : FnLift} {input : LiftInput}
    {entries : Slice beam.BeamArg} {k : Usize} {desc : ssa.BsSegment} {sizeSlot : Result Usize}
    {args : alloc.vec.Vec ssa.ValId} {idx : Usize} (hst : Steps direct made avoid rows s st) :
    Post (segReadValues st input entries k desc sizeSlot args idx)
      (fun out => Steps direct made avoid rows s out.2.1) := by
  rintro out run
  unfold segReadValues at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  refine seg_cont_steps (fun out hr => hst.trans (read_steps st input _ idx hst.1 out hr))
    (fun _ r1 h1 out1 run1 => ?_) out run
  obtain ⟨_, _, run1⟩ := (bind_eq_ok _ _ _).mp run1
  obtain ⟨_, _, run1⟩ := (bind_eq_ok _ _ _).mp run1
  obtain ⟨_, _, run1⟩ := (bind_eq_ok _ _ _).mp run1
  refine seg_cont_steps (fun out hr => h1.trans (read_steps r1 input _ idx h1.1 out hr))
    (fun _ r2 h2 out2 run2 => ?_) out1 run1
  obtain ⟨_, _, run2⟩ := (bind_eq_ok _ _ _).mp run2
  obtain rfl := Result.ok_injective run2
  exact h2

private theorem seg_read_kind_steps {avoid rows : Nat} {s st : FnLift} {input : LiftInput}
    {entries : Slice beam.BeamArg} {k : Usize} {kind : ssa.BsKind} {unit : U64} {flags : U32}
    {sizeSlot : Result Usize} {args : alloc.vec.Vec ssa.ValId} {idx : Usize}
    (hst : Steps direct made avoid rows s st) :
    Post (segReadKind st input entries k kind unit flags sizeSlot args idx)
      (fun out => Steps direct made avoid rows s out.2.1) := by
  rintro out run
  unfold segReadKind at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · exact seg_read_string_steps hst out run
  · exact seg_read_values_steps hst out run

private theorem seg_read_steps {avoid rows : Nat} {s st : FnLift} {input : LiftInput}
    {entries : Slice beam.BeamArg} {k : Usize} {kind : ssa.BsKind}
    {args : alloc.vec.Vec ssa.ValId} {idx : Usize} (hst : Steps direct made avoid rows s st) :
    Post (segRead st input entries k kind args idx)
      (fun out => Steps direct made avoid rows s out.2.1) := by
  rintro out run
  unfold segRead at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  refine seg_cont_steps (seg_checked_steps hst) (fun _ _ _ out1 run1 => ?_) out run
  obtain ⟨_, _, run1⟩ := (bind_eq_ok _ _ _).mp run1
  refine seg_cont_steps (seg_checked_steps hst) (fun _ _ _ out2 run2 => ?_) out1 run1
  obtain ⟨_, _, run2⟩ := (bind_eq_ok _ _ _).mp run2
  split at run2
  · obtain ⟨_, _, run2⟩ := (bind_eq_ok _ _ _).mp run2
    split at run2
    · obtain ⟨_, _, run2⟩ := (bind_eq_ok _ _ _).mp run2
      split at run2
      · obtain ⟨_, _, run2⟩ := (bind_eq_ok _ _ _).mp run2
        obtain ⟨_, _, run2⟩ := (bind_eq_ok _ _ _).mp run2
        obtain ⟨_, _, run2⟩ := (bind_eq_ok _ _ _).mp run2
        exact seg_cont_steps (seg_checked_steps hst) (fun _ _ _ => seg_read_kind_steps hst) out2 run2
      · exact seg_read_kind_steps hst out2 run2
    · exact seg_read_kind_steps hst out2 run2
  · exact seg_read_kind_steps hst out2 run2

theorem lift_bs_segment_steps {avoid rows : Nat} (s : FnLift) (input : LiftInput)
    (l : Slice beam.BeamArg) (k : Usize) (args : alloc.vec.Vec ssa.ValId) (idx : Usize)
    (good : Good direct made avoid rows s) :
    Post (FnLift.lift_bs_segment s input l k args idx)
      (fun out => Steps direct made avoid rows s out.2.1 ∧ out.2.1.hstack = s.hstack) := by
  have hsteps : Post (FnLift.lift_bs_segment s input l k args idx)
      (fun out => Steps direct made avoid rows s out.2.1) := by
    rw [seg_lift_eq]
    rintro out run
    unfold segLift at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨kind, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases kind with
    | some kind => exact seg_read_steps (Steps.refl good) out run
    | none =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain rfl := Result.ok_injective run
      exact Steps.refl good
  intro out run
  exact ⟨hsteps out run, LiftStackFields.Worker.lift_bs_segment s input l k args idx out run⟩

/-- Walking the segment list of `bs_create_bin` only appends reads and leaves the handler stack alone. -/
theorem lift_bs_segments_steps {avoid rows : Nat} (s : FnLift) (input : LiftInput)
    (entries : Slice beam.BeamArg) (idx : Usize) (good : Good direct made avoid rows s) :
    Post (FnLift.lift_bs_segments s input entries idx)
      (fun out => Steps direct made avoid rows s out.2 ∧ out.2.hstack = s.hstack) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_bs_segments FnLift.lift_bs_segments_loop at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun st : FnLift × alloc.vec.Vec ssa.BsSegment × alloc.vec.Vec ssa.ValId × Usize =>
      Steps direct made avoid rows s st.1 ∧ st.1.hstack = s.hstack)
    (fun out => Steps direct made avoid rows s out.2 ∧ out.2.hstack = s.hstack)
    ?_ ?_ _ _ ⟨Steps.refl good, rfl⟩ run
  · rintro ⟨cur, segs, args, k⟩ ⟨nCur, nSegs, nArgs, nK⟩ ⟨held, hs⟩ step
    simp only [FnLift.lift_bs_segments_loop.body] at step
    split at step
    · obtain ⟨⟨r, s1, args1⟩, segRun, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨stepS, stack1⟩ := lift_bs_segment_steps cur _ entries k args idx held.1 _ segRun
      have nextH : Steps direct made avoid rows s s1 ∧ s1.hstack = s.hstack :=
        ⟨held.trans stepS, stack1.trans hs⟩
      obtain ⟨cf, cfRun, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Ok val =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        reduce_at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
        exact nextH
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        reduce_at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · cases Result.ok_injective step
  · rintro ⟨cur, segs, args, k⟩ out ⟨held, hs⟩ step
    simp only [FnLift.lift_bs_segments_loop.body] at step
    split at step
    · obtain ⟨⟨r, s1, args1⟩, segRun, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨stepS, stack1⟩ := lift_bs_segment_steps cur _ entries k args idx held.1 _ segRun
      have nextH : Steps direct made avoid rows s s1 ∧ s1.hstack = s.hstack :=
        ⟨held.trans stepS, stack1.trans hs⟩
      obtain ⟨cf, cfRun, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Ok val =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        reduce_at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        reduce_at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
        exact nextH
    · obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
      exact ⟨held, hs⟩

/-- `bs_create_bin` (`fail = 0`): segments read, one fresh value, the row and the write. -/
theorem emit_bsCreateBin : EmitOk ⟨177, bsCreateBinShape⟩ := by
  emit_start
  obtain ⟨heap, live, unit, dst, l, args⟩ := shape
  have h : ins.opcode = 177#u16 := UScalar.eq_of_val_eq (by simpa using op)
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, bitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step : Steps direct made avoid rows s s1 := by
    unfold FnLift.lift_bitstring at bitRun
    reduce_at bitRun
    obtain ⟨⟨r0c, s1c⟩, createRun, bitRun⟩ := (bind_eq_ok _ _ _).mp bitRun
    have cr : Steps direct made avoid rows s s1c := by
      unfold FnLift.lift_bs_create at createRun
      obtain ⟨bi, hbi, createRun⟩ := (bind_eq_ok _ _ _).mp createRun
      have biEq : bi = ins := by
        obtain ⟨hi, hbi'⟩ := vidx_ok input.m.code idx bi hbi
        rw [hbi']
        simpa [List.getElem?_eq_getElem hi] using atIdx
      subst biEq
      obtain ⟨_, _, createRun⟩ := (bind_eq_ok _ _ _).mp createRun
      obtain ⟨_, _, createRun⟩ := (bind_eq_ok _ _ _).mp createRun
      obtain ⟨_, _, createRun⟩ := (bind_eq_ok _ _ _).mp createRun
      split at createRun
      · obtain ⟨_, _, createRun⟩ := (bind_eq_ok _ _ _).mp createRun
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective createRun)
        exact Steps.refl good
      · obtain ⟨⟨r0, s2⟩, segsRun, createRun⟩ := (bind_eq_ok _ _ _).mp createRun
        obtain ⟨first, stack2⟩ := lift_bs_segments_steps s input _ idx good _ segsRun
        obtain ⟨cf0, cf0Run, createRun⟩ := (bind_eq_ok _ _ _).mp createRun
        cases r0 with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf0Run
          obtain rfl := Result.ok_injective cf0Run
          reduce_at createRun
          obtain ⟨_, _, createRun⟩ := (bind_eq_ok _ _ _).mp createRun
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective createRun)
          exact first
        | Ok val0 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf0Run
          obtain rfl := Result.ok_injective cf0Run
          reduce_at createRun
          obtain ⟨segments, argsVec⟩ := val0
          obtain ⟨ba1, hba1, createRun⟩ := (bind_eq_ok _ _ _).mp createRun
          have ba1Eq : ba1 = .Label 0#u32 := by
            obtain ⟨hi0, hba1'⟩ := vidx_ok bi.args 0#usize ba1 hba1
            have := congrArg (fun xs => xs[0]?) args.1
            rw [List.getElem?_eq_getElem (by simpa using hi0)] at this
            simpa [hba1'] using this
          subst ba1Eq
          obtain ⟨⟨r1, s3⟩, failRun, createRun⟩ := (bind_eq_ok _ _ _).mp createRun
          have noFail : FnLift.fail_edge s2 input (.Label 0#u32) idx = ok (.Ok none, s2) := by
            unfold FnLift.fail_edge
            simp only [↓reduceIte]
            exact exc_edge_empty s2 input idx (by rw [stack2]; exact noHandler)
          rw [noFail] at failRun
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective failRun)
          obtain ⟨cf1, cf1Run, createRun⟩ := (bind_eq_ok _ _ _).mp createRun
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
          obtain rfl := Result.ok_injective cf1Run
          reduce_at createRun
          obtain ⟨_, _, createRun⟩ := (bind_eq_ok _ _ _).mp createRun
          obtain ⟨r2, _, createRun⟩ := (bind_eq_ok _ _ _).mp createRun
          obtain ⟨cf2, cf2Run, createRun⟩ := (bind_eq_ok _ _ _).mp createRun
          cases r2 with
          | Err e =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf2Run
            obtain rfl := Result.ok_injective cf2Run
            reduce_at createRun
            obtain ⟨_, _, createRun⟩ := (bind_eq_ok _ _ _).mp createRun
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective createRun)
            exact first
          | Ok uval =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf2Run
            obtain rfl := Result.ok_injective cf2Run
            reduce_at createRun
            obtain ⟨⟨d, s4⟩, newRun, createRun⟩ := (bind_eq_ok _ _ _).mp createRun
            have second := first.trans (new_val_steps s2 _ first.1 _ newRun)
            obtain ⟨si, siRun, createRun⟩ := (bind_eq_ok _ _ _).mp createRun
            obtain ⟨s5, emitRun, createRun⟩ := (bind_eq_ok _ _ _).mp createRun
            have third := second.trans (emit_f0 s4 _ (bitstring_create_instr_f0 siRun) second.1 s5 emitRun)
            obtain ⟨_, _, createRun⟩ := (bind_eq_ok _ _ _).mp createRun
            exact third.trans (write_steps s5 input _ d idx third.1 _ createRun)
    obtain ⟨cf, cfRun, bitRun⟩ := (bind_eq_ok _ _ _).mp bitRun
    cases r0c <;> simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun <;>
      obtain rfl := Result.ok_injective cfRun <;> reduce_at bitRun
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective bitRun)
      exact cr
    · obtain ⟨_, _, bitRun⟩ := (bind_eq_ok _ _ _).mp bitRun
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective bitRun)
      exact cr
  forward_state <;> exact step.lifted

end BeamcProofs.Sim.BeamToSsa.LiftF0Rows
