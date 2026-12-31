import BeamcProofs.Sim.BeamToSsa.LiftExcRowsData
import BeamcProofs.Sim.BeamToSsa.LiftCloseFields

/-! A dispatch of any opcode but `try_case` keeps the list of `GetException` instructions. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftExcRows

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

theorem lift_instr (self : FnLift) (input : LiftInput) (idx : Usize) (b : Usize)
    (other : ∀ ins, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamInstr) input.m.code idx =
      ok ins → excOpcode ins.opcode = false) :
    Preserves (FnLift.lift_instr self input idx b) (fun out => effectTable out.2) (effectTable self) := by
  delta FnLift.lift_instr
  emission_effects

end Worker

/-- **A dispatch of any opcode but `try_case` emits no `GetException`.** -/
theorem lift_instr_rows {input : LiftInput} {before after : FnLift} {index block : Usize}
    {out : core.result.Result Usize CompileError}
    (other : ∀ ins, input.m.code.val[index.val]? = some ins → ins.opcode.val ≠ 106)
    (run : FnLift.lift_instr before input index block = ok (out, after)) :
    effectTable after = effectTable before := by
  refine Worker.lift_instr before input index block (fun ins read => ?_) (out, after) run
  obtain ⟨inside, found⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ read
  have notTry := other ins (by rw [List.getElem?_eq_getElem inside, found])
  unfold excOpcode
  rw [decide_eq_false_iff_not]
  intro same
  apply notTry
  show ins.opcode.bv.toNat = 106
  rw [same]
  rfl

/-- The end of a block that did not fail adds no instruction and closes the block. -/
theorem block_finish_rows {input : LiftInput} {block index : Usize} {before after : FnLift}
    (run : FnLift.lift_block_loop2.body input.atoms input.extra input.m input.mc input.lits
      block before index = ok (.done (.Ok (), after))) :
    effectTable after = effectTable before ∧ after.cur = none := by
  unfold FnLift.lift_block_loop2.body at run
  obtain ⟨stop, _, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · cases current : before.cur with
    | none =>
      simp [current, core.option.Option.is_some] at run
      subst run
      exact ⟨rfl, current⟩
    | some c =>
      simp only [current, core.option.Option.is_some] at run
      obtain ⟨⟨outcome, updated⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases outcome with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok skip =>
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue skip)) _ = _ at run
        rw [bind_ok] at run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        cases Result.ok_injective run
  · cases current : before.cur with
    | none =>
      simp [current, core.option.Option.is_some] at run
      subst run
      exact ⟨rfl, current⟩
    | some c =>
      simp only [current, core.option.Option.is_some] at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      split at run
      · simp [bind_eq_ok] at run
      · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        split at run
        · simp [bind_eq_ok] at run
        · obtain ⟨resolution, _, run⟩ := (bind_eq_ok _ _ _).mp run
          cases resolution with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
          | Ok args =>
            change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue args)) _ = _ at run
            rw [bind_ok] at run
            obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨closed, terminated, run⟩ := (bind_eq_ok _ _ _).mp run
            have same := ControlFlow.done.inj (Result.ok_injective run)
            obtain ⟨_, rfl⟩ := Prod.mk.inj same
            exact ⟨Worker.terminate before _ _ terminated, LiftCloseFields.terminate_cur terminated⟩

end BeamcProofs.Sim.BeamToSsa.LiftExcRows
