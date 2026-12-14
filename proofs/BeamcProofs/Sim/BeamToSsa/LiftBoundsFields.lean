import BeamcProofs.Sim.BeamToSsa.LiftBoundsFieldsData

/-! Neither emission nor the analysis passes after `split_blocks` write the block bounds, the label
table or the literal base. The automation is `LiftEmissionEffects`', with these fields as the table. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftBoundsFields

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


theorem propagate (self : FnLift) (input : LiftInput) (work : alloc.vec.Vec U32) (b : Usize)
    (st : alloc.vec.Vec (U32 × U32 × Bool)) (at' : Usize) :
    Preserves (FnLift.propagate self input work b st at') (fun out => effectTable out.2.1) (effectTable self) := by
  unfold FnLift.propagate
  emission_effects

theorem propagate_edges_loop.body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule)
    (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (edges : Slice U32) (st : alloc.vec.Vec (U32 × U32 × Bool))
    (at' : Usize) (self : FnLift) (work : alloc.vec.Vec U32) (k : Usize) :
    Preserves (FnLift.propagate_edges_loop.body s a bm mc s1 edges st at' self work k)
      (flowTable (fun cursor => effectTable cursor.1) (fun out => effectTable out.2.1)) (effectTable self) := by
  unfold FnLift.propagate_edges_loop.body
  emission_effects

theorem propagate_edges_loop (self : FnLift) (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule)
    (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (work : alloc.vec.Vec U32) (edges : Slice U32)
    (st : alloc.vec.Vec (U32 × U32 × Bool)) (at' : Usize) (k : Usize) :
    Preserves (FnLift.propagate_edges_loop self s a bm mc s1 work edges st at' k)
      (fun out => effectTable out.2.1) (effectTable self) := by
  unfold FnLift.propagate_edges_loop
  apply preserves_loop (cursor := fun (cursor : FnLift × alloc.vec.Vec U32 × Usize) => effectTable cursor.1)
  rintro ⟨x0, x1, x2⟩
  apply propagate_edges_loop.body

theorem propagate_edges (self : FnLift) (input : LiftInput) (work : alloc.vec.Vec U32) (edges : Slice U32)
    (st : alloc.vec.Vec (U32 × U32 × Bool)) (at' : Usize) :
    Preserves (FnLift.propagate_edges self input work edges st at') (fun out => effectTable out.2.1)
      (effectTable self) := by
  unfold FnLift.propagate_edges
  emission_effects

theorem handler_instruction (self : FnLift) (input : LiftInput) (work : alloc.vec.Vec U32)
    (st : alloc.vec.Vec (U32 × U32 × Bool)) (i : Usize) :
    Preserves (FnLift.handler_instruction self input work st i) (fun out => effectTable out.2.1)
      (effectTable self) := by
  unfold FnLift.handler_instruction
  emission_effects

theorem handler_reaches_block_end_loop.body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule)
    (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (end' : Usize) (self : FnLift) (work : alloc.vec.Vec U32)
    (st : alloc.vec.Vec (U32 × U32 × Bool)) (i : Usize) :
    Preserves (FnLift.handler_reaches_block_end_loop.body s a bm mc s1 end' self work st i)
      (flowTable (fun cursor => effectTable cursor.1) (fun out => effectTable out.2.1)) (effectTable self) := by
  unfold FnLift.handler_reaches_block_end_loop.body
  emission_effects

theorem handler_reaches_block_end_loop (self : FnLift) (s : Slice String) (a : Array U32 7#usize)
    (bm : beam.BeamModule) (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (work : alloc.vec.Vec U32)
    (st : alloc.vec.Vec (U32 × U32 × Bool)) (i : Usize) (end' : Usize) :
    Preserves (FnLift.handler_reaches_block_end_loop self s a bm mc s1 work st i end')
      (fun out => effectTable out.2.1) (effectTable self) := by
  unfold FnLift.handler_reaches_block_end_loop
  apply preserves_loop (cursor := fun (cursor : FnLift × alloc.vec.Vec U32 × alloc.vec.Vec (U32 × U32 × Bool) ×
    Usize) => effectTable cursor.1)
  rintro ⟨x0, x1, x2, x3⟩
  apply handler_reaches_block_end_loop.body

theorem handler_reaches_block_end (self : FnLift) (input : LiftInput) (work : alloc.vec.Vec U32)
    (st : alloc.vec.Vec (U32 × U32 × Bool)) (i : Usize) (end' : Usize) :
    Preserves (FnLift.handler_reaches_block_end self input work st i end') (fun out => effectTable out.2.1)
      (effectTable self) := by
  unfold FnLift.handler_reaches_block_end
  emission_effects

theorem handler_block (self : FnLift) (input : LiftInput) (work : alloc.vec.Vec U32) (b : Usize) :
    Preserves (FnLift.handler_block self input work b) (fun out => effectTable out.2.1) (effectTable self) := by
  unfold FnLift.handler_block
  emission_effects

theorem handler_analysis_loop.body (s : Slice String) (a : Array U32 7#usize) (s1 : String)
    (v : alloc.vec.Vec String) (v1 : alloc.vec.Vec beam.ExportEntry) (v2 : alloc.vec.Vec beam.ImportEntry)
    (v3 : alloc.vec.Vec beam.FunEntry) (v4 : alloc.vec.Vec (alloc.vec.Vec U8))
    (v5 : alloc.vec.Vec beam.NativeRecordDef) (v6 : alloc.vec.Vec beam.LineEntry) (v7 : alloc.vec.Vec U8)
    (v8 : alloc.vec.Vec beam.BeamInstr) (i : U32) (i1 : U32) (i2 : U32) (v9 : alloc.vec.Vec beam.ExportEntry)
    (v10 : alloc.vec.Vec U8) (v11 : alloc.vec.Vec String) (v12 : alloc.vec.Vec U8) (v13 : alloc.vec.Vec U8)
    (v14 : alloc.vec.Vec U8) (o : Option (U32 × U32)) (v15 : alloc.vec.Vec (U32 × U32)) (i3 : U32)
    (mc : ssa.program.ModCtx) (s2 : Slice ssa.LitNode) (self : FnLift) (work : alloc.vec.Vec U32) (wi : Usize) :
    Preserves (FnLift.handler_analysis_loop.body s a s1 v v1 v2 v3 v4 v5 v6 v7 v8 i i1 i2 v9 v10 v11 v12 v13
      v14 o v15 i3 mc s2 self work wi)
      (flowTable (fun cursor => effectTable cursor.1) (fun out => effectTable out.2)) (effectTable self) := by
  unfold FnLift.handler_analysis_loop.body
  emission_effects

theorem handler_analysis_loop (self : FnLift) (s : Slice String) (a : Array U32 7#usize) (s1 : String)
    (v : alloc.vec.Vec String) (v1 : alloc.vec.Vec beam.ExportEntry) (v2 : alloc.vec.Vec beam.ImportEntry)
    (v3 : alloc.vec.Vec beam.FunEntry) (v4 : alloc.vec.Vec (alloc.vec.Vec U8))
    (v5 : alloc.vec.Vec beam.NativeRecordDef) (v6 : alloc.vec.Vec beam.LineEntry) (v7 : alloc.vec.Vec U8)
    (v8 : alloc.vec.Vec beam.BeamInstr) (i : U32) (i1 : U32) (i2 : U32) (v9 : alloc.vec.Vec beam.ExportEntry)
    (v10 : alloc.vec.Vec U8) (v11 : alloc.vec.Vec String) (v12 : alloc.vec.Vec U8) (v13 : alloc.vec.Vec U8)
    (v14 : alloc.vec.Vec U8) (o : Option (U32 × U32)) (v15 : alloc.vec.Vec (U32 × U32)) (i3 : U32)
    (mc : ssa.program.ModCtx) (s2 : Slice ssa.LitNode) (work : alloc.vec.Vec U32) (wi : Usize) :
    Preserves (FnLift.handler_analysis_loop self s a s1 v v1 v2 v3 v4 v5 v6 v7 v8 i i1 i2 v9 v10 v11 v12 v13
      v14 o v15 i3 mc s2 work wi) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.handler_analysis_loop
  apply preserves_loop (cursor := fun (cursor : FnLift × alloc.vec.Vec U32 × Usize) => effectTable cursor.1)
  rintro ⟨x0, x1, x2⟩
  apply handler_analysis_loop.body

theorem handler_analysis (self : FnLift) (input : LiftInput) :
    Preserves (FnLift.handler_analysis self input) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.handler_analysis
  emission_effects

theorem propagate_instruction_types (self : FnLift) (input : LiftInput) (i : Std.Usize) (unknown : Slice Std.U16) (types : Slice Std.U16) (entries : Slice (Option (alloc.vec.Vec Std.U16))) (work : alloc.vec.Vec Std.Usize) :
    Preserves (FnLift.propagate_instruction_types self input i unknown types entries work) (fun out => effectTable out.2.1) (effectTable self) := by
  unfold FnLift.propagate_instruction_types
  emission_effects

theorem propagate_types_loop.body (s : Slice String) (a : Array Std.U32 7#usize) (bm : beam.BeamModule) (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (b : Std.Usize) (unknown : Slice Std.U16) (self : FnLift) (entries : Slice (Option (alloc.vec.Vec Std.U16))) (work : alloc.vec.Vec Std.Usize) (types : alloc.vec.Vec Std.U16) (i : Std.Usize) (fallthrough : Bool) :
    Preserves (FnLift.propagate_types_loop.body s a bm mc s1 b unknown self entries work types i fallthrough) (flowTable (fun (cursor : FnLift × (Slice (Option (alloc.vec.Vec U16))) × (alloc.vec.Vec Usize) × (alloc.vec.Vec U16) × Usize × Bool) => effectTable cursor.1) (fun out => effectTable out.2.1)) (effectTable self) := by
  unfold FnLift.propagate_types_loop.body
  emission_effects

theorem propagate_types_loop (self : FnLift) (s : Slice String) (a : Array Std.U32 7#usize) (bm : beam.BeamModule) (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (b : Std.Usize) (unknown : Slice Std.U16) (entries : Slice (Option (alloc.vec.Vec Std.U16))) (work : alloc.vec.Vec Std.Usize) (types : alloc.vec.Vec Std.U16) (i : Std.Usize) (fallthrough : Bool) :
    Preserves (FnLift.propagate_types_loop self s a bm mc s1 b unknown entries work types i fallthrough) (fun out => effectTable out.2.1) (effectTable self) := by
  unfold FnLift.propagate_types_loop
  apply preserves_loop (cursor := fun (cursor : FnLift × (Slice (Option (alloc.vec.Vec U16))) × (alloc.vec.Vec Usize) × (alloc.vec.Vec U16) × Usize × Bool) => effectTable cursor.1)
  rintro ⟨x0, x1, x2, x3, x4, x5⟩
  apply propagate_types_loop.body

theorem propagate_types (self : FnLift) (input : LiftInput) (b : Std.Usize) (unknown : Slice Std.U16) (entries : Slice (Option (alloc.vec.Vec Std.U16))) (work : alloc.vec.Vec Std.Usize) :
    Preserves (FnLift.propagate_types self input b unknown entries work) (fun out => effectTable out.2.1) (effectTable self) := by
  unfold FnLift.propagate_types
  emission_effects

theorem lift_block_loop0.body (self : FnLift) (r : Std.Usize) :
    Preserves (FnLift.lift_block_loop0.body self r) (flowTable (fun (cursor : FnLift × Usize) => effectTable cursor.1) (fun out => (out.2.2.2.2.1, out.2.2.2.2.2.1, out.2.2.2.2.2.2.1, out.2.1))) (effectTable self) := by
  unfold FnLift.lift_block_loop0.body
  emission_effects

theorem lift_block_loop0 (self : FnLift) (r : Std.Usize) :
    Preserves (FnLift.lift_block_loop0 self r) (fun out => (out.2.2.2.2.1, out.2.2.2.2.2.1, out.2.2.2.2.2.2.1, out.2.1)) (effectTable self) := by
  unfold FnLift.lift_block_loop0
  apply preserves_loop (cursor := fun (cursor : FnLift × Usize) => effectTable cursor.1)
  rintro ⟨x0, x1⟩
  apply lift_block_loop0.body

theorem lift_block_loop2 (self : FnLift) (s : Slice String) (a : Array Std.U32 7#usize) (bm : beam.BeamModule) (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (b : Std.Usize) (i : Std.Usize) :
    Preserves (FnLift.lift_block_loop2 self s a bm mc s1 b i) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.lift_block_loop2
  apply preserves_loop (cursor := fun (cursor : FnLift × Usize) => effectTable cursor.1)
  rintro ⟨x0, x1⟩
  apply lift_block_loop2.body

theorem lift_block (self : FnLift) (input : LiftInput) (b : Std.Usize) :
    Preserves (FnLift.lift_block self input b) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.lift_block
  emission_effects

theorem lift_all_loop0.body (self : FnLift) (params : alloc.vec.Vec ssa.ValId) (i : Std.U32) :
    Preserves (FnLift.lift_all_loop0.body self params i) (flowTable (fun (cursor : FnLift × (alloc.vec.Vec ssa.ValId) × U32) => effectTable cursor.1) (fun out => (out.2.2.2.2.2.2.2.2.2.1, out.2.2.2.2.2.2.2.2.2.2.1, out.2.2.2.2.2.2.2.2.2.2.2.1, out.2.1))) (effectTable self) := by
  unfold FnLift.lift_all_loop0.body
  emission_effects

theorem lift_all_loop0 (self : FnLift) (params : alloc.vec.Vec ssa.ValId) (i : Std.U32) :
    Preserves (FnLift.lift_all_loop0 self params i) (fun out => (out.2.2.2.2.2.2.2.2.2.1, out.2.2.2.2.2.2.2.2.2.2.1, out.2.2.2.2.2.2.2.2.2.2.2.1, out.2.1)) (effectTable self) := by
  unfold FnLift.lift_all_loop0
  apply preserves_loop (cursor := fun (cursor : FnLift × (alloc.vec.Vec ssa.ValId) × U32) => effectTable cursor.1)
  rintro ⟨x0, x1, x2⟩
  apply lift_all_loop0.body

theorem lift_all_loop1_loop0.body (total : Std.U32) (b : Std.Usize) (self : FnLift) (pr : alloc.vec.Vec Std.U32) (ps : alloc.vec.Vec ssa.ValId) (r : Std.U32) :
    Preserves (FnLift.lift_all_loop1_loop0.body total b self pr ps r) (flowTable (fun (cursor : FnLift × (alloc.vec.Vec U32) × (alloc.vec.Vec ssa.ValId) × U32) => effectTable cursor.1) (fun out => effectTable out.1)) (effectTable self) := by
  unfold FnLift.lift_all_loop1_loop0.body
  emission_effects

theorem lift_all_loop1_loop0 (self : FnLift) (total : Std.U32) (b : Std.Usize) (pr : alloc.vec.Vec Std.U32) (ps : alloc.vec.Vec ssa.ValId) (r : Std.U32) :
    Preserves (FnLift.lift_all_loop1_loop0 self total b pr ps r) (fun out => effectTable out.1) (effectTable self) := by
  unfold FnLift.lift_all_loop1_loop0
  apply preserves_loop (cursor := fun (cursor : FnLift × (alloc.vec.Vec U32) × (alloc.vec.Vec ssa.ValId) × U32) => effectTable cursor.1)
  rintro ⟨x0, x1, x2, x3⟩
  apply lift_all_loop1_loop0.body

theorem lift_all_loop1.body (nb : Std.Usize) (total : Std.U32) (v : alloc.vec.Vec ssa.LitNode) (i : Std.U32) (fi : ssa.program.FuncInfo) (l : ssa.lift.Layout) (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec Std.Usize) (v3 : alloc.vec.Vec Std.U32) (v4 : alloc.vec.Vec ssa.lift.Eff) (v5 : alloc.vec.Vec (Option (alloc.vec.Vec (Std.U32 × Std.U32 × Bool)))) (v6 : alloc.vec.Vec Std.U64) (v7 : alloc.vec.Vec ssa.SsaBlock) (v8 : alloc.vec.Vec ssa.ValType) (v9 : alloc.vec.Vec Std.U32) (v10 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (v11 : alloc.vec.Vec (Option ssa.ValId)) (o : Option Std.U32) (v12 : alloc.vec.Vec (Std.U32 × Std.U32 × Bool)) (b : Std.Usize) :
    Preserves (FnLift.lift_all_loop1.body nb total v i fi l v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 o v12 b) (flowTable (fun (cursor : (alloc.vec.Vec ssa.LitNode) × U32 × ssa.program.FuncInfo × ssa.lift.Layout × (alloc.vec.Vec Usize) × (alloc.vec.Vec Usize) × (alloc.vec.Vec U32) × (alloc.vec.Vec ssa.lift.Eff) × (alloc.vec.Vec (Option (alloc.vec.Vec (U32 × U32 × Bool)))) × (alloc.vec.Vec U64) × (alloc.vec.Vec ssa.SsaBlock) × (alloc.vec.Vec ssa.ValType) × (alloc.vec.Vec U32) × (alloc.vec.Vec (alloc.vec.Vec U32)) × (alloc.vec.Vec (Option ssa.ValId)) × (Option U32) × (alloc.vec.Vec (U32 × U32 × Bool)) × Usize) => (cursor.2.2.2.2.1, cursor.2.2.2.2.2.1, cursor.2.2.2.2.2.2.1, cursor.2.1)) (fun out => (out.2.2.2.2.1, out.2.2.2.2.2.1, out.2.2.2.2.2.2.1, out.2.1))) ((v1, v2, v3, i)) := by
  unfold FnLift.lift_all_loop1.body
  emission_effects

theorem lift_all_loop1 (v : alloc.vec.Vec ssa.LitNode) (i : Std.U32) (fi : ssa.program.FuncInfo) (l : ssa.lift.Layout) (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec Std.Usize) (v3 : alloc.vec.Vec Std.U32) (v4 : alloc.vec.Vec ssa.lift.Eff) (v5 : alloc.vec.Vec (Option (alloc.vec.Vec (Std.U32 × Std.U32 × Bool)))) (v6 : alloc.vec.Vec Std.U64) (v7 : alloc.vec.Vec ssa.SsaBlock) (v8 : alloc.vec.Vec ssa.ValType) (v9 : alloc.vec.Vec Std.U32) (v10 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (v11 : alloc.vec.Vec (Option ssa.ValId)) (o : Option Std.U32) (v12 : alloc.vec.Vec (Std.U32 × Std.U32 × Bool)) (nb : Std.Usize) (total : Std.U32) (b : Std.Usize) :
    Preserves (FnLift.lift_all_loop1 v i fi l v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 o v12 nb total b) (fun out => (out.2.2.2.2.1, out.2.2.2.2.2.1, out.2.2.2.2.2.2.1, out.2.1)) ((v1, v2, v3, i)) := by
  unfold FnLift.lift_all_loop1
  apply preserves_loop (cursor := fun (cursor : (alloc.vec.Vec ssa.LitNode) × U32 × ssa.program.FuncInfo × ssa.lift.Layout × (alloc.vec.Vec Usize) × (alloc.vec.Vec Usize) × (alloc.vec.Vec U32) × (alloc.vec.Vec ssa.lift.Eff) × (alloc.vec.Vec (Option (alloc.vec.Vec (U32 × U32 × Bool)))) × (alloc.vec.Vec U64) × (alloc.vec.Vec ssa.SsaBlock) × (alloc.vec.Vec ssa.ValType) × (alloc.vec.Vec U32) × (alloc.vec.Vec (alloc.vec.Vec U32)) × (alloc.vec.Vec (Option ssa.ValId)) × (Option U32) × (alloc.vec.Vec (U32 × U32 × Bool)) × Usize) => (cursor.2.2.2.2.1, cursor.2.2.2.2.2.1, cursor.2.2.2.2.2.2.1, cursor.2.1))
  rintro ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17⟩
  apply lift_all_loop1.body

theorem lift_all_loop2.body (s : Slice String) (a : Array Std.U32 7#usize) (s1 : String) (v : alloc.vec.Vec String) (v1 : alloc.vec.Vec beam.ExportEntry) (v2 : alloc.vec.Vec beam.ImportEntry) (v3 : alloc.vec.Vec beam.FunEntry) (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v5 : alloc.vec.Vec beam.NativeRecordDef) (v6 : alloc.vec.Vec beam.LineEntry) (v7 : alloc.vec.Vec Std.U8) (v8 : alloc.vec.Vec beam.BeamInstr) (i : Std.U32) (i1 : Std.U32) (i2 : Std.U32) (v9 : alloc.vec.Vec beam.ExportEntry) (v10 : alloc.vec.Vec Std.U8) (v11 : alloc.vec.Vec String) (v12 : alloc.vec.Vec Std.U8) (v13 : alloc.vec.Vec Std.U8) (v14 : alloc.vec.Vec Std.U8) (o : Option (Std.U32 × Std.U32)) (v15 : alloc.vec.Vec (Std.U32 × Std.U32)) (i3 : Std.U32) (mc : ssa.program.ModCtx) (s2 : Slice ssa.LitNode) (nb : Std.Usize) (self : FnLift) (b : Std.Usize) :
    Preserves (FnLift.lift_all_loop2.body s a s1 v v1 v2 v3 v4 v5 v6 v7 v8 i i1 i2 v9 v10 v11 v12 v13 v14 o v15 i3 mc s2 nb self b) (flowTable (fun (cursor : FnLift × Usize) => effectTable cursor.1) (fun out => effectTable out.2)) (effectTable self) := by
  unfold FnLift.lift_all_loop2.body
  emission_effects

theorem lift_all_loop2 (self : FnLift) (s : Slice String) (a : Array Std.U32 7#usize) (s1 : String) (v : alloc.vec.Vec String) (v1 : alloc.vec.Vec beam.ExportEntry) (v2 : alloc.vec.Vec beam.ImportEntry) (v3 : alloc.vec.Vec beam.FunEntry) (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v5 : alloc.vec.Vec beam.NativeRecordDef) (v6 : alloc.vec.Vec beam.LineEntry) (v7 : alloc.vec.Vec Std.U8) (v8 : alloc.vec.Vec beam.BeamInstr) (i : Std.U32) (i1 : Std.U32) (i2 : Std.U32) (v9 : alloc.vec.Vec beam.ExportEntry) (v10 : alloc.vec.Vec Std.U8) (v11 : alloc.vec.Vec String) (v12 : alloc.vec.Vec Std.U8) (v13 : alloc.vec.Vec Std.U8) (v14 : alloc.vec.Vec Std.U8) (o : Option (Std.U32 × Std.U32)) (v15 : alloc.vec.Vec (Std.U32 × Std.U32)) (i3 : Std.U32) (mc : ssa.program.ModCtx) (s2 : Slice ssa.LitNode) (nb : Std.Usize) (b : Std.Usize) :
    Preserves (FnLift.lift_all_loop2 self s a s1 v v1 v2 v3 v4 v5 v6 v7 v8 i i1 i2 v9 v10 v11 v12 v13 v14 o v15 i3 mc s2 nb b) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.lift_all_loop2
  apply preserves_loop (cursor := fun (cursor : FnLift × Usize) => effectTable cursor.1)
  rintro ⟨x0, x1⟩
  apply lift_all_loop2.body

theorem prune_guard_failures_loop0.body (self : FnLift) (g : Std.Usize) :
    Preserves (FnLift.prune_guard_failures_loop0.body self g) (flowTable (fun (_ : Usize) => effectTable self) (fun out => (out.2.2.2.2.1, out.2.2.2.2.2.1, out.2.2.2.2.2.2.1, out.2.1))) (effectTable self) := by
  unfold FnLift.prune_guard_failures_loop0.body
  emission_effects

theorem prune_guard_failures_loop0 (self : FnLift) (g : Std.Usize) :
    Preserves (FnLift.prune_guard_failures_loop0 self g) (fun out => (out.2.2.2.2.1, out.2.2.2.2.2.1, out.2.2.2.2.2.2.1, out.2.1)) (effectTable self) := by
  unfold FnLift.prune_guard_failures_loop0
  apply preserves_loop (cursor := fun (_ : Usize) => effectTable self)
  intro x0
  apply prune_guard_failures_loop0.body

theorem prune_guard_failures_loop1_loop0.body (self : FnLift) (i : Std.Usize) :
    Preserves (FnLift.prune_guard_failures_loop1_loop0.body self i) (flowTable (fun (cursor : FnLift × Usize) => effectTable cursor.1) (fun out => (out.2.2.2.2.1, out.2.2.2.2.2.1, out.2.2.2.2.2.2.1, out.2.1))) (effectTable self) := by
  unfold FnLift.prune_guard_failures_loop1_loop0.body
  emission_effects

theorem prune_guard_failures_loop1_loop0 (self : FnLift) (i : Std.Usize) :
    Preserves (FnLift.prune_guard_failures_loop1_loop0 self i) (fun out => (out.2.2.2.2.1, out.2.2.2.2.2.1, out.2.2.2.2.2.2.1, out.2.1)) (effectTable self) := by
  unfold FnLift.prune_guard_failures_loop1_loop0
  apply preserves_loop (cursor := fun (cursor : FnLift × Usize) => effectTable cursor.1)
  rintro ⟨x0, x1⟩
  apply prune_guard_failures_loop1_loop0.body

theorem prune_guard_failures_loop1.body (s : Slice String) (a : Array Std.U32 7#usize) (s1 : String) (v : alloc.vec.Vec String) (v1 : alloc.vec.Vec beam.ExportEntry) (v2 : alloc.vec.Vec beam.ImportEntry) (v3 : alloc.vec.Vec beam.FunEntry) (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v5 : alloc.vec.Vec beam.NativeRecordDef) (v6 : alloc.vec.Vec beam.LineEntry) (v7 : alloc.vec.Vec Std.U8) (v8 : alloc.vec.Vec beam.BeamInstr) (i : Std.U32) (i1 : Std.U32) (i2 : Std.U32) (v9 : alloc.vec.Vec beam.ExportEntry) (v10 : alloc.vec.Vec Std.U8) (v11 : alloc.vec.Vec String) (v12 : alloc.vec.Vec Std.U8) (v13 : alloc.vec.Vec Std.U8) (v14 : alloc.vec.Vec Std.U8) (o : Option (Std.U32 × Std.U32)) (v15 : alloc.vec.Vec (Std.U32 × Std.U32)) (i3 : Std.U32) (mc : ssa.program.ModCtx) (s2 : Slice ssa.LitNode) (unknown : alloc.vec.Vec Std.U16) (self : FnLift) (entries : alloc.vec.Vec (Option (alloc.vec.Vec Std.U16))) (work : alloc.vec.Vec Std.Usize) (wi : Std.Usize) :
    Preserves (FnLift.prune_guard_failures_loop1.body s a s1 v v1 v2 v3 v4 v5 v6 v7 v8 i i1 i2 v9 v10 v11 v12 v13 v14 o v15 i3 mc s2 unknown self entries work wi) (flowTable (fun (cursor : FnLift × (alloc.vec.Vec (Option (alloc.vec.Vec U16))) × (alloc.vec.Vec Usize) × Usize) => effectTable cursor.1) (fun out => effectTable out.2)) (effectTable self) := by
  unfold FnLift.prune_guard_failures_loop1.body
  emission_effects

theorem prune_guard_failures_loop1 (self : FnLift) (s : Slice String) (a : Array Std.U32 7#usize) (s1 : String) (v : alloc.vec.Vec String) (v1 : alloc.vec.Vec beam.ExportEntry) (v2 : alloc.vec.Vec beam.ImportEntry) (v3 : alloc.vec.Vec beam.FunEntry) (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v5 : alloc.vec.Vec beam.NativeRecordDef) (v6 : alloc.vec.Vec beam.LineEntry) (v7 : alloc.vec.Vec Std.U8) (v8 : alloc.vec.Vec beam.BeamInstr) (i : Std.U32) (i1 : Std.U32) (i2 : Std.U32) (v9 : alloc.vec.Vec beam.ExportEntry) (v10 : alloc.vec.Vec Std.U8) (v11 : alloc.vec.Vec String) (v12 : alloc.vec.Vec Std.U8) (v13 : alloc.vec.Vec Std.U8) (v14 : alloc.vec.Vec Std.U8) (o : Option (Std.U32 × Std.U32)) (v15 : alloc.vec.Vec (Std.U32 × Std.U32)) (i3 : Std.U32) (mc : ssa.program.ModCtx) (s2 : Slice ssa.LitNode) (unknown : alloc.vec.Vec Std.U16) (entries : alloc.vec.Vec (Option (alloc.vec.Vec Std.U16))) (work : alloc.vec.Vec Std.Usize) (wi : Std.Usize) :
    Preserves (FnLift.prune_guard_failures_loop1 self s a s1 v v1 v2 v3 v4 v5 v6 v7 v8 i i1 i2 v9 v10 v11 v12 v13 v14 o v15 i3 mc s2 unknown entries work wi) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.prune_guard_failures_loop1
  apply preserves_loop (cursor := fun (cursor : FnLift × (alloc.vec.Vec (Option (alloc.vec.Vec U16))) × (alloc.vec.Vec Usize) × Usize) => effectTable cursor.1)
  rintro ⟨x0, x1, x2, x3⟩
  apply prune_guard_failures_loop1.body

theorem compute_layout (self : FnLift) (input : LiftInput) :
    Preserves (FnLift.compute_layout self input) effectTable (effectTable self) := by
  unfold FnLift.compute_layout
  emission_effects

theorem compute_effects (self : FnLift) (input : LiftInput) :
    Preserves (FnLift.compute_effects self input) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.compute_effects
  emission_effects

theorem prune_guard_failures (self : FnLift) (input : LiftInput) :
    Preserves (FnLift.prune_guard_failures self input) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.prune_guard_failures
  emission_effects

theorem liveness (self : FnLift) :
    Preserves (FnLift.liveness self) effectTable (effectTable self) := by
  unfold FnLift.liveness
  emission_effects

theorem lift_all (self : FnLift) (input : LiftInput) :
    Preserves (FnLift.lift_all self input) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.lift_all
  emission_effects

end Worker

theorem lift_instr_bounds {input : LiftInput} {before after : FnLift} {index block : Usize}
    {out : core.result.Result Usize CompileError}
    (run : FnLift.lift_instr before input index block = ok (out, after)) :
    effectTable after = effectTable before :=
  Worker.lift_instr before input index block (out, after) run

private theorem instruction_path_table {input : LiftInput} {block : Usize} {start finish : FnLift × Usize}
    (steps : LiftCfgSim.EmissionSteps input block start finish) :
    effectTable finish.1 = effectTable start.1 := by
  induction steps with
  | refl => rfl
  | next _ _ dispatch _ ih => exact (Worker.lift_instr _ _ _ _ _ dispatch).trans ih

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

private theorem block_path_table {input : LiftInput} {start finish : FnLift × Usize}
    (steps : LiftCfgSim.FunctionEmissionSteps input start finish) :
    effectTable finish.1 = effectTable start.1 := by
  induction steps with
  | refl => rfl
  | skip _ _ _ ih => exact ih
  | emit _ _ run _ ih => exact (full_block_effect_table run).trans ih

/-- The function schedule keeps the block bounds and the label table. -/
theorem function_bounds {input : LiftInput} {start finish : FnLift × Usize}
    (steps : LiftCfgSim.FunctionEmissionSteps input start finish) :
    effectTable finish.1 = effectTable start.1 :=
  block_path_table steps

/-- A block's dispatcher walk keeps the block bounds and the label table. -/
theorem emission_bounds {input : LiftInput} {block : Usize} {start finish : FnLift × Usize}
    (steps : LiftCfgSim.EmissionSteps input block start finish) :
    effectTable finish.1 = effectTable start.1 :=
  instruction_path_table steps

/-- A production block start keeps the block bounds and the label table. -/
theorem block_start_bounds {state : FnLift} {block : Usize} {start : FnLift × Usize}
    (started : LiftLiteral.BlockStarts state block start) :
    effectTable start.1 = effectTable state :=
  block_start_table started

/-- The handler analysis keeps the block bounds and the label table. -/
theorem analysis_bounds {state after : FnLift} {input : LiftInput} {out : core.result.Result Unit CompileError}
    (run : FnLift.handler_analysis state input = ok (out, after)) : effectTable after = effectTable state :=
  Worker.handler_analysis state input (out, after) run

end BeamcProofs.Sim.BeamToSsa.LiftBoundsFields
