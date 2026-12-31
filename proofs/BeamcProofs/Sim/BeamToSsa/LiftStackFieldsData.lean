import BeamcProofs.Sim.BeamToSsa.LiftStackFieldsBase

namespace BeamcProofs.Sim.BeamToSsa.LiftStackFields

set_option maxRecDepth 2048
set_option maxHeartbeats 3000000

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

namespace Worker

theorem lift_bs_match_loop.body (s : Slice String) (a : Array U32 7#usize) (s1 : String) (v :
    alloc.vec.Vec String) (v1 : alloc.vec.Vec beam.ExportEntry) (v2 : alloc.vec.Vec beam.ImportEntry) (v3
    : alloc.vec.Vec beam.FunEntry) (v4 : alloc.vec.Vec (alloc.vec.Vec U8)) (v5 : alloc.vec.Vec
    beam.NativeRecordDef) (v6 : alloc.vec.Vec beam.LineEntry) (v7 : alloc.vec.Vec U8) (v8 : alloc.vec.Vec
    beam.BeamInstr) (i : U32) (i1 : U32) (i2 : U32) (v9 : alloc.vec.Vec beam.ExportEntry) (v10 :
    alloc.vec.Vec U8) (v11 : alloc.vec.Vec String) (v12 : alloc.vec.Vec U8) (v13 : alloc.vec.Vec U8) (v14
    : alloc.vec.Vec U8) (o : Option (U32 × U32)) (v15 : alloc.vec.Vec (U32 × U32)) (i3 : U32) (mc :
    ssa.program.ModCtx) (s2 : Slice ssa.LitNode) (idx : Usize) (fail_lab : U32) (ctx_v : ssa.ValId) (l :
    Slice beam.BeamArg) (self : FnLift) (k : Usize) :
    Preserves (FnLift.lift_bs_match_loop.body s a s1 v v1 v2 v3 v4 v5 v6 v7 v8 i i1 i2 v9 v10 v11 v12 v13
      v14 o v15 i3 mc s2 idx fail_lab ctx_v l self k) (flowTable (fun cursor => effectTable cursor.1)
      (fun out => effectTable out.2)) (effectTable self) := by
  unfold FnLift.lift_bs_match_loop.body
  emission_effects

theorem lift_bs_match_loop (self : FnLift) (s : Slice String) (a : Array U32 7#usize) (s1 : String) (v :
    alloc.vec.Vec String) (v1 : alloc.vec.Vec beam.ExportEntry) (v2 : alloc.vec.Vec beam.ImportEntry) (v3
    : alloc.vec.Vec beam.FunEntry) (v4 : alloc.vec.Vec (alloc.vec.Vec U8)) (v5 : alloc.vec.Vec
    beam.NativeRecordDef) (v6 : alloc.vec.Vec beam.LineEntry) (v7 : alloc.vec.Vec U8) (v8 : alloc.vec.Vec
    beam.BeamInstr) (i : U32) (i1 : U32) (i2 : U32) (v9 : alloc.vec.Vec beam.ExportEntry) (v10 :
    alloc.vec.Vec U8) (v11 : alloc.vec.Vec String) (v12 : alloc.vec.Vec U8) (v13 : alloc.vec.Vec U8) (v14
    : alloc.vec.Vec U8) (o : Option (U32 × U32)) (v15 : alloc.vec.Vec (U32 × U32)) (i3 : U32) (mc :
    ssa.program.ModCtx) (s2 : Slice ssa.LitNode) (idx : Usize) (fail_lab : U32) (ctx_v : ssa.ValId) (l :
    Slice beam.BeamArg) (k : Usize) :
    Preserves (FnLift.lift_bs_match_loop self s a s1 v v1 v2 v3 v4 v5 v6 v7 v8 i i1 i2 v9 v10 v11 v12 v13
      v14 o v15 i3 mc s2 idx fail_lab ctx_v l k) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.lift_bs_match_loop
  apply preserves_loop (cursor := fun (cursor : FnLift × Usize) => effectTable cursor.1)
  rintro ⟨x0, x1⟩
  apply lift_bs_match_loop.body

theorem lift_bs_match (self : FnLift) (input : LiftInput) (idx : Usize) :
    Preserves (FnLift.lift_bs_match self input idx) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.lift_bs_match
  emission_effects

theorem lift_bs_get_binary_all (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (idx : Usize) :
    Preserves (FnLift.lift_bs_get_binary_all self input a idx) (fun out => effectTable out.2)
      (effectTable self) := by
  unfold FnLift.lift_bs_get_binary_all
  emission_effects

theorem lift_bitstring (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize) :
    Preserves (FnLift.lift_bitstring self input a op idx) (fun out => effectTable out.2) (effectTable
      self) := by
  unfold FnLift.lift_bitstring
  emission_effects

theorem lift_data (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize) :
    Preserves (FnLift.lift_data self input a op idx) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.lift_data
  emission_effects

theorem apply_hstack (self : FnLift) (input : LiftInput) (idx : Usize) :
    Preserves (FnLift.apply_hstack self input idx) (fun out => effectTable out.2) (appliedStack self idx) :=
  fun _ run => apply_hstack_stack self input idx run

theorem raise_error (self : FnLift) (input : LiftInput) (reason : ssa.ValId) («at» : Usize) :
    Preserves (FnLift.raise_error self input reason «at») (fun out => effectTable out.2) (effectTable
      self) := by
  unfold FnLift.raise_error
  emission_effects

theorem raise_tagged (self : FnLift) (input : LiftInput) (tag_atom : U32) (a : beam.BeamArg) («at» : Usize) :
    Preserves (FnLift.raise_tagged self input tag_atom a «at») (fun out => effectTable out.2)
      (effectTable self) := by
  unfold FnLift.raise_tagged
  emission_effects

theorem lift_exception (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize)
    (other : LiftEffectFields.handlerOpcode op = false) :
    Preserves (FnLift.lift_exception self input a op idx) (fun out => effectTable out.2) (effectTable
      self) := by
  unfold FnLift.lift_exception
  emission_effects

theorem read_f (self : FnLift) (input : LiftInput) (a : beam.BeamArg) («at» : Usize) :
    Preserves (FnLift.read_f self input a «at») (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.read_f
  emission_effects

theorem lift_float (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize) :
    Preserves (FnLift.lift_float self input a op idx) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.lift_float
  emission_effects

theorem lift_fun_call (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx :
    Usize) (b : Usize) :
    Preserves (FnLift.lift_fun_call self input a op idx b) (fun out => effectTable out.2) (effectTable
      self) := by
  unfold FnLift.lift_fun_call
  emission_effects

theorem lift_select_comparison (self : FnLift) (input : LiftInput) (value : ssa.ValId) (key :
    beam.BeamArg) (target : beam.BeamArg) (idx : Usize) :
    Preserves (FnLift.lift_select_comparison self input value key target idx) (fun out => effectTable
      out.2) (effectTable self) := by
  unfold FnLift.lift_select_comparison
  emission_effects

theorem lift_select_fallback_loop.body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule)
    (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (value : ssa.ValId) (entries : Slice beam.BeamArg)
    (idx : Usize) (self : FnLift) (k : Usize) :
    Preserves (FnLift.lift_select_fallback_loop.body s a bm mc s1 value entries idx self k) (flowTable
      (fun cursor => effectTable cursor.1) (fun out => effectTable out.2)) (effectTable self) := by
  unfold FnLift.lift_select_fallback_loop.body
  emission_effects

theorem lift_select_fallback_loop (self : FnLift) (s : Slice String) (a : Array U32 7#usize) (bm :
    beam.BeamModule) (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (value : ssa.ValId) (entries :
    Slice beam.BeamArg) (idx : Usize) (k : Usize) :
    Preserves (FnLift.lift_select_fallback_loop self s a bm mc s1 value entries idx k) (fun out =>
      effectTable out.2) (effectTable self) := by
  unfold FnLift.lift_select_fallback_loop
  apply preserves_loop (cursor := fun (cursor : FnLift × Usize) => effectTable cursor.1)
  rintro ⟨x0, x1⟩
  apply lift_select_fallback_loop.body

theorem lift_select_fallback (self : FnLift) (input : LiftInput) (value : ssa.ValId) (entries : Slice
    beam.BeamArg) (idx : Usize) :
    Preserves (FnLift.lift_select_fallback self input value entries idx) (fun out => effectTable out.2)
      (effectTable self) := by
  unfold FnLift.lift_select_fallback
  emission_effects

theorem lift_select (self : FnLift) (input : LiftInput) (idx : Usize) :
    Preserves (FnLift.lift_select self input idx) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.lift_select
  emission_effects

theorem lift_guard (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize) :
    Preserves (FnLift.lift_guard self input a op idx) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.lift_guard
  emission_effects

theorem read_map_keys_loop.body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule) (mc :
    ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg) (idx : Usize) (self :
    FnLift) (keys : alloc.vec.Vec ssa.ValId) (dsts : alloc.vec.Vec ssa.ValId) (k : Usize) :
    Preserves (FnLift.read_map_keys_loop.body s a bm mc s1 entries idx self keys dsts k) (flowTable (fun
      cursor => effectTable cursor.1) (fun out => effectTable out.2.1)) (effectTable self) := by
  unfold FnLift.read_map_keys_loop.body
  emission_effects

theorem read_map_keys_loop (self : FnLift) (s : Slice String) (a : Array U32 7#usize) (bm :
    beam.BeamModule) (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg)
    (keys : alloc.vec.Vec ssa.ValId) (dsts : alloc.vec.Vec ssa.ValId) (idx : Usize) (k : Usize) :
    Preserves (FnLift.read_map_keys_loop self s a bm mc s1 entries keys dsts idx k) (fun out =>
      effectTable out.2.1) (effectTable self) := by
  unfold FnLift.read_map_keys_loop
  apply preserves_loop (cursor := fun (cursor : FnLift × (alloc.vec.Vec ssa.ValId) × (alloc.vec.Vec
    ssa.ValId) × Usize) => effectTable cursor.1)
  rintro ⟨x0, x1, x2, x3⟩
  apply read_map_keys_loop.body

theorem read_map_keys (self : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg) (keys :
    alloc.vec.Vec ssa.ValId) (dsts : alloc.vec.Vec ssa.ValId) (idx : Usize) :
    Preserves (FnLift.read_map_keys self input entries keys dsts idx) (fun out => effectTable out.2.1)
      (effectTable self) := by
  unfold FnLift.read_map_keys
  emission_effects

theorem write_element_dsts_loop.body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule)
    (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg) (dsts : Slice
    ssa.ValId) (idx : Usize) (self : FnLift) (k : Usize) :
    Preserves (FnLift.write_element_dsts_loop.body s a bm mc s1 entries dsts idx self k) (flowTable (fun
      cursor => effectTable cursor.1) (fun out => effectTable out.2)) (effectTable self) := by
  unfold FnLift.write_element_dsts_loop.body
  emission_effects

theorem write_element_dsts_loop (self : FnLift) (s : Slice String) (a : Array U32 7#usize) (bm :
    beam.BeamModule) (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg)
    (dsts : Slice ssa.ValId) (idx : Usize) (k : Usize) :
    Preserves (FnLift.write_element_dsts_loop self s a bm mc s1 entries dsts idx k) (fun out =>
      effectTable out.2) (effectTable self) := by
  unfold FnLift.write_element_dsts_loop
  apply preserves_loop (cursor := fun (cursor : FnLift × Usize) => effectTable cursor.1)
  rintro ⟨x0, x1⟩
  apply write_element_dsts_loop.body

theorem write_element_dsts (self : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg) (dsts :
    Slice ssa.ValId) (idx : Usize) :
    Preserves (FnLift.write_element_dsts self input entries dsts idx) (fun out => effectTable out.2)
      (effectTable self) := by
  unfold FnLift.write_element_dsts
  emission_effects

end Worker


end BeamcProofs.Sim.BeamToSsa.LiftStackFields
