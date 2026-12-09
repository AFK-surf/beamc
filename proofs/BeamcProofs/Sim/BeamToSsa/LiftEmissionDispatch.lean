import BeamcProofs.Sim.BeamToSsa.LiftEmissionFamilies

namespace BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth

set_option maxRecDepth 2048
set_option maxHeartbeats 3000000

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

namespace Worker

/-- The map and record readers allocate one destination per field. The
destination vector is written to registers only after the primitive. -/
theorem read_map_keys_loop.body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule)
    (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg) (idx : Usize) (self : FnLift)
    (keys dsts : alloc.vec.Vec ssa.ValId) (k : Usize) {floor : Nat} {origin : FnLift}
    (held : Keeps floor origin self) (named : NamesIn floor (count self) dsts.val) :
    Post (FnLift.read_map_keys_loop.body s a bm mc s1 entries idx self keys dsts k)
      (flow (fun out => Keeps floor origin out.1 ∧ count self ≤ count out.1 ∧ rows self ≤ rows out.1 ∧
          NamesIn floor (count out.1) out.2.2.1.val)
        (fun out => Keeps floor origin out.2.1 ∧ count self ≤ count out.2.1 ∧ rows self ≤ rows out.2.1 ∧
          NamesIn floor (count out.2.1) out.2.2.2.val)) := by
  growth

theorem read_record_keys_loop.body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule)
    (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg) (idx : Usize) (self : FnLift)
    (keys : alloc.vec.Vec U32) (dsts : alloc.vec.Vec ssa.ValId) (k : Usize) {floor : Nat} {origin : FnLift}
    (held : Keeps floor origin self) (named : NamesIn floor (count self) dsts.val) :
    Post (FnLift.read_record_keys_loop.body s a bm mc s1 entries idx self keys dsts k)
      (flow (fun out => Keeps floor origin out.1 ∧ count self ≤ count out.1 ∧ rows self ≤ rows out.1 ∧
          NamesIn floor (count out.1) out.2.2.1.val)
        (fun out => Keeps floor origin out.2.1 ∧ count self ≤ count out.2.1 ∧ rows self ≤ rows out.2.1 ∧
          NamesIn floor (count out.2.1) out.2.2.2.val)) := by
  growth

private theorem collect_dsts {κ ρ : Type} {floor : Nat} {origin self : FnLift} {keys : κ}
    {dsts : alloc.vec.Vec ssa.ValId} {k : Usize}
    {body : FnLift × κ × alloc.vec.Vec ssa.ValId × Usize → Result (ControlFlow
      (FnLift × κ × alloc.vec.Vec ssa.ValId × Usize) (ρ × FnLift × κ × alloc.vec.Vec ssa.ValId))}
    (held : Keeps floor origin self) (named : NamesIn floor (count self) dsts.val)
    (step : ∀ state keys dsts k, Keeps floor origin state → NamesIn floor (count state) dsts.val →
      Post (body (state, keys, dsts, k))
        (flow (fun out => Keeps floor origin out.1 ∧ count state ≤ count out.1 ∧ rows state ≤ rows out.1 ∧
            NamesIn floor (count out.1) out.2.2.1.val)
          (fun out => Keeps floor origin out.2.1 ∧ count state ≤ count out.2.1 ∧ rows state ≤ rows out.2.1 ∧
            NamesIn floor (count out.2.1) out.2.2.2.val))) :
    Post (loop body (self, keys, dsts, k)) (fun out => Keeps floor origin out.2.1 ∧ count self ≤ count out.2.1 ∧
      rows self ≤ rows out.2.1 ∧ NamesIn floor (count out.2.1) out.2.2.2.val) := by
  refine post_loop (invariant := fun out => Keeps floor origin out.1 ∧ count self ≤ count out.1 ∧
    rows self ≤ rows out.1 ∧ NamesIn floor (count out.1) out.2.2.1.val) ⟨held, le_refl _, le_refl _, named⟩ ?_
  rintro ⟨state, keys, dsts, k⟩ ⟨held, grows, wider, named⟩
  refine post_mono (step state keys dsts k held named) ?_
  rintro (next | out) ⟨after, more, extra, allocated⟩ <;>
    exact ⟨after, grows.trans more, wider.trans extra, allocated⟩

theorem read_map_keys (self : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg)
    (keys dsts : alloc.vec.Vec ssa.ValId) (idx : Usize) {floor : Nat} {origin : FnLift}
    (held : Keeps floor origin self) (named : NamesIn floor (count self) dsts.val) :
    Post (FnLift.read_map_keys self input entries keys dsts idx) (fun out => Keeps floor origin out.2.1 ∧
      count self ≤ count out.2.1 ∧ rows self ≤ rows out.2.1 ∧ NamesIn floor (count out.2.1) out.2.2.2.val) :=
  collect_dsts held named fun _ _ _ _ held named => read_map_keys_loop.body _ _ _ _ _ _ _ _ _ _ _ held named

theorem read_record_keys (self : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg)
    (keys : alloc.vec.Vec U32) (dsts : alloc.vec.Vec ssa.ValId) (idx : Usize) {floor : Nat} {origin : FnLift}
    (held : Keeps floor origin self) (named : NamesIn floor (count self) dsts.val) :
    Post (FnLift.read_record_keys self input entries keys dsts idx) (fun out => Keeps floor origin out.2.1 ∧
      count self ≤ count out.2.1 ∧ rows self ≤ rows out.2.1 ∧ NamesIn floor (count out.2.1) out.2.2.2.val) :=
  collect_dsts held named fun _ _ _ _ held named => read_record_keys_loop.body _ _ _ _ _ _ _ _ _ _ _ held named

theorem write_element_dsts_loop.body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule)
    (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg) (dsts : Slice ssa.ValId)
    (idx : Usize) (self : FnLift) (k : Usize) {floor : Nat} {origin : FnLift}
    (held : Keeps floor origin self) (named : NamesIn floor (count self) dsts.val) :
    Post (FnLift.write_element_dsts_loop.body s a bm mc s1 entries dsts idx self k)
      (flow (fun out => Keeps floor origin out.1 ∧ count self ≤ count out.1 ∧ rows self ≤ rows out.1)
        (fun out => Keeps floor origin out.2 ∧ count self ≤ count out.2 ∧ rows self ≤ rows out.2)) := by
  growth

theorem write_element_dsts (self : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg)
    (dsts : Slice ssa.ValId) (idx : Usize) {floor : Nat} {origin : FnLift}
    (held : Keeps floor origin self) (named : NamesIn floor (count self) dsts.val) :
    Post (FnLift.write_element_dsts self input entries dsts idx)
      (fun out => Keeps floor origin out.2 ∧ count self ≤ count out.2 ∧ rows self ≤ rows out.2) := by
  unfold FnLift.write_element_dsts FnLift.write_element_dsts_loop
  refine post_loop (invariant := fun out => Keeps floor origin out.1 ∧ count self ≤ count out.1 ∧
    rows self ≤ rows out.1) ⟨held, le_refl _, le_refl _⟩ ?_
  rintro ⟨state, k⟩ ⟨held, grows, wider⟩
  refine post_mono (write_element_dsts_loop.body _ _ _ _ _ _ _ _ state k held (named.mono grows)) ?_
  rintro (next | out) ⟨after, more, extra⟩ <;> exact ⟨after, grows.trans more, wider.trans extra⟩

end Worker

emission_growth lift_get_map_elements lift_get_record_elements read_record_fields_loop.body read_record_fields_loop
  read_record_fields lift_put_record lift_update_record lift_map_or_record lift_nif_start lift_metadata call_target
  lift_bif lift_named_call lift_receive lift_runtime init_y_nil_loop.body init_y_nil_loop init_y_nil
  lift_init_yregs_loop.body lift_init_yregs_loop lift_init_yregs lift_stack lift_instr lift_block_loop2.body

end BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth
