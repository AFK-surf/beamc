import BeamcProofs.Sim.BeamToSsa.LiftLiteral

/-! The tables the handler analysis reads and writes survive the `lift_all`
prefix: synthetic entry allocation, formal parameters, their installation,
the live-in parameters of every reachable block, and the entry jump. The
proofs follow `LiftLiteral`'s for the effect table, over more fields. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftStartTables

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Escape (loop_success)
open LiftLiteral

/-- The analysis tables: function start, effects, block bounds, label table
and block entry stacks. -/
def tables (state : FnLift) :=
  (state.fi.start, state.effs, state.bstart, state.bend, state.label_block, state.entry_state, state.lay)

theorem loop_preserves_fields {A B P : Type} (body : A → Result (ControlFlow A B))
    (field : A → P) (output : B → P)
    (done : ∀ a result, body a = ok (.done result) → output result = field a)
    (next : ∀ a result, body a = ok (.cont result) → field result = field a)
    {initial : A} {result : B} (run : loop body initial = ok result) :
    output result = field initial := by
  exact loop_success body (fun a => field a = field initial) (fun b => output b = field initial)
    (fun a b same step => (next a b step).trans same)
    (fun a b same step => (done a b step).trans same) initial result rfl run

theorem entry_new_value_effects {state after : FnLift} {ty : ssa.ValType} {id : ssa.ValId}
    (run : FnLift.new_val state ty = ok (id, after)) : tables after = tables state := by
  simp only [FnLift.new_val, lift, bind_ok] at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2.symm
  rfl

theorem entry_new_block_effects {state after : FnLift} {id : U32}
    (run : FnLift.new_block state = ok (id, after)) : tables after = tables state := by
  simp only [FnLift.new_block, lift, bind_ok] at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2.symm
  rfl

theorem entry_parameter_loop_effects {state after : FnLift} {params args : alloc.vec.Vec ssa.ValId}
    {i : U32} (run : FnLift.lift_all_loop0 state params i = ok (entryParameters after args)) :
    tables after = tables state := by
  let body (cursor : FnLift × alloc.vec.Vec ssa.ValId × U32) :=
    FnLift.lift_all_loop0.body cursor.1 cursor.2.1 cursor.2.2
  refine loop_preserves_fields body (fun a => tables a.1)
    (fun (_, _, _, start, _, _, _, _, lay, bstart, bend, labels, effs, entries, _, _, _, _, _, _, _, _, _) =>
      (start, effs, bstart, bend, labels, entries, lay))
    ?_ ?_ (initial := (state, params, i)) run
  · rintro ⟨before, parameters, j⟩ result step
    unfold body FnLift.lift_all_loop0.body at step
    split at step
    · obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      rfl
  · rintro ⟨before, parameters, j⟩ result step
    unfold body FnLift.lift_all_loop0.body at step
    split at step
    · obtain ⟨⟨_, _⟩, newValue, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      exact entry_new_value_effects newValue
    · cases Result.ok_injective step

theorem live_parameter_loop_effects {state after : FnLift} {total i : U32} {block : Usize}
    {slots outSlots : alloc.vec.Vec U32} {args outArgs : alloc.vec.Vec ssa.ValId}
    (run : FnLift.lift_all_loop1_loop0 state total block slots args i = ok (after, outSlots, outArgs)) :
    tables after = tables state := by
  let body (cursor : FnLift × alloc.vec.Vec U32 × alloc.vec.Vec ssa.ValId × U32) :=
    FnLift.lift_all_loop1_loop0.body total block cursor.1 cursor.2.1 cursor.2.2.1 cursor.2.2.2
  refine loop_preserves_fields body (fun a => tables a.1) (fun a => tables a.1)
    ?_ ?_ (initial := (state, slots, args, i)) run
  · rintro ⟨_, _, _, _⟩ result step
    unfold body FnLift.lift_all_loop1_loop0.body at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      rfl
  · rintro ⟨_, _, _, _⟩ result step
    unfold body FnLift.lift_all_loop1_loop0.body at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _, _⟩, assign, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      split at assign
      · obtain ⟨_, _, assign⟩ := (bind_eq_ok _ _ _).mp assign
        obtain ⟨_, _, assign⟩ := (bind_eq_ok _ _ _).mp assign
        obtain ⟨_, _, assign⟩ := (bind_eq_ok _ _ _).mp assign
        obtain ⟨⟨_, _⟩, newValue, assign⟩ := (bind_eq_ok _ _ _).mp assign
        obtain ⟨_, _, assign⟩ := (bind_eq_ok _ _ _).mp assign
        obtain rfl := (Prod.mk.inj (Result.ok_injective assign)).1.symm
        exact entry_new_value_effects newValue
      · obtain rfl := (Prod.mk.inj (Result.ok_injective assign)).1.symm
        rfl
    · cases Result.ok_injective step

theorem entry_schedule_effects {state after : FnLift} {nb b : Usize} {total : U32}
    (run : entrySchedule state nb total b = ok (entryScheduleFields after)) :
    tables after = tables state := by
  refine loop_preserves_fields (entryScheduleBody nb total)
    (fun (_, _, fi, lay, bstart, bend, labels, effs, entries, _, _, _, _, _, _, _, _, _) =>
      (fi.start, effs, bstart, bend, labels, entries, lay))
    (fun (_, _, fi, lay, bstart, bend, labels, effs, entries, _, _, _, _, _, _, _, _) =>
      (fi.start, effs, bstart, bend, labels, entries, lay))
    ?_ ?_ (initial := entryScheduleCursor state b) run
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ result step
    dsimp only [entryScheduleBody] at step
    unfold FnLift.lift_all_loop1.body at step
    split at step
    · obtain ⟨slot, _, step⟩ := (bind_eq_ok _ _ _).mp step
      by_cases reachable : core.option.Option.is_some slot = true
      · simp only [ite_eq_left reachable, lift, bind_ok] at step
        obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · simp only [ite_eq_right reachable] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      rfl
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ result step
    dsimp only [entryScheduleBody] at step
    unfold FnLift.lift_all_loop1.body at step
    split at step
    · obtain ⟨slot, _, step⟩ := (bind_eq_ok _ _ _).mp step
      by_cases reachable : core.option.Option.is_some slot = true
      · simp only [ite_eq_left reachable, lift, bind_ok] at step
        obtain ⟨⟨_, _⟩, newBlock, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _, _⟩, params, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        exact (live_parameter_loop_effects params).trans (entry_new_block_effects newBlock)
      · simp only [ite_eq_right reachable] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        rfl
    · cases Result.ok_injective step


/-- The start of the production block emission schedule keeps the analysis
tables of the state `lift_all` began with. -/
theorem lift_all_start_tables {state initialized params before planned start : FnLift} {input : LiftInput}
    {entry total : U32} {args : alloc.vec.Vec ssa.ValId}
    (allocated : allocateEntryBlock state = ok (entry, initialized))
    (arguments : FnLift.lift_all_loop0 initialized (alloc.vec.Vec.with_capacity ssa.ValId
      (UScalar.cast .Usize initialized.fi.arity)) 0#u32 = ok (entryParameters params args))
    (installed : installEntryParams params entry args (alloc.vec.Vec.len state.bstart) = ok before)
    (scheduled : entrySchedule before (alloc.vec.Vec.len state.bstart) total 0#usize =
      ok (entryScheduleFields planned))
    (jump : EntryJump input entry args planned start) :
    tables start = tables state := by
  have initial : tables initialized = tables state := by
    unfold allocateEntryBlock at allocated
    obtain ⟨_, _, allocated⟩ := (bind_eq_ok _ _ _).mp allocated
    obtain ⟨_, _, allocated⟩ := (bind_eq_ok _ _ _).mp allocated
    exact (entry_new_block_effects allocated).trans rfl
  have install : tables before = tables params := by
    unfold installEntryParams at installed
    obtain ⟨_, _, installed⟩ := (bind_eq_ok _ _ _).mp installed
    obtain ⟨⟨_, _⟩, _, installed⟩ := (bind_eq_ok _ _ _).mp installed
    obtain ⟨_, _, installed⟩ := (bind_eq_ok _ _ _).mp installed
    obtain rfl := (Result.ok_injective installed).symm
    rfl
  have started : tables start = tables planned := by
    obtain ⟨_, _, _, _, _, _, _, _, _, finished⟩ := jump
    simp only [FnLift.terminate, lift, bind_ok] at finished
    obtain ⟨⟨_, _⟩, _, finished⟩ := (bind_eq_ok _ _ _).mp finished
    obtain rfl := (Result.ok_injective finished).symm
    rfl
  exact started.trans ((entry_schedule_effects scheduled).trans
    (install.trans ((entry_parameter_loop_effects arguments).trans initial)))

end BeamcProofs.Sim.BeamToSsa.LiftStartTables
