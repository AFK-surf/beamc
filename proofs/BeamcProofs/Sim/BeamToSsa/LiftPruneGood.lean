import BeamcProofs.Sim.BeamToSsa.LiftPruneTerms

/-! Guard pruning marks `bif_total` only on rows with an operand type: a row
without one keeps `bif_total = false`. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftPreparedFrames

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

/-- Every row without an operand type is not marked `bif_total`. -/
def GoodRows (effects : alloc.vec.Vec BeamcCore.Lift.ssa.lift.Eff) : Prop :=
  ∀ r ∈ effects.val, r.bif_type = none → r.bif_total = false

theorem good_update {rows : alloc.vec.Vec GuardEffect} {index : Usize}
    {old new : GuardEffect} {back : GuardEffect → alloc.vec.Vec GuardEffect}
    (read : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice GuardEffect)
      rows index = ok (old, back))
    (good : GoodRows rows) (fresh : new.bif_type = none → new.bif_total = false) :
    GoodRows (back new) ∧ rows.val[index.val]? = some old := by
  rw [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize, ← alloc.vec.Vec.index_slice_index] at read
  obtain ⟨actual, indexed, read⟩ := (bind_eq_ok _ _ _).mp read
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective read)
  obtain ⟨inside, atIndex⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ indexed
  refine ⟨fun r mem => ?_, by rw [List.getElem?_eq_getElem inside, atIndex]⟩
  rw [alloc.vec.Vec.set_val_eq] at mem
  rcases List.mem_or_eq_of_mem_set mem with kept | rfl
  · exact good r kept
  · exact fresh

theorem index_mut_row {rows : alloc.vec.Vec GuardEffect} {index : Usize}
    {old : GuardEffect} {back : GuardEffect → alloc.vec.Vec GuardEffect}
    (read : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice GuardEffect)
      rows index = ok (old, back)) : rows.val[index.val]? = some old := by
  rw [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize, ← alloc.vec.Vec.index_slice_index] at read
  obtain ⟨actual, indexed, read⟩ := (bind_eq_ok _ _ _).mp read
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective read)
  obtain ⟨inside, atIndex⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ indexed
  rw [List.getElem?_eq_getElem inside, atIndex]

/-- The type pass writes `bif_total` back to the row it read. -/
theorem good_mark {rows : alloc.vec.Vec GuardEffect} {index : Usize}
    {old : GuardEffect} {back : GuardEffect → alloc.vec.Vec GuardEffect} {total : Bool} {row : GuardEffect}
    (read : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice GuardEffect)
      rows index = ok (old, back))
    (good : GoodRows rows) (rowAt : rows.val[index.val]? = some row) (fresh : row.bif_type = none → total = false) :
    GoodRows (back { old with bif_total := total }) := by
  have same : old = row := Option.some.inj ((index_mut_row read).symm.trans rowAt)
  subst same
  exact (good_update read good fresh).1

theorem instruction_type_loop_good {state : FnLift} {input : LiftInput}
    {index ei : Usize} {unknown types branchTypes : Slice U16} {effect : GuardEffect} {total : Bool}
    {cursor : InstructionTypeCursor} {out}
    (good : GoodRows state.effs) {row : GuardEffect} (rowAt : state.effs.val[ei.val]? = some row)
    (fresh : row.bif_type = none → total = false)
    (run : loop (instructionTypesBody state input index unknown types ei effect total branchTypes) cursor = ok out) :
    GoodRows out.2.1 := by
  refine BeamcProofs.Opt.Escape.loop_success _ (fun _ => True)
    (fun out => GoodRows out.2.1) (by intros; trivial) ?_ _ _ True.intro run
  rintro ⟨entries, work, i⟩ finished _ step
  simp only [instructionTypesBody, FnLift.propagate_instruction_types_loop.body] at step
  split at step
  · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨status, _, step⟩ := (bind_eq_ok _ _ _).mp step
    cases status with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
      subst finished
      exact good
    | Ok block =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
      obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
  · cases pushed : effect.push with
    | none =>
      simp only [pushed] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact good_mark read good rowAt fresh
    | some item =>
      obtain ⟨slot, label, isCatch⟩ := item
      simp only [pushed] at step
      obtain ⟨status, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
        subst finished
        exact good
      | Ok block =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, read, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        exact good_mark read good rowAt fresh

theorem instruction_type_good {state after : FnLift} {input : LiftInput} {i : Usize}
    {unknown types types' : Slice U16} {entries entries' : GuardEntries} {work work' : GuardQueue} {status}
    (run : FnLift.propagate_instruction_types state input i unknown types entries work =
      ok (status, after, types', entries', work')) :
    GoodRows state.effs → GoodRows after.effs := by
  intro good
  unfold FnLift.propagate_instruction_types at run
  obtain ⟨ei, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨row, rowRead, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨bifType, total⟩, typed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨branchTypes, _, run⟩ := (bind_eq_ok _ _ _).mp run
  change Std.bind (loop (instructionTypesBody state input i unknown types ei
    { row with bif_type := bifType } total branchTypes) (entries, work, 0#usize)) _ = _ at run
  obtain ⟨⟨_, _, _, _, _⟩, loops, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl, _, _, _⟩ := Result.ok_injective run
  obtain ⟨inside, found⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ rowRead
  refine instruction_type_loop_good (row := row) good (by rw [List.getElem?_eq_getElem inside, found]) ?_ loops
  intro none'
  rw [none'] at typed
  exact (Prod.mk.inj (Result.ok_injective typed)).2.symm

theorem block_type_step_good {input : LiftInput} {b : Usize} {unknown : Slice U16}
    (cursor : BlockTypeCursor) (flow : ControlFlow BlockTypeCursor BlockTypeResult)
    (run : blockTypesBody input b unknown cursor = ok flow) :
    GoodRows cursor.1.effs → GoodRows (match flow with | .cont next => next.1 | .done out => out.2.1).effs := by
  intro good
  rcases cursor with ⟨state, entries, work, types, i, fallthrough⟩
  simp only [blockTypesBody, FnLift.propagate_types_loop.body] at run
  obtain ⟨limit, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases fallthrough with
  | false =>
    simp only [Bool.false_eq_true, ite_false, ite_self] at run
    obtain rfl := (Result.ok_injective run).symm
    exact good
  | true =>
    by_cases inside : i < limit
    · simp only [ite_eq_left inside, ite_true, lift, bind_ok] at run
      rcases deref : alloc.vec.Vec.deref_mut types with ⟨_, _⟩
      simp only [deref] at run
      obtain ⟨⟨status, _, _, _, _⟩, transfer, run⟩ := (bind_eq_ok _ _ _).mp run
      have same := instruction_type_good transfer good
      cases status with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
        subst flow
        exact same
      | Ok falls =>
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue falls)) _ = _ at run
        rw [bind_ok] at run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain rfl := (Result.ok_injective run).symm
        exact same
    · simp only [ite_eq_right inside, ite_true] at run
      obtain ⟨next, _, run⟩ := (bind_eq_ok _ _ _).mp run
      by_cases existsEntry : next < Slice.len entries
      · simp only [ite_eq_left existsEntry] at run
        obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain rfl := (Result.ok_injective run).symm
        exact good
      · simp only [ite_eq_right existsEntry] at run
        obtain rfl := (Result.ok_injective run).symm
        exact good

theorem block_type_good {state after : FnLift} {input : LiftInput} {b : Usize}
    {unknown : Slice U16} {entries entries' : GuardEntries} {work work' : GuardQueue} {status}
    (run : FnLift.propagate_types state input b unknown entries work = ok (status, after, entries', work')) :
    GoodRows state.effs → GoodRows after.effs := by
  intro good
  unfold FnLift.propagate_types at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold FnLift.propagate_types_loop at run
  change loop (blockTypesBody input b unknown) _ = _ at run
  exact BeamcProofs.Opt.Escape.loop_success _ (fun (c : BlockTypeCursor) => GoodRows c.1.effs)
    (fun out => GoodRows out.2.1.effs)
    (fun cursor next invariant step => block_type_step_good cursor (.cont next) step invariant)
    (fun cursor out invariant step => block_type_step_good cursor (.done out) step invariant)
    _ _ good run


theorem guard_erase_good {state : FnLift} {i : Usize} {out}
    (run : FnLift.prune_guard_failures_loop1_loop0 state i = ok out) (good : GoodRows state.effs) :
    ∃ after, out = pruneFields after ∧ GoodRows after.effs := by
  unfold FnLift.prune_guard_failures_loop1_loop0 at run
  refine BeamcProofs.Opt.Escape.loop_success _ (fun (c : FnLift × Usize) => GoodRows c.1.effs)
    (fun out => ∃ after, out = pruneFields after ∧ GoodRows after.effs) ?_ ?_ _ _ good run
  · rintro ⟨prior, i⟩ next invariant step
    simp only [FnLift.prune_guard_failures_loop1_loop0.body] at step
    split at step
    · obtain ⟨⟨effect, back⟩, atIndex, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨edges, raises⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      have row := index_mut_row atIndex
      exact (good_update (new := { effect with edges, raises }) atIndex invariant
        (invariant effect (List.mem_of_getElem? row))).1
    · cases Result.ok_injective step
  · rintro ⟨prior, i⟩ final invariant step
    simp only [FnLift.prune_guard_failures_loop1_loop0.body] at step
    split at step
    · obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact ⟨prior, rfl, invariant⟩

theorem guard_worklist_good {state after : FnLift} {input : LiftInput} {unknown : alloc.vec.Vec U16}
    {entries : alloc.vec.Vec (Option (alloc.vec.Vec U16))} {work : GuardQueue} {i : Usize}
    (run : loop (guardWorkBody input unknown) (state, entries, work, i) = ok (.Ok (), after))
    (good : GoodRows state.effs) : GoodRows after.effs := by
  refine (BeamcProofs.Opt.Escape.loop_success _ (fun (c : GuardWorkCursor) => GoodRows c.1.effs)
    (fun (out : GuardWorkResult) => out.1 = .Ok () → GoodRows out.2.effs)
    ?_ ?_ _ _ good run) rfl
  · rintro ⟨prior, entries, work, i⟩ next invariant step
    simp only [guardWorkBody, FnLift.prune_guard_failures_loop1.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      simp only [lift, bind_ok] at step
      obtain ⟨⟨status, _, _, _⟩, visit, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
      | Ok value =>
        cases value
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _ at step
        rw [bind_ok] at step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        exact block_type_good visit invariant
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
  · rintro ⟨prior, entries, work, i⟩ final invariant step success
    simp only [guardWorkBody, FnLift.prune_guard_failures_loop1.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      simp only [lift, bind_ok] at step
      obtain ⟨⟨status, _, _, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
        subst final
        cases success
      | Ok value =>
        cases value
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _ at step
        rw [bind_ok] at step
        cases Result.ok_injective step
    · obtain ⟨_, erased, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨after, rfl, preserved⟩ := guard_erase_good erased invariant
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact preserved

/-- Guard pruning marks `bif_total` only on rows with an operand type. -/
theorem guard_pruning_good {state after : FnLift} {input : LiftInput}
    (run : FnLift.prune_guard_failures state input = ok (.Ok (), after)) (good : GoodRows state.effs) :
    GoodRows after.effs := by
  unfold FnLift.prune_guard_failures at run
  obtain ⟨out, scanned, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨g, rfl⟩ := guard_scan_fields scanned
  change (if g = state.effs.len then ok ((.Ok () : core.result.Result Unit CompileError), state) else _) = _ at run
  split at run
  · obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2
    exact good
  · simp only [lift, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨status, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases status with
    | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
    | Ok block =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, back⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨facts, pending⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
      change loop (guardWorkBody input _) (state, back facts, pending, 0#usize) = _ at run
      exact guard_worklist_good run good

end BeamcProofs.Sim.BeamToSsa.LiftPreparedFrames
