import BeamcProofs.Sim.BeamToSsa.LiftPruneTerms

/-! Guard pruning clears an effect's edges only when it marks the effect
`bif_total`. The type worklist keeps every row's edges; the final erasure
keeps them in every row it does not mark. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftPreparedFrames

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

def edgeColumn (effect : BeamcCore.Lift.ssa.lift.Eff) := effect.edges

def edgeRows (effects : alloc.vec.Vec BeamcCore.Lift.ssa.lift.Eff) := effects.val.map edgeColumn

/-- The function start and the edges of the effect table. -/
def EdgeEffects (state : FnLift) := (state.fi.start, edgeRows state.effs)

/-- The edges of a row not marked `bif_total`. -/
def keptColumn (effect : BeamcCore.Lift.ssa.lift.Eff) : Option (alloc.vec.Vec U32) :=
  if effect.bif_total then none else some effect.edges

def keptRows (effects : alloc.vec.Vec BeamcCore.Lift.ssa.lift.Eff) := effects.val.map keptColumn

def KeptEffects (state : FnLift) := (state.fi.start, keptRows state.effs)

theorem edge_read_before {before after : FnLift} {index : Usize} {effect : GuardEffect}
    (preserved : EdgeEffects after = EdgeEffects before)
    (read : FnLift.eff after index = ok effect) :
    ∃ prior, FnLift.eff before index = ok prior ∧
      prior.edges = effect.edges := by
  have start : after.fi.start = before.fi.start := congrArg Prod.fst preserved
  have rows : edgeRows after.effs = edgeRows before.effs := congrArg Prod.snd preserved
  unfold FnLift.eff at read
  obtain ⟨relative, subtract, selected⟩ := (bind_eq_ok _ _ _).mp read
  obtain ⟨inside, atIndex⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ selected
  have item : after.effs.val[relative.val]? = some effect :=
    (List.getElem?_eq_getElem inside).trans (congrArg some atIndex.symm)
  have paired := congrArg (fun list => list[relative.val]?) rows
  simp only [edgeRows, List.getElem?_map, item, Option.map_some] at paired
  cases previous : before.effs.val[relative.val]? with
  | none => simp [previous] at paired
  | some prior =>
    simp only [previous, Option.map_some, Option.some.injEq] at paired
    refine ⟨prior, ?_, ?_⟩
    · unfold FnLift.eff
      rw [← start, subtract, bind_ok]
      exact LiftRegisters.indexed_of_getElem? before.effs relative prior previous
    · simpa only [edgeColumn] using paired.symm

theorem edge_update_preserved {rows : alloc.vec.Vec GuardEffect} {index : Usize}
    {old new : GuardEffect} {back : GuardEffect → alloc.vec.Vec GuardEffect}
    (read : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice GuardEffect)
      rows index = ok (old, back))
    (unchanged : edgeColumn new = edgeColumn old) :
    edgeRows (back new) = edgeRows rows := by
  rw [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize, ← alloc.vec.Vec.index_slice_index] at read
  obtain ⟨actual, indexed, read⟩ := (bind_eq_ok _ _ _).mp read
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective read)
  obtain ⟨inside, atIndex⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ indexed
  unfold edgeRows
  rw [alloc.vec.Vec.set_val_eq]
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map]
  by_cases same : index.val = i
  · subst i
    rw [List.getElem?_set_self inside, List.getElem?_eq_getElem inside, ← atIndex]
    exact congrArg some unchanged
  · rw [List.getElem?_set_ne same]

theorem instruction_type_loop_edges {state : FnLift} {input : LiftInput}
    {index ei : Usize} {unknown types branchTypes : Slice U16} {effect : GuardEffect} {total : Bool}
    {cursor : InstructionTypeCursor} {out}
    (run : loop (instructionTypesBody state input index unknown types ei effect total branchTypes) cursor = ok out) :
    edgeRows out.2.1 = edgeRows state.effs := by
  refine BeamcProofs.Opt.Escape.loop_success _ (fun _ => True)
    (fun out => edgeRows out.2.1 = edgeRows state.effs) (by intros; trivial) ?_ _ _ True.intro run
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
      rfl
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
      exact edge_update_preserved read rfl
    | some item =>
      obtain ⟨slot, label, isCatch⟩ := item
      simp only [pushed] at step
      obtain ⟨status, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
        subst finished
        rfl
      | Ok block =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, read, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        exact edge_update_preserved read rfl

theorem instruction_type_edges {state after : FnLift} {input : LiftInput} {i : Usize}
    {unknown types types' : Slice U16} {entries entries' : GuardEntries} {work work' : GuardQueue} {status}
    (run : FnLift.propagate_instruction_types state input i unknown types entries work =
      ok (status, after, types', entries', work')) :
    EdgeEffects after = EdgeEffects state := by
  unfold FnLift.propagate_instruction_types at run
  obtain ⟨ei, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨row, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨bifType, total⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨branchTypes, _, run⟩ := (bind_eq_ok _ _ _).mp run
  change Std.bind (loop (instructionTypesBody state input i unknown types ei
    { row with bif_type := bifType } total branchTypes) (entries, work, 0#usize)) _ = _ at run
  obtain ⟨⟨_, _, _, _, _⟩, loops, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl, _, _, _⟩ := Result.ok_injective run
  exact congrArg (state.fi.start, ·) (instruction_type_loop_edges loops)

theorem block_type_step_edges {input : LiftInput} {b : Usize} {unknown : Slice U16}
    (cursor : BlockTypeCursor) (flow : ControlFlow BlockTypeCursor BlockTypeResult)
    (run : blockTypesBody input b unknown cursor = ok flow) :
    EdgeEffects (match flow with | .cont next => next.1 | .done out => out.2.1) =
      EdgeEffects cursor.1 := by
  rcases cursor with ⟨state, entries, work, types, i, fallthrough⟩
  simp only [blockTypesBody, FnLift.propagate_types_loop.body] at run
  obtain ⟨limit, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases fallthrough with
  | false =>
    simp only [Bool.false_eq_true, ite_false, ite_self] at run
    obtain rfl := (Result.ok_injective run).symm
    rfl
  | true =>
    by_cases inside : i < limit
    · simp only [ite_eq_left inside, ite_true, lift, bind_ok] at run
      rcases deref : alloc.vec.Vec.deref_mut types with ⟨_, _⟩
      simp only [deref] at run
      obtain ⟨⟨status, _, _, _, _⟩, transfer, run⟩ := (bind_eq_ok _ _ _).mp run
      have same := instruction_type_edges transfer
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
        rfl
      · simp only [ite_eq_right existsEntry] at run
        obtain rfl := (Result.ok_injective run).symm
        rfl

theorem block_type_edges {state after : FnLift} {input : LiftInput} {b : Usize}
    {unknown : Slice U16} {entries entries' : GuardEntries} {work work' : GuardQueue} {status}
    (run : FnLift.propagate_types state input b unknown entries work = ok (status, after, entries', work')) :
    EdgeEffects after = EdgeEffects state := by
  unfold FnLift.propagate_types at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold FnLift.propagate_types_loop at run
  change loop (blockTypesBody input b unknown) _ = _ at run
  exact BeamcProofs.Opt.Escape.loop_success _ (fun (c : BlockTypeCursor) =>
    EdgeEffects c.1 = EdgeEffects state)
    (fun out => EdgeEffects out.2.1 = EdgeEffects state)
    (fun cursor next invariant step => (block_type_step_edges cursor (.cont next) step).trans invariant)
    (fun cursor out invariant step => (block_type_step_edges cursor (.done out) step).trans invariant)
    _ _ rfl run

theorem kept_read_before {before after : FnLift} {index : Usize} {effect : GuardEffect}
    (preserved : KeptEffects after = KeptEffects before)
    (read : FnLift.eff after index = ok effect) :
    ∃ prior, FnLift.eff before index = ok prior ∧
      keptColumn prior = keptColumn effect := by
  have start : after.fi.start = before.fi.start := congrArg Prod.fst preserved
  have rows : keptRows after.effs = keptRows before.effs := congrArg Prod.snd preserved
  unfold FnLift.eff at read
  obtain ⟨relative, subtract, selected⟩ := (bind_eq_ok _ _ _).mp read
  obtain ⟨inside, atIndex⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ selected
  have item : after.effs.val[relative.val]? = some effect :=
    (List.getElem?_eq_getElem inside).trans (congrArg some atIndex.symm)
  have paired := congrArg (fun list => list[relative.val]?) rows
  simp only [keptRows, List.getElem?_map, item, Option.map_some] at paired
  cases previous : before.effs.val[relative.val]? with
  | none => simp [previous] at paired
  | some prior =>
    simp only [previous, Option.map_some, Option.some.injEq] at paired
    refine ⟨prior, ?_, ?_⟩
    · unfold FnLift.eff
      rw [← start, subtract, bind_ok]
      exact LiftRegisters.indexed_of_getElem? before.effs relative prior previous
    · exact paired.symm

theorem kept_update_preserved {rows : alloc.vec.Vec GuardEffect} {index : Usize}
    {old new : GuardEffect} {back : GuardEffect → alloc.vec.Vec GuardEffect}
    (read : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice GuardEffect)
      rows index = ok (old, back))
    (unchanged : keptColumn new = keptColumn old) :
    keptRows (back new) = keptRows rows := by
  rw [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize, ← alloc.vec.Vec.index_slice_index] at read
  obtain ⟨actual, indexed, read⟩ := (bind_eq_ok _ _ _).mp read
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective read)
  obtain ⟨inside, atIndex⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ indexed
  unfold keptRows
  rw [alloc.vec.Vec.set_val_eq]
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map]
  by_cases same : index.val = i
  · subst i
    rw [List.getElem?_set_self inside, List.getElem?_eq_getElem inside, ← atIndex]
    exact congrArg some unchanged
  · rw [List.getElem?_set_ne same]


theorem guard_erase_kept {state : FnLift} {i : Usize} {out}
    (run : FnLift.prune_guard_failures_loop1_loop0 state i = ok out) :
    ∃ after, out = pruneFields after ∧ KeptEffects after = KeptEffects state := by
  unfold FnLift.prune_guard_failures_loop1_loop0 at run
  refine BeamcProofs.Opt.Escape.loop_success _ (fun (c : FnLift × Usize) =>
    KeptEffects c.1 = KeptEffects state)
    (fun out => ∃ after, out = pruneFields after ∧ KeptEffects after = KeptEffects state) ?_ ?_ _ _ rfl run
  · rintro ⟨prior, i⟩ next invariant step
    simp only [FnLift.prune_guard_failures_loop1_loop0.body] at step
    split at step
    · obtain ⟨⟨effect, back⟩, atIndex, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨edges, raises⟩, erased, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      have same : keptColumn { effect with edges, raises } = keptColumn effect := by
        unfold keptColumn
        split at erased
        · rename_i total
          simp only [total, ite_true]
        · rename_i total
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective erased)
          rfl
      have preserves := kept_update_preserved (new := { effect with edges, raises }) atIndex same
      exact (congrArg (prior.fi.start, ·) preserves).trans invariant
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

theorem guard_worklist_kept {state after : FnLift} {input : LiftInput} {unknown : alloc.vec.Vec U16}
    {entries : alloc.vec.Vec (Option (alloc.vec.Vec U16))} {work : GuardQueue} {i : Usize}
    (run : loop (guardWorkBody input unknown) (state, entries, work, i) = ok (.Ok (), after)) :
    ∃ mid, EdgeEffects mid = EdgeEffects state ∧ KeptEffects after = KeptEffects mid := by
  refine (BeamcProofs.Opt.Escape.loop_success _ (fun (c : GuardWorkCursor) =>
    EdgeEffects c.1 = EdgeEffects state)
    (fun (out : GuardWorkResult) => out.1 = .Ok () →
      ∃ mid, EdgeEffects mid = EdgeEffects state ∧ KeptEffects out.2 = KeptEffects mid)
    ?_ ?_ _ _ rfl run) rfl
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
        exact (block_type_edges visit).trans invariant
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
      obtain ⟨after, rfl, preserved⟩ := guard_erase_kept erased
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact ⟨prior, invariant, preserved⟩

/-- A pruned row not marked `bif_total` has the edges it had before pruning. -/
theorem guard_pruning_edges {state after : FnLift} {input : LiftInput}
    (run : FnLift.prune_guard_failures state input = ok (.Ok (), after)) {j : Usize}
    {e : BeamcCore.Lift.ssa.lift.Eff} (read : FnLift.eff after j = ok e) (unmarked : e.bif_total = false) :
    ∃ e1, FnLift.eff state j = ok e1 ∧ e1.edges = e.edges := by
  unfold FnLift.prune_guard_failures at run
  obtain ⟨out, scanned, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨g, rfl⟩ := guard_scan_fields scanned
  change (if g = state.effs.len then ok ((.Ok () : core.result.Result Unit CompileError), state) else _) = _ at run
  split at run
  · obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2
    exact ⟨e, read, rfl⟩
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
      obtain ⟨mid, edges, kept⟩ := guard_worklist_kept run
      obtain ⟨prior, readPrior, column⟩ := kept_read_before kept read
      have priorEdges : prior.edges = e.edges := by
        unfold keptColumn at column
        rw [unmarked] at column
        split at column
        · cases column
        · exact Option.some.inj column
      obtain ⟨e1, read1, edgesEq⟩ := edge_read_before edges readPrior
      exact ⟨e1, read1, edgesEq.trans priorEdges⟩

end BeamcProofs.Sim.BeamToSsa.LiftPreparedFrames
