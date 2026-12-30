import BeamcProofs.Sim.BeamToSsa.LiftPreparedFrames

/-! Guard pruning keeps every effect's `terminator` flag and operand type.
The proofs are `LiftLiteral`'s for the handler columns, with these two fields
as the column. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftPreparedFrames

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

def termColumn (effect : BeamcCore.Lift.ssa.lift.Eff) := (effect.terminator, effect.bif_type)

def termRows (effects : alloc.vec.Vec BeamcCore.Lift.ssa.lift.Eff) := effects.val.map termColumn

/-- The function start and the terminator flags and operand types of the effect table. -/
def TermEffects (state : FnLift) := (state.fi.start, termRows state.effs)

theorem term_read_before {before after : FnLift} {index : Usize} {effect : GuardEffect}
    (preserved : TermEffects after = TermEffects before)
    (read : FnLift.eff after index = ok effect) :
    ∃ prior, FnLift.eff before index = ok prior ∧
      termColumn prior = termColumn effect := by
  have start : after.fi.start = before.fi.start := congrArg Prod.fst preserved
  have rows : termRows after.effs = termRows before.effs := congrArg Prod.snd preserved
  unfold FnLift.eff at read
  obtain ⟨relative, subtract, selected⟩ := (bind_eq_ok _ _ _).mp read
  obtain ⟨inside, atIndex⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ selected
  have item : after.effs.val[relative.val]? = some effect :=
    (List.getElem?_eq_getElem inside).trans (congrArg some atIndex.symm)
  have paired := congrArg (fun list => list[relative.val]?) rows
  simp only [termRows, List.getElem?_map, item, Option.map_some] at paired
  cases previous : before.effs.val[relative.val]? with
  | none => simp [previous] at paired
  | some prior =>
    simp only [previous, Option.map_some, Option.some.injEq] at paired
    refine ⟨prior, ?_, ?_⟩
    · unfold FnLift.eff
      rw [← start, subtract, bind_ok]
      exact LiftRegisters.indexed_of_getElem? before.effs relative prior previous
    · exact paired.symm

theorem term_update_preserved {rows : alloc.vec.Vec GuardEffect} {index : Usize}
    {old new : GuardEffect} {back : GuardEffect → alloc.vec.Vec GuardEffect}
    (read : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice GuardEffect)
      rows index = ok (old, back))
    (unchanged : termColumn new = termColumn old) :
    termRows (back new) = termRows rows := by
  rw [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize, ← alloc.vec.Vec.index_slice_index] at read
  obtain ⟨actual, indexed, read⟩ := (bind_eq_ok _ _ _).mp read
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective read)
  obtain ⟨inside, atIndex⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ indexed
  unfold termRows
  rw [alloc.vec.Vec.set_val_eq]
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map]
  by_cases same : index.val = i
  · subst i
    rw [List.getElem?_set_self inside, List.getElem?_eq_getElem inside, ← atIndex]
    exact congrArg some unchanged
  · rw [List.getElem?_set_ne same]

theorem instruction_type_loop_terms {state : FnLift} {input : LiftInput}
    {index ei : Usize} {unknown types branchTypes : Slice U16} {effect : GuardEffect} {total : Bool}
    {cursor : InstructionTypeCursor} {out}
    (run : loop (instructionTypesBody state input index unknown types ei effect total branchTypes) cursor = ok out) :
    termRows out.2.1 = termRows state.effs := by
  refine BeamcProofs.Opt.Escape.loop_success _ (fun _ => True)
    (fun out => termRows out.2.1 = termRows state.effs) (by intros; trivial) ?_ _ _ True.intro run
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
      exact term_update_preserved read rfl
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
        exact term_update_preserved read rfl

theorem instruction_type_terms {state after : FnLift} {input : LiftInput} {i : Usize}
    {unknown types types' : Slice U16} {entries entries' : GuardEntries} {work work' : GuardQueue} {status}
    (run : FnLift.propagate_instruction_types state input i unknown types entries work =
      ok (status, after, types', entries', work')) :
    TermEffects after = TermEffects state := by
  unfold FnLift.propagate_instruction_types at run
  obtain ⟨ei, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨row, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨bifType, total⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨branchTypes, _, run⟩ := (bind_eq_ok _ _ _).mp run
  change Std.bind (loop (instructionTypesBody state input i unknown types ei
    { row with bif_type := bifType } total branchTypes) (entries, work, 0#usize)) _ = _ at run
  obtain ⟨⟨_, _, _, _, _⟩, loops, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl, _, _, _⟩ := Result.ok_injective run
  exact congrArg (state.fi.start, ·) (instruction_type_loop_terms loops)

theorem block_type_step_terms {input : LiftInput} {b : Usize} {unknown : Slice U16}
    (cursor : BlockTypeCursor) (flow : ControlFlow BlockTypeCursor BlockTypeResult)
    (run : blockTypesBody input b unknown cursor = ok flow) :
    TermEffects (match flow with | .cont next => next.1 | .done out => out.2.1) =
      TermEffects cursor.1 := by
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
      have same := instruction_type_terms transfer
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

theorem block_type_terms {state after : FnLift} {input : LiftInput} {b : Usize}
    {unknown : Slice U16} {entries entries' : GuardEntries} {work work' : GuardQueue} {status}
    (run : FnLift.propagate_types state input b unknown entries work = ok (status, after, entries', work')) :
    TermEffects after = TermEffects state := by
  unfold FnLift.propagate_types at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold FnLift.propagate_types_loop at run
  change loop (blockTypesBody input b unknown) _ = _ at run
  exact BeamcProofs.Opt.Escape.loop_success _ (fun (c : BlockTypeCursor) =>
    TermEffects c.1 = TermEffects state)
    (fun out => TermEffects out.2.1 = TermEffects state)
    (fun cursor next invariant step => (block_type_step_terms cursor (.cont next) step).trans invariant)
    (fun cursor out invariant step => (block_type_step_terms cursor (.done out) step).trans invariant)
    _ _ rfl run

theorem guard_erase_terms {state : FnLift} {i : Usize} {out}
    (run : FnLift.prune_guard_failures_loop1_loop0 state i = ok out) :
    ∃ after, out = pruneFields after ∧ TermEffects after = TermEffects state := by
  unfold FnLift.prune_guard_failures_loop1_loop0 at run
  refine BeamcProofs.Opt.Escape.loop_success _ (fun (c : FnLift × Usize) =>
    TermEffects c.1 = TermEffects state)
    (fun out => ∃ after, out = pruneFields after ∧ TermEffects after = TermEffects state) ?_ ?_ _ _ rfl run
  · rintro ⟨prior, i⟩ next invariant step
    simp only [FnLift.prune_guard_failures_loop1_loop0.body] at step
    split at step
    · obtain ⟨⟨effect, back⟩, atIndex, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨edges, raises⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      have preserves := term_update_preserved (new := { effect with edges, raises }) atIndex rfl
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

theorem guard_worklist_terms {state after : FnLift} {input : LiftInput} {unknown : alloc.vec.Vec U16}
    {entries : alloc.vec.Vec (Option (alloc.vec.Vec U16))} {work : GuardQueue} {i : Usize}
    (run : loop (guardWorkBody input unknown) (state, entries, work, i) = ok (.Ok (), after)) :
    TermEffects after = TermEffects state := by
  refine (BeamcProofs.Opt.Escape.loop_success _ (fun (c : GuardWorkCursor) =>
    TermEffects c.1 = TermEffects state)
    (fun (out : GuardWorkResult) => out.1 = .Ok () → TermEffects out.2 = TermEffects state)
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
        exact (block_type_terms visit).trans invariant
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
      obtain ⟨after, rfl, preserved⟩ := guard_erase_terms erased
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact preserved.trans invariant

theorem guard_pruning_terms {state after : FnLift} {input : LiftInput}
    (run : FnLift.prune_guard_failures state input = ok (.Ok (), after)) :
    TermEffects after = TermEffects state := by
  unfold FnLift.prune_guard_failures at run
  obtain ⟨out, scanned, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨g, rfl⟩ := guard_scan_fields scanned
  change (if g = state.effs.len then ok ((.Ok () : core.result.Result Unit CompileError), state) else _) = _ at run
  split at run
  · obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2
    rfl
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
      exact guard_worklist_terms run

end BeamcProofs.Sim.BeamToSsa.LiftPreparedFrames
