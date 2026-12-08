import BeamcProofs.Sim.BeamToSsa.LiftTotalFields

/-! The compiled effect table stores `effect_of` of each instruction. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftEffectTable

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

/-- The table `compute_effects` builds from an empty vector holds, at every
instruction it read, that instruction's `effect_of`. -/
theorem computed_row {state after : FnLift} {input : LiftInput} {index : Usize}
    {effect : BeamcCore.Lift.ssa.lift.Eff}
    (empty : state.effs.val = [])
    (computed : FnLift.compute_effects state input = ok (.Ok (), after))
    (read : FnLift.eff after index = ok effect) :
    FnLift.effect_of state input index = ok (.Ok effect) := by
  unfold FnLift.compute_effects at computed
  obtain ⟨⟨status, rows⟩, calculate, computed⟩ := (bind_eq_ok _ _ _).mp computed
  obtain ⟨statusEq, afterEq⟩ := Prod.mk.inj (Result.ok_injective computed)
  subst status after
  unfold FnLift.eff at read
  obtain ⟨relative, subtract, read⟩ := (bind_eq_ok _ _ _).mp read
  have diff := UScalar.sub_equiv index state.fi.start
  rw [subtract] at diff
  have indexAt : index.val = relative.val + state.fi.start.val := diff.2.1
  obtain ⟨inside, found⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ read
  have rowAt : rows.val[relative.val]? = some effect := by
    rw [List.getElem?_eq_getElem inside, found]
  let Shape (table : alloc.vec.Vec BeamcCore.Lift.ssa.lift.Eff) :=
    ∀ e, table.val[relative.val]? = some e → FnLift.effect_of state input index = ok (.Ok e)
  let Cursor := alloc.vec.Vec BeamcCore.Lift.ssa.lift.Eff × Usize
  let Inv (cursor : Cursor) := cursor.2.val = cursor.1.val.length + state.fi.start.val ∧ Shape cursor.1
  let Post (out : core.result.Result Unit CompileError × alloc.vec.Vec BeamcCore.Lift.ssa.lift.Eff) :=
    out.1 = .Ok () → Shape out.2
  unfold FnLift.compute_effects_loop at calculate
  refine (BeamcProofs.Opt.Escape.loop_success _ Inv Post ?_ ?_ _ _ ?_ calculate) rfl effect rowAt
  · rintro ⟨past, i⟩ next ⟨location, previous⟩ step
    change i.val = past.val.length + state.fi.start.val at location
    simp only [FnLift.compute_effects_loop.body] at step
    split at step
    · obtain ⟨status, analyzed, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
      | Ok row =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨appended, push, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨advanced, advance, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        have appendedRows := BeamcProofs.Ssa.push_ok _ _ _ push
        have nextIndex := BeamcProofs.Ssa.add1_ok _ _ advance
        refine ⟨?_, ?_⟩
        · change advanced.val = appended.val.length + state.fi.start.val
          rw [appendedRows, List.length_append, nextIndex]
          simp only [List.length_singleton]
          omega
        · intro e found
          change appended.val[relative.val]? = some e at found
          rw [appendedRows] at found
          by_cases old : relative.val < past.val.length
          · rw [List.getElem?_append_left old] at found
            exact previous e found
          · rw [List.getElem?_append_right (Nat.le_of_not_gt old)] at found
            have equal : relative.val = past.val.length := by
              have bound := List.getElem?_eq_some_iff.mp found
              have : relative.val - past.val.length < 1 := bound.1
              omega
            rw [equal, Nat.sub_self] at found
            obtain rfl := (Option.some.inj found).symm
            have currentEq : i = index := UScalar.eq_of_val_eq (by omega)
            subst i
            exact analyzed
    · cases Result.ok_injective step
  · rintro ⟨past, i⟩ out ⟨_, previous⟩ step success
    simp only [FnLift.compute_effects_loop.body] at step
    split at step
    · obtain ⟨status, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
        subst out
        cases success
      | Ok row =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact previous
  · refine ⟨by simp [empty], ?_⟩
    intro e found
    change state.effs.val[relative.val]? = some e at found
    simp [empty] at found


/-- No row of the table `compute_effects` builds from an empty vector is
marked `bif_total`. -/
theorem computed_unmarked {state after : FnLift} {input : LiftInput}
    (empty : state.effs.val = [])
    (computed : FnLift.compute_effects state input = ok (.Ok (), after)) :
    ∀ r ∈ after.effs.val, r.bif_total = false := by
  unfold FnLift.compute_effects at computed
  obtain ⟨⟨status, rows⟩, calculate, computed⟩ := (bind_eq_ok _ _ _).mp computed
  obtain ⟨statusEq, afterEq⟩ := Prod.mk.inj (Result.ok_injective computed)
  subst status after
  let Shape (table : alloc.vec.Vec BeamcCore.Lift.ssa.lift.Eff) := ∀ r ∈ table.val, r.bif_total = false
  let Cursor := alloc.vec.Vec BeamcCore.Lift.ssa.lift.Eff × Usize
  let Inv (cursor : Cursor) := Shape cursor.1
  let Post (out : core.result.Result Unit CompileError × alloc.vec.Vec BeamcCore.Lift.ssa.lift.Eff) :=
    out.1 = .Ok () → Shape out.2
  unfold FnLift.compute_effects_loop at calculate
  refine (BeamcProofs.Opt.Escape.loop_success _ Inv Post ?_ ?_ _ _ ?_ calculate) rfl
  · rintro ⟨past, i⟩ next previous step
    simp only [FnLift.compute_effects_loop.body] at step
    split at step
    · obtain ⟨status, analyzed, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
      | Ok row =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨appended, push, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨advanced, advance, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        intro r member
        change r ∈ appended.val at member
        rw [BeamcProofs.Ssa.push_ok _ _ _ push] at member
        rcases List.mem_append.mp member with old | new
        · exact previous r old
        · obtain rfl := List.mem_singleton.mp new
          have ins := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp (by unfold FnLift.effect_of at analyzed; exact analyzed)
          obtain ⟨instr, atIndex, _⟩ := ins
          exact LiftTotalFields.Worker.effect_of state input i atIndex _ analyzed
    · cases Result.ok_injective step
  · rintro ⟨past, i⟩ out previous step success
    simp only [FnLift.compute_effects_loop.body] at step
    split at step
    · obtain ⟨status, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
        subst out
        cases success
      | Ok row =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact previous
  · intro r member
    change r ∈ state.effs.val at member
    simp [empty] at member

end BeamcProofs.Sim.BeamToSsa.LiftEffectTable
