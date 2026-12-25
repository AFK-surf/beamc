import BeamcProofs.Top.LiftErlangAtom

/-! # The lifter's `!` atom

`placed_send`: at a placed function, entry `XA_SEND` (1) of the lifter's `extra` is the id of the name `!`, as entry
`XA_ERLANG` (0) is that of `erlang` (`LiftErlangAtom.placed_tables`). So the builtin call that the lifter emits for a
`send` under a handler is a call of `erlang:'!'/2` by name.
-/

namespace BeamcProofs.Top.LiftSendAtom

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcProofs.Lift.AtomTable
open BeamcProofs.Lift.AtomSort
open BeamcProofs.Top.LiftAtomMap
open BeamcProofs.Top.LiftErlangAtom (update_val add_index strText_of_bytes collect_input_grows)

set_option maxHeartbeats 1000000

/-! ## The seeds -/

/-- One step of the seed loop. -/
theorem seed_step {col : ssa.atoms.AtomCollector} {i : Usize} {ea ea' : Array U32 7#usize}
    {col' : ssa.atoms.AtomCollector} (inside : i.val < 7)
    (h : ssa.program.seed_atom_names_loop1 col i ea = ok (ea', col')) :
    ∃ an g col1 a, ∃ j : Usize, Array.index_usize ssa.program.EXTRA_ATOMS i = ok an ∧
      ssa.atoms.AtomCollector.add col an.name = ok (g, col1) ∧ Array.update ea i g = ok a ∧ j.val = i.val + 1 ∧
      ssa.program.seed_atom_names_loop1 col1 j a = ok (ea', col') := by
  unfold ssa.program.seed_atom_names_loop1 at h
  rw [loop.eq_1] at h
  obtain ⟨r, hr, h⟩ := (bind_ok_iff _ _ _).mp h
  dsimp only at hr
  unfold ssa.program.seed_atom_names_loop1.body at hr
  obtain ⟨s, hs, hr⟩ := (bind_ok_iff _ _ _).mp hr
  dsimp only at hr
  have width : s.val.length = 7 := by
    have sv : s.val = ea.val := by rw [← Result.ok_injective hs]; simp
    rw [sv]
    simp
  split at hr
  · obtain ⟨⟨g, col1⟩, seeded, hr⟩ := (bind_ok_iff _ _ _).mp hr
    obtain ⟨a, updated, hr⟩ := (bind_ok_iff _ _ _).mp hr
    obtain ⟨j, hj, hr⟩ := (bind_ok_iff _ _ _).mp hr
    have next := add_one_val hj
    have e := Result.ok_injective hr
    subst e
    dsimp only at h
    unfold ssa.program.seed_extra_atom at seeded
    obtain ⟨an, atSeed, seeded⟩ := (bind_ok_iff _ _ _).mp seeded
    exact ⟨an, g, col1, a, j, atSeed, seeded, updated, next, h⟩
  · rename_i outside
    exfalso
    apply outside
    show i.val < (Slice.len s).val
    rw [Slice.len_val]
    change i.val < s.val.length
    omega

/-- The seed loop keeps the entries behind it and only appends names. -/
theorem seed_kept (k : Nat) : ∀ (fuel : Nat) (col : ssa.atoms.AtomCollector) (i : Usize)
    (ea ea' : Array U32 7#usize) (col' : ssa.atoms.AtomCollector), 7 - i.val = fuel → k < i.val →
    ssa.program.seed_atom_names_loop1 col i ea = ok (ea', col') →
    ea'.val[k]? = ea.val[k]? ∧ ∃ ext, col'.appearances.val = col.appearances.val ++ ext := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro col i ea ea' col' hfuel started h
  by_cases inside : i.val < 7
  · obtain ⟨an, g, col1, a, j, _, seeded, updated, next, h⟩ := seed_step inside h
    obtain ⟨first, ext, grown⟩ := ih (7 - j.val) (by omega) col1 j a ea' col' rfl (by omega) h
    refine ⟨?_, [beamc_core.strText an.name] ++ ext, by rw [grown, add_appends seeded, List.append_assoc]⟩
    rw [first, update_val updated, List.getElem?_set_ne (by omega)]
  · unfold ssa.program.seed_atom_names_loop1 at h
    rw [loop.eq_1] at h
    obtain ⟨r, hr, h⟩ := (bind_ok_iff _ _ _).mp h
    dsimp only at hr
    unfold ssa.program.seed_atom_names_loop1.body at hr
    obtain ⟨s, hs, hr⟩ := (bind_ok_iff _ _ _).mp hr
    dsimp only at hr
    have width : s.val.length = 7 := by
      have sv : s.val = ea.val := by rw [← Result.ok_injective hs]; simp
      rw [sv]
      simp
    split at hr
    · rename_i more
      exfalso
      have lt : i.val < (Slice.len s).val := more
      rw [Slice.len_val] at lt
      change i.val < s.val.length at lt
      omega
    · have e := Result.ok_injective hr
      subst e
      dsimp only at h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨rfl, [], by simp⟩

theorem send_bytes : (toStr "!").val = beamc_core.utf8Bytes "!" := by
  decide +kernel

/-- The second extra atom is spelled `!`. -/
theorem second_extra : Std.bind (Array.index_usize ssa.program.EXTRA_ATOMS 1#usize) (fun an => ok an.name) =
    ok (toStr "!") := by
  simp [ssa.program.EXTRA_ATOMS, Array.index_usize, Array.make]

/-- **Entry 1 of the seeds is the position of `!`.** -/
theorem seeds_send {col col' : ssa.atoms.AtomCollector} {ea : Array U32 7#usize}
    (h : ssa.program.seed_atom_names col = ok (ea, col')) (small : col'.appearances.val.length < 2 ^ 32) :
    ∃ g : U32, ea.val[1]? = some g ∧ col'.appearances.val[g.val]? = some "!" := by
  unfold ssa.program.seed_atom_names at h
  obtain ⟨start, _, h⟩ := (bind_ok_iff _ _ _).mp h
  dsimp only at h
  obtain ⟨_, g0, col0, a0, i1, _, _, _, one, h⟩ := seed_step (by decide) h
  have i1Is : i1 = 1#usize := UScalar.eq_of_val_eq (by rw [one]; rfl)
  subst i1Is
  obtain ⟨an, g, col1, a, j, atSecond, seeded, updated, next, h⟩ := seed_step (by decide) h
  have spelled : an.name = toStr "!" := by
    have named := second_extra
    rw [atSecond, bind_ok] at named
    exact Result.ok_injective named
  obtain ⟨kept, ext, grown⟩ := seed_kept 1 _ col1 j a ea col' rfl (by rw [next]; decide) h
  have appended := add_appends seeded
  have position := add_index seeded
  rw [spelled, strText_of_bytes send_bytes] at appended
  have len : col'.appearances.val.length = col0.appearances.val.length + 1 + ext.length := by
    rw [grown, appended]; simp only [List.length_append, List.length_cons, List.length_nil]
  have gIs : g.val = col0.appearances.val.length := by rw [position]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨g, ?_, ?_⟩
  · rw [kept, update_val updated]
    have wide : a0.val.length = 7 := a0.property
    exact List.getElem?_set_self (i := (1#usize : Usize).val) (by rw [wide]; decide)
  · rw [grown, appended, gIs, List.append_assoc, List.getElem?_append_right (le_refl _)]
    simp

/-! ## The ids -/

/-- One step of the id loop. -/
theorem extra_step {extra_app extra extra' : Array U32 7#usize} {atoms atoms' : ssa.atoms.AtomTable} {i : Usize}
    (inside : i.val < 7)
    (h : ssa.program.lift_prepare_with_on_load_loop0 extra_app atoms extra i = ok (atoms', extra')) :
    ∃ g id a, ∃ j : Usize, extra_app.val[i.val]? = some g ∧ atoms.appearance_ids.val[g.val]? = some id ∧
      Array.update extra i id = ok a ∧ j.val = i.val + 1 ∧
      ssa.program.lift_prepare_with_on_load_loop0 extra_app atoms a j = ok (atoms', extra') := by
  unfold ssa.program.lift_prepare_with_on_load_loop0 at h
  rw [loop.eq_1] at h
  obtain ⟨r, hr, h⟩ := (bind_ok_iff _ _ _).mp h
  dsimp only at hr
  unfold ssa.program.lift_prepare_with_on_load_loop0.body at hr
  have hin : i < 7#usize := inside
  simp only [hin, ↓reduceIte] at hr
  obtain ⟨g, atSeed, hr⟩ := (bind_ok_iff _ _ _).mp hr
  obtain ⟨k, hk, hr⟩ := (bind_ok_iff _ _ _).mp hr
  obtain ⟨id, atId, hr⟩ := (bind_ok_iff _ _ _).mp hr
  obtain ⟨a, updated, hr⟩ := (bind_ok_iff _ _ _).mp hr
  obtain ⟨j, hj, hr⟩ := (bind_ok_iff _ _ _).mp hr
  have next := add_one_val hj
  have e := Result.ok_injective hr
  subst e
  dsimp only at h
  have seed : extra_app.val[i.val]? = some g := by
    unfold Array.index_usize at atSeed
    split at atSeed
    · simp at atSeed
    · rename_i x found
      have found' : extra_app.val[i.val]? = some x := found
      rw [found', Result.ok_injective atSeed]
  obtain ⟨within, rfl⟩ := vec_index_ok atId
  have kv : k.val = g.val := by
    rw [← Result.ok_injective hk]
    simp
  exact ⟨g, _, a, j, seed, by rw [← kv]; exact List.getElem?_eq_getElem within, updated, next, h⟩

/-- The id loop keeps the entries behind it. -/
theorem extra_kept (k : Nat) (extra_app : Array U32 7#usize) (atoms : ssa.atoms.AtomTable) :
    ∀ (fuel : Nat) (extra extra' : Array U32 7#usize) (i : Usize) (atoms' : ssa.atoms.AtomTable),
      7 - i.val = fuel → k < i.val →
      ssa.program.lift_prepare_with_on_load_loop0 extra_app atoms extra i = ok (atoms', extra') →
      extra'.val[k]? = extra.val[k]? := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro extra extra' i atoms' hfuel started h
  by_cases inside : i.val < 7
  · obtain ⟨g, id, a, j, _, _, updated, next, h⟩ := extra_step inside h
    rw [ih (7 - j.val) (by omega) a extra' j atoms' rfl (by omega) h, update_val updated,
      List.getElem?_set_ne (by omega)]
  · unfold ssa.program.lift_prepare_with_on_load_loop0 at h
    rw [loop.eq_1] at h
    obtain ⟨r, hr, h⟩ := (bind_ok_iff _ _ _).mp h
    dsimp only at hr
    unfold ssa.program.lift_prepare_with_on_load_loop0.body at hr
    have hin : ¬ i < 7#usize := inside
    simp only [hin, ↓reduceIte] at hr
    have e := Result.ok_injective hr
    subst e
    dsimp only at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    rw [e.2]

/-- Entry 1 of `extra` is the id of the appearance that entry 1 of the seeds names. -/
theorem extra_second {extra_app extra extra' : Array U32 7#usize} {atoms atoms' : ssa.atoms.AtomTable} {g : U32}
    (seed : extra_app.val[1]? = some g)
    (h : ssa.program.lift_prepare_with_on_load_loop0 extra_app atoms extra 0#usize = ok (atoms', extra')) :
    ∃ id, atoms.appearance_ids.val[g.val]? = some id ∧ extra'.val[1]? = some id := by
  obtain ⟨_, _, a0, i1, _, _, _, one, h⟩ := extra_step (by decide) h
  have i1Is : i1 = 1#usize := UScalar.eq_of_val_eq (by rw [one]; rfl)
  subst i1Is
  obtain ⟨g', id, a, j, atSeed, atId, updated, next, h⟩ := extra_step (by decide) h
  have atSeed : extra_app.val[1]? = some g' := atSeed
  obtain rfl := Option.some.inj (atSeed.symm.trans seed)
  refine ⟨id, atId, ?_⟩
  rw [extra_kept 1 extra_app atoms _ a extra' j atoms' rfl (by rw [next]; decide) h, update_val updated]
  have wide : a0.val.length = 7 := a0.property
  exact List.getElem?_set_self (i := (1#usize : Usize).val) (by rw [wide]; decide)

set_option maxHeartbeats 2000000 in
/-- **The prepared `!` atom**: entry `XA_SEND` of `extra` is the id of the name `!`. -/
theorem prepared_send {prog : beam.BeamProgram} {plan : ssa.program.LiftPlan}
    (prepares : ssa.program.lift_prepare prog = ok (.Ok plan)) :
    ∃ id : U32, plan.ctx.extra.val[1]? = some id ∧ plan.ctx.atoms.names.val[id.val]? = some "!" := by
  have prepared := prepares
  unfold ssa.program.lift_prepare ssa.program.lift_prepare_with_on_load at prepared
  simp only [lift, bind_ok] at prepared
  obtain ⟨_, _, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
  obtain ⟨⟨seeds, col1⟩, seeded, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
  obtain ⟨⟨collected, col2⟩, hcoll, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
  cases collected with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
  | Ok result =>
    obtain ⟨bases, decoded⟩ := result
    have small := (collect_input_bases hcoll).1
    obtain ⟨ext, grown⟩ := collect_input_grows hcoll
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue (bases, decoded))) _ = _ at prepared
    rw [bind_ok] at prepared
    obtain ⟨atoms, hfin, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
    obtain ⟨⟨atoms1, extra1⟩, hloop, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
    have a1 := prepare_loop0_atoms _ atoms _ _ 0#usize atoms1 extra1 rfl hloop
    have second : ∃ id : U32, extra1.val[1]? = some id ∧ atoms1.names.val[id.val]? = some "!" := by
      have len1 : col2.appearances.val.length = col1.appearances.val.length + ext.length := by rw [grown]; simp
      obtain ⟨g, atSeed, spelled⟩ := seeds_send seeded (by omega)
      have inside := (List.getElem?_eq_some_iff.mp spelled).1
      obtain ⟨id, atId, atExtra⟩ := extra_second atSeed hloop
      obtain ⟨_, _, ids⟩ := finish_ids small hfin
      obtain ⟨id', atId', named⟩ := ids g.val (by omega)
      rw [atId] at atId'
      obtain rfl := Option.some.inj atId'
      rw [a1]
      exact ⟨id, atExtra, by rw [named, grown, List.getElem?_append_left inside]; exact spelled⟩
    clear hloop hfin
    obtain ⟨⟨built, tab⟩, _, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
    cases built with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
    | Ok result =>
      obtain ⟨mods, modKeys⟩ := result
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue (mods, modKeys))) _ = _ at prepared
      rw [bind_ok] at prepared
      obtain ⟨_, _, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
      obtain ⟨unique, _, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
      cases unique with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
      | Ok checked =>
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue checked)) _ = _ at prepared
        rw [bind_ok] at prepared
        obtain ⟨_, _, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
        obtain ⟨_, _, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
        obtain ⟨_, _, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
        split at prepared
        all_goals
          repeat (first
            | (obtain ⟨⟨resolved, changed, _⟩, _, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
               cases resolved with
               | Err _ =>
                 simp [core.result.Result.Insts.CoreOpsTry.branch,
                   core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
               | Ok records =>
                 change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue records)) _ = _ at prepared
                 rw [bind_ok] at prepared
                 simp at prepared
                 subst plan
                 exact second)
            | obtain ⟨_, _, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared)

end BeamcProofs.Top.LiftSendAtom

namespace BeamcProofs.Top.LiftSendAtom

open Aeneas Aeneas.Std Result beamc_core
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Spec.FullMachine (Frame)
open BeamcProofs.Spec
open BeamcProofs.Sim.BeamToSsa

/-- **The two atoms of the lifter's builtin send**, at a placed function: they name `erlang` and `!` in the
program's atom table. -/
theorem placed_send {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram}
    [LiftMixed.ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program}
    {folded : LiftGuard.SourceProgram} {s t : Frame}
    (setting : Setting runtime core real lifted folded) (site : LiftMixed.FramePlacement core s t) :
    ∃ m f : U32, site.lifted.input.extra.val[0]? = some m ∧ site.lifted.input.extra.val[1]? = some f ∧
      core.atom_table.val[m.val]? = some "erlang" ∧ core.atom_table.val[f.val]? = some "!" := by
  obtain ⟨plan, prepared, atoms, extra, -, -⟩ := site.lifted.pool _ setting.prog
  have samePlan : plan = real.plan := by
    have h := prepared.symm.trans real.prepares
    have e := Result.ok_injective h
    injection e
  subst samePlan
  obtain ⟨planT, preparedT, _, _, atomTable, _⟩ := LiftProgram.lift_program_tables real.lifts
  have samePlanT : planT = real.plan := by
    rw [real.prepares] at preparedT
    have e := Result.ok_injective preparedT
    injection e with e
    exact e.symm
  subst samePlanT
  obtain ⟨-, m, atM, named⟩ := LiftErlangAtom.prepared_erlang real.prepares
  obtain ⟨f, atF, sent⟩ := prepared_send real.prepares
  rw [extra, atomTable]
  exact ⟨m, f, atM, atF, named, sent⟩

end BeamcProofs.Top.LiftSendAtom
