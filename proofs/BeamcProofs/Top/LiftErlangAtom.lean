import BeamcProofs.Top.LiftAtomMap
import BeamcProofs.Top.LiftAtomSite

/-! # The lifter's `erlang` atom

`lift_prepare` seeds the names `EXTRA_ATOMS` before the module atoms and keeps their ids in `ProgCtx.extra`.
`prepared_erlang`: entry `XA_ERLANG` (0) is the id of the name `erlang`, and the names have no repetition. So
the lifter's comparison of a module atom with that entry is the front end's comparison of its name with
`erlang` (`is_erlang`). `placed_tables` gives both tables at a placed function.
-/

namespace BeamcProofs.Top.LiftErlangAtom

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcProofs.Lift.AtomTable
open BeamcProofs.Lift.AtomSort
open BeamcProofs.Top.LiftAtomMap

set_option maxHeartbeats 1000000

/-! ## The seeds -/

theorem update_val {a a' : Array U32 7#usize} {i : Usize} {x : U32} (h : Array.update a i x = ok a') :
    a'.val = a.val.set i.val x := by
  unfold Array.update at h
  split at h
  · simp at h
  · rw [← Result.ok_injective h]
    first | rfl | simp

/-- `add` returns the position of the name it appends. -/
theorem add_index {col col' : ssa.atoms.AtomCollector} {nm : Str} {i : U32}
    (h : ssa.atoms.AtomCollector.add col nm = ok (i, col')) :
    i.val = col.appearances.val.length % 2 ^ 32 := by
  unfold ssa.atoms.AtomCollector.add at h
  obtain ⟨s, _, h⟩ := (bind_ok_iff _ _ _).mp h
  obtain ⟨v, hv, h⟩ := (bind_ok_iff _ _ _).mp h
  obtain ⟨last, hlast, h⟩ := (bind_ok_iff _ _ _).mp h
  obtain ⟨g, hg, h⟩ := (bind_ok_iff _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, _⟩ := e
  have pushed := vec_push_ok hv
  have len : (alloc.vec.Vec.len v).val = col.appearances.val.length + 1 := by
    rw [alloc.vec.Vec.len_val]
    show v.val.length = _
    rw [pushed]; simp
  obtain ⟨z, run, value⟩ := BeamcProofs.usub_ok (alloc.vec.Vec.len v) 1#usize (by rw [len]; simp)
  rw [run] at hlast
  obtain rfl := Result.ok_injective hlast
  rw [← Result.ok_injective hg, UScalar.cast_val_eq, value, len]
  simp [UScalarTy.numBits]

/-- The seed loop after its first step keeps entry 0 and only appends names. -/
theorem seed_tail : ∀ (fuel : Nat) (col : ssa.atoms.AtomCollector) (i : Usize) (ea ea' : Array U32 7#usize)
    (col' : ssa.atoms.AtomCollector), 7 - i.val = fuel → 1 ≤ i.val →
    ssa.program.seed_atom_names_loop1 col i ea = ok (ea', col') →
    ea'.val[0]? = ea.val[0]? ∧ ∃ ext, col'.appearances.val = col.appearances.val ++ ext := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro col i ea ea' col' hfuel started h
  unfold ssa.program.seed_atom_names_loop1 at h
  rw [loop.eq_1] at h
  obtain ⟨r, hr, h⟩ := (bind_ok_iff _ _ _).mp h
  try dsimp only at hr
  unfold ssa.program.seed_atom_names_loop1.body at hr
  obtain ⟨s, hs, hr⟩ := (bind_ok_iff _ _ _).mp hr
  try dsimp only at hr
  split at hr
  · rename_i inside
    have inside' : i.val < 7 := by
      have lt : i.val < (Slice.len s).val := inside
      have sv : s.val = ea.val := by rw [← Result.ok_injective hs]; first | rfl | simp
      have width : ea.val.length = 7 := by
        have := ea.property
        simpa using this
      rw [Slice.len_val] at lt
      change i.val < s.val.length at lt
      rw [sv, width] at lt
      exact lt
    obtain ⟨⟨g, col1⟩, seeded, hr⟩ := (bind_ok_iff _ _ _).mp hr
    try dsimp only at hr
    obtain ⟨a, updated, hr⟩ := (bind_ok_iff _ _ _).mp hr
    obtain ⟨i3, hi3, hr⟩ := (bind_ok_iff _ _ _).mp hr
    have ni := add_one_val hi3
    have e := Result.ok_injective hr
    subst e
    try dsimp only at h
    unfold ssa.program.seed_extra_atom at seeded
    obtain ⟨an, _, seeded⟩ := (bind_ok_iff _ _ _).mp seeded
    obtain ⟨first, ext, grown⟩ := ih (7 - i3.val) (by omega) col1 i3 a ea' col' rfl (by omega) h
    refine ⟨?_, [beamc_core.strText an.name] ++ ext, by rw [grown, add_appends seeded, List.append_assoc]⟩
    rw [first, update_val updated, List.getElem?_set_ne (by omega)]
  · have e := Result.ok_injective hr
    subst e
    try dsimp only at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨rfl, [], by simp⟩

theorem erlang_bytes : (toStr "erlang").val = beamc_core.utf8Bytes "erlang" := by
  first | rfl | decide +kernel

theorem strText_of_bytes {v : Str} {s : String} (h : v.val = beamc_core.utf8Bytes s) :
    beamc_core.strText v = s := by
  unfold beamc_core.strText
  rw [h, bytesOf_utf8Bytes]
  unfold String.fromUTF8?
  rw [dite_cond_eq_true (eq_true s.isValidUTF8)]
  cases s
  rfl

/-- The first extra atom is spelled `erlang`. -/
theorem first_extra : Std.bind (Array.index_usize ssa.program.EXTRA_ATOMS 0#usize) (fun an => ok an.name) =
    ok (toStr "erlang") := by
  first
    | (unfold ssa.program.EXTRA_ATOMS; with_unfolding_all rfl)
    | simp [ssa.program.EXTRA_ATOMS, Array.index_usize, Array.make]

/-- **Entry 0 of the seeds is the position of `erlang`.** -/
theorem seeds_erlang {col col' : ssa.atoms.AtomCollector} {ea : Array U32 7#usize}
    (h : ssa.program.seed_atom_names col = ok (ea, col')) (small : col'.appearances.val.length < 2 ^ 32) :
    ∃ g : U32, ea.val[0]? = some g ∧ col'.appearances.val[g.val]? = some "erlang" := by
  unfold ssa.program.seed_atom_names at h
  obtain ⟨start, _, h⟩ := (bind_ok_iff _ _ _).mp h
  try dsimp only at h
  unfold ssa.program.seed_atom_names_loop1 at h
  rw [loop.eq_1] at h
  obtain ⟨r, hr, h⟩ := (bind_ok_iff _ _ _).mp h
  try dsimp only at hr
  unfold ssa.program.seed_atom_names_loop1.body at hr
  obtain ⟨s, hs, hr⟩ := (bind_ok_iff _ _ _).mp hr
  try dsimp only at hr
  have width : s.val.length = 7 := by
    rw [← Result.ok_injective hs]
    simp [Array.to_slice, Array.repeat]
  split at hr
  · obtain ⟨⟨g, col1⟩, seeded, hr⟩ := (bind_ok_iff _ _ _).mp hr
    try dsimp only at hr
    obtain ⟨a, updated, hr⟩ := (bind_ok_iff _ _ _).mp hr
    obtain ⟨i3, hi3, hr⟩ := (bind_ok_iff _ _ _).mp hr
    have ni := add_one_val hi3
    have e := Result.ok_injective hr
    subst e
    try dsimp only at h
    unfold ssa.program.seed_extra_atom at seeded
    obtain ⟨an, atFirst, seeded⟩ := (bind_ok_iff _ _ _).mp seeded
    have spelled : an.name = toStr "erlang" := by
      have named := first_extra
      rw [atFirst, bind_ok] at named
      exact Result.ok_injective named
    obtain ⟨kept, ext, grown⟩ := seed_tail _ col1 i3 a ea col' rfl (by rw [ni]; simp) h
    have appended := add_appends seeded
    have position := add_index seeded
    rw [spelled, strText_of_bytes erlang_bytes] at appended
    have len : col'.appearances.val.length = start.appearances.val.length + 1 + ext.length := by
      rw [grown, appended]; simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
    have gIs : g.val = start.appearances.val.length := by rw [position]; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨g, ?_, ?_⟩
    · rw [kept, update_val updated]
      have wide : (Array.repeat 7#usize 0#u32).val.length = 7 := (Array.repeat 7#usize 0#u32).property
      exact List.getElem?_set_self (i := (0#usize : Usize).val) (by rw [wide]; decide)
    · rw [grown, appended, gIs, List.append_assoc, List.getElem?_append_right (le_refl _)]
      simp
  · rename_i outside
    exfalso
    apply outside
    show (0#usize).val < (Slice.len s).val
    rw [Slice.len_val]
    change 0 < s.val.length
    omega

/-! ## The ids -/

/-- The id loop reads entry `k` of the seeds into entry `k` of `extra`, from `i` on. -/
theorem extra_tail (extra_app : Array U32 7#usize) (atoms : ssa.atoms.AtomTable) :
    ∀ (fuel : Nat) (extra extra' : Array U32 7#usize) (i : Usize) (atoms' : ssa.atoms.AtomTable),
      7 - i.val = fuel → 1 ≤ i.val →
      ssa.program.lift_prepare_with_on_load_loop0 extra_app atoms extra i = ok (atoms', extra') →
      extra'.val[0]? = extra.val[0]? := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro extra extra' i atoms' hfuel started h
  unfold ssa.program.lift_prepare_with_on_load_loop0 at h
  rw [loop.eq_1] at h
  obtain ⟨r, hr, h⟩ := (bind_ok_iff _ _ _).mp h
  try dsimp only at hr
  unfold ssa.program.lift_prepare_with_on_load_loop0.body at hr
  by_cases hin : i < 7#usize
  · have hin' : i.val < 7 := hin
    simp only [hin, ↓reduceIte] at hr
    obtain ⟨_, _, hr⟩ := (bind_ok_iff _ _ _).mp hr
    obtain ⟨_, _, hr⟩ := (bind_ok_iff _ _ _).mp hr
    obtain ⟨_, _, hr⟩ := (bind_ok_iff _ _ _).mp hr
    obtain ⟨a, updated, hr⟩ := (bind_ok_iff _ _ _).mp hr
    obtain ⟨i4, hi4, hr⟩ := (bind_ok_iff _ _ _).mp hr
    have ni := add_one_val hi4
    have e := Result.ok_injective hr
    subst e
    try dsimp only at h
    rw [ih (7 - i4.val) (by omega) a extra' i4 atoms' rfl (by omega) h, update_val updated,
      List.getElem?_set_ne (by omega)]
  · simp only [hin, ↓reduceIte] at hr
    have e := Result.ok_injective hr
    subst e
    try dsimp only at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    rw [e.2]

/-- Entry 0 of `extra` is the id of the appearance that entry 0 of the seeds names. -/
theorem extra_first {extra_app extra extra' : Array U32 7#usize} {atoms atoms' : ssa.atoms.AtomTable} {g : U32}
    (width : extra.val.length = 7) (seed : extra_app.val[0]? = some g)
    (h : ssa.program.lift_prepare_with_on_load_loop0 extra_app atoms extra 0#usize = ok (atoms', extra')) :
    ∃ id, atoms.appearance_ids.val[g.val]? = some id ∧ extra'.val[0]? = some id := by
  unfold ssa.program.lift_prepare_with_on_load_loop0 at h
  rw [loop.eq_1] at h
  obtain ⟨r, hr, h⟩ := (bind_ok_iff _ _ _).mp h
  try dsimp only at hr
  unfold ssa.program.lift_prepare_with_on_load_loop0.body at hr
  have hin : (0#usize : Usize) < 7#usize := by decide
  simp only [hin, ↓reduceIte] at hr
  obtain ⟨g', atSeed, hr⟩ := (bind_ok_iff _ _ _).mp hr
  obtain ⟨k, hk, hr⟩ := (bind_ok_iff _ _ _).mp hr
  obtain ⟨id, atId, hr⟩ := (bind_ok_iff _ _ _).mp hr
  obtain ⟨a, updated, hr⟩ := (bind_ok_iff _ _ _).mp hr
  obtain ⟨i4, hi4, hr⟩ := (bind_ok_iff _ _ _).mp hr
  have ni := add_one_val hi4
  have e := Result.ok_injective hr
  subst e
  try dsimp only at h
  have same : g' = g := by
    unfold Array.index_usize at atSeed
    have e : extra_app[(0#usize : Usize)]? = extra_app.val[0]? := rfl
    split at atSeed
    · simp at atSeed
    · rename_i x found
      have found' : extra_app.val[0]? = some x := by first | exact found | (rw [← e]; exact found)
      rw [seed] at found'
      exact (Result.ok_injective atSeed).symm.trans (Option.some.inj found').symm
  subst same
  obtain ⟨inside, rfl⟩ := vec_index_ok atId
  have kv : k.val = g'.val := by
    rw [← Result.ok_injective hk]
    simp
  refine ⟨_, by rw [← kv]; exact List.getElem?_eq_getElem inside, ?_⟩
  rw [extra_tail extra_app atoms _ a extra' i4 atoms' rfl (by rw [ni]; simp) h, update_val updated]
  exact List.getElem?_set_self (i := (0#usize : Usize).val) (by rw [width]; decide)

/-- `collect_input_modules` only appends. -/
theorem collect_input_grows {prog : beam.BeamProgram} {col col' : ssa.atoms.AtomCollector} {y}
    (h : ssa.program.collect_input_modules prog col = ok (.Ok y, col')) :
    ∃ ext, col'.appearances.val = col.appearances.val ++ ext := by
  obtain ⟨run, _⟩ := collect_input_modules_ok h
  unfold ssa.program.collect_modules at run
  exact (collect_loop_bases prog.modules _ (by rw [alloc.vec.Vec.len_val]) _ col
    (alloc.vec.Vec.with_capacity U32 (alloc.vec.Vec.len prog.modules)) _ 0#usize y col' rfl (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) (fun k hk hkm => by simp at hkm) run).1

set_option maxHeartbeats 2000000 in
/-- **The prepared `erlang` atom**: entry `XA_ERLANG` of `extra` is the id of the name `erlang`, and the names
have no repetition. -/
theorem prepared_erlang {prog : beam.BeamProgram} {plan : ssa.program.LiftPlan}
    (prepares : ssa.program.lift_prepare prog = ok (.Ok plan)) :
    plan.ctx.atoms.names.val.Nodup ∧
      ∃ id : U32, plan.ctx.extra.val[0]? = some id ∧ plan.ctx.atoms.names.val[id.val]? = some "erlang" := by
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
    have first : atoms1.names.val.Nodup ∧
        ∃ id : U32, extra1.val[0]? = some id ∧ atoms1.names.val[id.val]? = some "erlang" := by
      have len1 : col2.appearances.val.length = col1.appearances.val.length + ext.length := by rw [grown]; simp
      obtain ⟨g, atSeed, spelled⟩ := seeds_erlang seeded (by omega)
      have inside := (List.getElem?_eq_some_iff.mp spelled).1
      obtain ⟨id, atId, atExtra⟩ := extra_first (by simp [Array.repeat]) atSeed hloop
      obtain ⟨nodup, _, ids⟩ := finish_ids small hfin
      obtain ⟨id', atId', named⟩ := ids g.val (by omega)
      rw [atId] at atId'
      obtain rfl := Option.some.inj atId'
      rw [a1]
      exact ⟨nodup, id, atExtra, by rw [named, grown, List.getElem?_append_left inside]; exact spelled⟩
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
                 exact first)
            | obtain ⟨_, _, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared)

/-- **The lifter's test for the module `erlang` is the test of the name.** -/
theorem is_erlang {names : List String} (nodup : names.Nodup) {id m : U32}
    (erlang : names[id.val]? = some "erlang") {text : String} (named : names[m.val]? = some text) :
    m = id ↔ text = "erlang" := by
  constructor
  · rintro rfl
    exact Option.some.inj (named.symm.trans erlang)
  · rintro rfl
    have inside := (List.getElem?_eq_some_iff.mp named).1
    exact UScalar.eq_of_val_eq ((List.getElem?_inj inside nodup).mp (named.trans erlang.symm))

end BeamcProofs.Top.LiftErlangAtom

namespace BeamcProofs.Top.LiftErlangAtom

open Aeneas Aeneas.Std Result beamc_core
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Spec.FullMachine (Frame)
open BeamcProofs.Spec
open BeamcProofs.Sim.BeamToSsa

/-- **The atom tables of a placed function.** The lifter reads the linkage's names, without repetition, and its
`erlang` entry names `erlang`. -/
theorem placed_tables {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram}
    [LiftMixed.ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program}
    {folded : LiftGuard.SourceProgram} {s t : Frame}
    (setting : Setting runtime core real lifted folded) (site : LiftMixed.FramePlacement core s t) :
    site.context.link.names = site.lifted.input.atoms.val ∧ site.lifted.input.atoms.val.Nodup ∧
      ∃ id : U32, site.lifted.input.extra.val[0]? = some id ∧
        site.lifted.input.atoms.val[id.val]? = some "erlang" := by
  obtain ⟨plan, prepared, atoms, extra, -, -⟩ := site.lifted.pool _ setting.prog
  have samePlan : plan = real.plan := by
    have h := prepared.symm.trans real.prepares
    have e := Result.ok_injective h
    injection e
  subst samePlan
  obtain ⟨j, -, ctxOf⟩ := site.contextOrigin _ setting.prog
  obtain ⟨contextLink, -⟩ := BeamcProofs.Top.LiftAtomSite.moduleContext_fields ctxOf
  obtain ⟨planT, preparedT, _, _, atomTable, _⟩ := LiftProgram.lift_program_tables real.lifts
  have samePlanT : planT = real.plan := by
    rw [real.prepares] at preparedT
    have e := Result.ok_injective preparedT
    injection e with e
    exact e.symm
  subst samePlanT
  have names : site.context.link.names = site.lifted.input.atoms.val := by
    rw [contextLink, atoms, BeamcProofs.Ssa.deref_val]
    show real.link.names = _
    rw [real.linkNames, atomTable]
  refine ⟨names, ?_⟩
  rw [atoms, extra, BeamcProofs.Ssa.deref_val]
  exact prepared_erlang real.prepares

end BeamcProofs.Top.LiftErlangAtom
