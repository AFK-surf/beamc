import BeamcProofs.Top.LiftAtomMap
import BeamcProofs.Top.LiftAtomSite

/-! # The lifter's extra atoms

`lift_prepare` seeds the names `EXTRA_ATOMS` before the module atoms and keeps their ids in `ProgCtx.extra`.
`prepared_extra`: entry `k` is the id of the name of the extra atom `k`, and the names have no repetition. The
entries used here are `XA_ERLANG` (0, `erlang`) and `XA_TRY_CLAUSE` (2, `try_clause`). So the lifter's comparison of a
module atom with the first is the front end's comparison of its name with `erlang` (`is_erlang`), and the second is the
runtime's atom (`placed_try_clause`). `placed_tables` gives both tables at a placed function.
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

/-- `spelling` is the spelling of the extra atom `k`. -/
def ExtraSpelled (k : Nat) (spelling : String) : Prop :=
  ∀ (i : Usize) an, i.val = k → Array.index_usize ssa.program.EXTRA_ATOMS i = ok an →
    beamc_core.strText an.name = spelling

/-- **The seed loop from `i` on**: it only appends names, keeps the entries below `i`, and leaves at every later entry
`k` the position of the extra atom `k`. -/
theorem seed_entry {k : Nat} {spelling : String} (inside : k < 7) (spelled : ExtraSpelled k spelling) :
    ∀ (fuel : Nat) (col : ssa.atoms.AtomCollector) (i : Usize) (ea ea' : Array U32 7#usize)
    (col' : ssa.atoms.AtomCollector), 7 - i.val = fuel →
    ssa.program.seed_atom_names_loop1 col i ea = ok (ea', col') →
    (∃ ext, col'.appearances.val = col.appearances.val ++ ext) ∧
      (k < i.val → ea'.val[k]? = ea.val[k]?) ∧
      (i.val ≤ k → col'.appearances.val.length < 2 ^ 32 →
        ∃ g : U32, ea'.val[k]? = some g ∧ col'.appearances.val[g.val]? = some spelling) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro col i ea ea' col' hfuel h
  have width : ea.val.length = 7 := by
    have := ea.property
    simpa using this
  unfold ssa.program.seed_atom_names_loop1 at h
  rw [loop.eq_1] at h
  obtain ⟨r, hr, h⟩ := (bind_ok_iff _ _ _).mp h
  try dsimp only at hr
  unfold ssa.program.seed_atom_names_loop1.body at hr
  obtain ⟨s, hs, hr⟩ := (bind_ok_iff _ _ _).mp hr
  try dsimp only at hr
  have sv : s.val = ea.val := by rw [← Result.ok_injective hs]; first | rfl | simp
  split at hr
  · rename_i more
    have more' : i.val < 7 := by
      have lt : i.val < (Slice.len s).val := more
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
    obtain ⟨an, atSeed, seeded⟩ := (bind_ok_iff _ _ _).mp seeded
    obtain ⟨⟨ext, grown⟩, below, later⟩ := ih (7 - i3.val) (by omega) col1 i3 a ea' col' rfl h
    have appended := add_appends seeded
    refine ⟨⟨[beamc_core.strText an.name] ++ ext, by rw [grown, appended, List.append_assoc]⟩, ?_, ?_⟩
    · intro kept
      rw [below (by omega), update_val updated, List.getElem?_set_ne (by omega)]
    · intro reaches small
      by_cases same : i.val = k
      · have named := spelled i an same atSeed
        rw [named] at appended
        have len : col'.appearances.val.length = col.appearances.val.length + 1 + ext.length := by
          rw [grown, appended]; simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
        have gIs : g.val = col.appearances.val.length := by
          rw [add_index seeded]; exact Nat.mod_eq_of_lt (by omega)
        refine ⟨g, ?_, ?_⟩
        · rw [below (by omega), update_val updated, same]
          exact List.getElem?_set_self (by rw [width]; exact inside)
        · rw [grown, appended, gIs, List.append_assoc, List.getElem?_append_right (le_refl _)]
          simp
      · exact later (by omega) small
  · rename_i outside
    have past : 7 ≤ i.val := by
      by_contra short
      apply outside
      show i.val < (Slice.len s).val
      rw [Slice.len_val]
      change i.val < s.val.length
      rw [sv, width]
      omega
    have e := Result.ok_injective hr
    subst e
    try dsimp only at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨⟨[], by simp⟩, fun _ => rfl, fun reaches _ => by omega⟩

theorem erlang_bytes : (toStr "erlang").val = beamc_core.utf8Bytes "erlang" := by
  first | rfl | decide +kernel

theorem try_clause_bytes : (toStr "try_clause").val = beamc_core.utf8Bytes "try_clause" := by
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

/-- The third extra atom is spelled `try_clause`. -/
theorem third_extra : Std.bind (Array.index_usize ssa.program.EXTRA_ATOMS 2#usize) (fun an => ok an.name) =
    ok (toStr "try_clause") := by
  first
    | (unfold ssa.program.EXTRA_ATOMS; with_unfolding_all rfl)
    | simp [ssa.program.EXTRA_ATOMS, Array.index_usize, Array.make]

theorem erlang_spelled : ExtraSpelled 0 "erlang" := by
  intro i an at' found
  obtain rfl : i = 0#usize := UScalar.eq_of_val_eq (by rw [at']; rfl)
  have named := first_extra
  rw [found, bind_ok] at named
  rw [Result.ok_injective named]
  exact strText_of_bytes erlang_bytes

theorem try_clause_spelled : ExtraSpelled 2 "try_clause" := by
  intro i an at' found
  obtain rfl : i = 2#usize := UScalar.eq_of_val_eq (by rw [at']; rfl)
  have named := third_extra
  rw [found, bind_ok] at named
  rw [Result.ok_injective named]
  exact strText_of_bytes try_clause_bytes

/-- **Entry `k` of the seeds is the position of the extra atom `k`.** -/
theorem seeds_entry {k : Nat} {spelling : String} (inside : k < 7) (spelled : ExtraSpelled k spelling)
    {col col' : ssa.atoms.AtomCollector} {ea : Array U32 7#usize}
    (h : ssa.program.seed_atom_names col = ok (ea, col')) (small : col'.appearances.val.length < 2 ^ 32) :
    ∃ g : U32, ea.val[k]? = some g ∧ col'.appearances.val[g.val]? = some spelling := by
  unfold ssa.program.seed_atom_names at h
  obtain ⟨start, _, h⟩ := (bind_ok_iff _ _ _).mp h
  try dsimp only at h
  exact (seed_entry inside spelled _ start 0#usize _ ea col' rfl h).2.2 (by simp) small

/-! ## The ids -/

/-- **The id loop from `i` on**: it keeps the entries of `extra` below `i`, and leaves at every later entry `k` the id
of the appearance that entry `k` of the seeds names. -/
theorem extra_entry {k : Nat} (inside : k < 7) (extra_app : Array U32 7#usize) (atoms : ssa.atoms.AtomTable) :
    ∀ (fuel : Nat) (extra extra' : Array U32 7#usize) (i : Usize) (atoms' : ssa.atoms.AtomTable),
      7 - i.val = fuel →
      ssa.program.lift_prepare_with_on_load_loop0 extra_app atoms extra i = ok (atoms', extra') →
      (k < i.val → extra'.val[k]? = extra.val[k]?) ∧
        (i.val ≤ k → ∀ g : U32, extra_app.val[k]? = some g →
          ∃ id, atoms.appearance_ids.val[g.val]? = some id ∧ extra'.val[k]? = some id) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro extra extra' i atoms' hfuel h
  have width : extra.val.length = 7 := by
    have := extra.property
    simpa using this
  unfold ssa.program.lift_prepare_with_on_load_loop0 at h
  rw [loop.eq_1] at h
  obtain ⟨r, hr, h⟩ := (bind_ok_iff _ _ _).mp h
  try dsimp only at hr
  unfold ssa.program.lift_prepare_with_on_load_loop0.body at hr
  by_cases hin : i < 7#usize
  · have hin' : i.val < 7 := hin
    simp only [hin, ↓reduceIte] at hr
    obtain ⟨g', atSeed, hr⟩ := (bind_ok_iff _ _ _).mp hr
    obtain ⟨j, hj, hr⟩ := (bind_ok_iff _ _ _).mp hr
    obtain ⟨id, atId, hr⟩ := (bind_ok_iff _ _ _).mp hr
    obtain ⟨a, updated, hr⟩ := (bind_ok_iff _ _ _).mp hr
    obtain ⟨i4, hi4, hr⟩ := (bind_ok_iff _ _ _).mp hr
    have ni := add_one_val hi4
    have e := Result.ok_injective hr
    subst e
    try dsimp only at h
    obtain ⟨below, later⟩ := ih (7 - i4.val) (by omega) a extra' i4 atoms' rfl h
    refine ⟨fun kept => ?_, fun reaches g seed => ?_⟩
    · rw [below (by omega), update_val updated, List.getElem?_set_ne (by omega)]
    · by_cases same : i.val = k
      · have sameSeed : g' = g := by
          unfold Array.index_usize at atSeed
          have e : extra_app[i]? = extra_app.val[i.val]? := rfl
          split at atSeed
          · simp at atSeed
          · rename_i x found
            have found' : extra_app.val[i.val]? = some x := by first | exact found | (rw [← e]; exact found)
            rw [same, seed] at found'
            exact (Result.ok_injective atSeed).symm.trans (Option.some.inj found').symm
        subst sameSeed
        obtain ⟨within, rfl⟩ := vec_index_ok atId
        have jv : j.val = g'.val := by
          rw [← Result.ok_injective hj]
          simp
        refine ⟨_, by rw [← jv]; exact List.getElem?_eq_getElem within, ?_⟩
        rw [below (by omega), update_val updated, same]
        exact List.getElem?_set_self (by rw [width]; exact inside)
      · exact later (by omega) g seed
  · simp only [hin, ↓reduceIte] at hr
    have past : 7 ≤ i.val := Nat.le_of_not_lt hin
    have e := Result.ok_injective hr
    subst e
    try dsimp only at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    exact ⟨fun _ => by rw [e.2], fun reaches => by omega⟩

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
/-- **The prepared extra atoms**: entry `k` of `extra` is the id of the name of the extra atom `k`, and the names have
no repetition. -/
theorem prepared_extra {k : Nat} {spelling : String} (within : k < 7) (spelledAs : ExtraSpelled k spelling)
    {prog : beam.BeamProgram} {plan : ssa.program.LiftPlan}
    (prepares : ssa.program.lift_prepare prog = ok (.Ok plan)) :
    plan.ctx.atoms.names.val.Nodup ∧
      ∃ id : U32, plan.ctx.extra.val[k]? = some id ∧ plan.ctx.atoms.names.val[id.val]? = some spelling := by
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
        ∃ id : U32, extra1.val[k]? = some id ∧ atoms1.names.val[id.val]? = some spelling := by
      have len1 : col2.appearances.val.length = col1.appearances.val.length + ext.length := by rw [grown]; simp
      obtain ⟨g, atSeed, spelled⟩ := seeds_entry within spelledAs seeded (by omega)
      have inside := (List.getElem?_eq_some_iff.mp spelled).1
      obtain ⟨id, atId, atExtra⟩ :=
        (extra_entry within _ _ _ _ _ 0#usize _ rfl hloop).2 (by simp) g atSeed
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

/-- The prepared `erlang` atom: entry `XA_ERLANG`. -/
theorem prepared_erlang {prog : beam.BeamProgram} {plan : ssa.program.LiftPlan}
    (prepares : ssa.program.lift_prepare prog = ok (.Ok plan)) :
    plan.ctx.atoms.names.val.Nodup ∧
      ∃ id : U32, plan.ctx.extra.val[0]? = some id ∧ plan.ctx.atoms.names.val[id.val]? = some "erlang" :=
  prepared_extra (by decide) erlang_spelled prepares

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

/-- **The atom tables of a placed function.** The lifter reads the linkage's names, without repetition, and entry `k` of
its extra atoms names the extra atom `k`. -/
theorem placed_extra {k : Nat} {spelling : String} (within : k < 7) (spelled : ExtraSpelled k spelling)
    {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram}
    [LiftMixed.ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program}
    {folded : LiftGuard.SourceProgram} {s t : Frame}
    (setting : Setting runtime core real lifted folded) (site : LiftMixed.FramePlacement core s t) :
    site.context.link.names = site.lifted.input.atoms.val ∧ site.lifted.input.atoms.val.Nodup ∧
      ∃ id : U32, site.lifted.input.extra.val[k]? = some id ∧
        site.lifted.input.atoms.val[id.val]? = some spelling := by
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
  exact prepared_extra within spelled real.prepares

/-- The atom tables of a placed function, with the entry `erlang`. -/
theorem placed_tables {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram}
    [LiftMixed.ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program}
    {folded : LiftGuard.SourceProgram} {s t : Frame}
    (setting : Setting runtime core real lifted folded) (site : LiftMixed.FramePlacement core s t) :
    site.context.link.names = site.lifted.input.atoms.val ∧ site.lifted.input.atoms.val.Nodup ∧
      ∃ id : U32, site.lifted.input.extra.val[0]? = some id ∧
        site.lifted.input.atoms.val[id.val]? = some "erlang" :=
  placed_extra (by decide) erlang_spelled setting site

/-- **The lifter's atom `try_clause` is the runtime's.** -/
theorem placed_try_clause {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram}
    [LiftMixed.ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program}
    {folded : LiftGuard.SourceProgram} {s t : Frame}
    (setting : Setting runtime core real lifted folded) (site : LiftMixed.FramePlacement core s t) :
    ∃ id : U32, site.lifted.input.extra.val[2]? = some id ∧ id.val = runtime.tryClauseAtom := by
  obtain ⟨names, nodup, id, entry, named⟩ := placed_extra (by decide) try_clause_spelled setting site
  refine ⟨id, entry, ?_⟩
  obtain ⟨j, -, ctxOf⟩ := site.contextOrigin _ setting.prog
  have contextLink := (BeamcProofs.Top.LiftAtomSite.moduleContext_fields ctxOf).1
  have agrees := setting.atoms.tryClause
  have linked : site.context.link.names = real.link.names := by
    rw [contextLink] <;> rfl
  rw [← linked, names] at agrees
  have inside := (List.getElem?_eq_some_iff.mp named).1
  rcases agrees with here | ⟨missing, _⟩
  · exact (List.getElem?_inj inside nodup).mp (named.trans here.symm)
  · exact absurd (List.mem_of_getElem? named) missing

end BeamcProofs.Top.LiftErlangAtom
