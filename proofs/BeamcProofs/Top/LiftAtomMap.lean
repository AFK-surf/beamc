/-
READ-IMM-LINK: a module's atom map names its atoms in the linked atom table.

`lift_prepare` collects every module's atoms in order (`collect_modules`, base `mod_atom_base[mi]`),
numbers them with `AtomCollector.finish` (`Lift/AtomSort.lean`: duplicate-free names, every
appearance's id names it) and builds each module's `atom_map` from the appearance ids at its base
(`build_module`); import resolution leaves the maps alone. `lift_program` installs the same
table's names as `atom_table`. So the id `atom_map[i]` is the index of the module's `i`-th atom in
the linked names, which is `Frontend.atomId`.
-/
import BeamcProofs.Lift.AtomSort
import BeamcProofs.Lift.AtomCollect
import BeamcProofs.Top.LiftHopGeneric
import BeamcProofs.Sim.BeamToSsa.LiftProgram
import BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth

namespace BeamcProofs.Top.LiftAtomMap

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcProofs.Lift.AtomTable
open BeamcProofs.Lift.AtomSort
open BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth (Post post_loop flow)

/-! ### `collect_modules`: each module's atoms at its base -/

/-- Where module `k`'s atoms sit in `app`: from `L`, whose `u32` cast is the recorded base `b`. -/
def AtomsAt (app : List String) (m : beam.BeamModule) (b : U32) : Prop :=
  ∃ L, b.val = L % 2 ^ 32 ∧ L + m.atoms.val.length ≤ app.length ∧
    ∀ a < m.atoms.val.length, app[L + a]? = m.atoms.val[a]?

theorem AtomsAt.extend {app : List String} {m : beam.BeamModule} {b : U32} (ext : List String)
    (h : AtomsAt app m b) : AtomsAt (app ++ ext) m b := by
  obtain ⟨L, hb, len, at_⟩ := h
  refine ⟨L, hb, by simp; omega, fun a ha => ?_⟩
  rw [List.getElem?_append_left (by omega)]
  exact at_ a ha

theorem collect_loop_bases (v : alloc.vec.Vec beam.BeamModule) (nmods : Usize)
    (hn : nmods.val = v.val.length) :
    ∀ (fuel : Nat) (col : ssa.atoms.AtomCollector) (base : alloc.vec.Vec U32)
      (decoded : alloc.vec.Vec (alloc.vec.Vec beam.etf.EtfTerm)) (mi : Usize) (y)
      (col' : ssa.atoms.AtomCollector),
      nmods.val - mi.val = fuel → mi.val ≤ nmods.val → base.val.length = mi.val →
      (∀ k (hk : k < v.val.length), k < mi.val → ∃ b, base.val[k]? = some b ∧
        AtomsAt col.appearances.val (v.val[k]) b) →
      ssa.program.collect_modules_loop v col nmods base decoded mi = ok (.Ok y, col') →
      (∃ ext, col'.appearances.val = col.appearances.val ++ ext) ∧
      ∀ k (hk : k < v.val.length), ∃ b, y.1.val[k]? = some b ∧
        AtomsAt col'.appearances.val (v.val[k]) b := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro col base decoded mi y col' hfuel hle hbase held h
  unfold ssa.program.collect_modules_loop at h
  rw [loop.eq_1] at h
  obtain ⟨x, hx, h⟩ := (bind_ok_iff _ _ _).mp h
  try dsimp only at hx
  unfold ssa.program.collect_modules_loop.body at hx
  split at hx
  · rename_i heq
    have e := Result.ok_injective hx
    subst e
    try dsimp only at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have : mi.val = nmods.val := by rw [heq]
    refine ⟨⟨[], by simp⟩, fun k hk => held k hk (by omega)⟩
  · rename_i hne
    have hne' : mi.val ≠ nmods.val := fun e => hne (UScalar.eq_of_val_eq e)
    obtain ⟨i1, hi1, hx⟩ := (bind_ok_iff _ _ _).mp hx
    obtain ⟨base1, hbase1, hx⟩ := (bind_ok_iff _ _ _).mp hx
    obtain ⟨bm, hbm, hx⟩ := (bind_ok_iff _ _ _).mp hx
    obtain ⟨hmi, rfl⟩ := vec_index_ok hbm
    obtain ⟨⟨r, col1⟩, hcm, hx⟩ := (bind_ok_iff _ _ _).mp hx
    have i1v : i1.val = col.appearances.val.length % 2 ^ 32 := by
      rw [← Result.ok_injective hi1, UScalar.cast_val_eq, alloc.vec.Vec.len_val]
      rfl
    have b1v := vec_push_ok hbase1
    cases r
    · try simp only at hx
      obtain ⟨_, _, hx⟩ := (bind_ok_iff _ _ _).mp hx
      obtain ⟨mi1, hmi1, hx⟩ := (bind_ok_iff _ _ _).mp hx
      have nm := add_one_val hmi1
      have e := Result.ok_injective hx
      subst e
      try dsimp only at h
      obtain ⟨ext, happ⟩ := collect_module_atoms hcm
      obtain ⟨⟨ext', grown⟩, later⟩ := ih (nmods.val - mi1.val) (by omega) col1 _ _ mi1 y col' rfl
        (by omega) (by rw [b1v, List.length_append, hbase, nm]; rfl) (by
          intro k hk hkm
          rcases Nat.lt_or_ge k mi.val with old | new
          · obtain ⟨b, hb, at_⟩ := held k hk old
            refine ⟨b, by rw [b1v, List.getElem?_append_left (by omega)]; exact hb, ?_⟩
            rw [happ, List.append_assoc]
            exact at_.extend _
          · have km : k = mi.val := by omega
            subst km
            refine ⟨i1, by rw [b1v, List.getElem?_append_right (by omega), hbase]; simp, ?_⟩
            refine ⟨col.appearances.val.length, i1v, by rw [happ]; simp only [List.length_append]; omega, fun a ha => ?_⟩
            rw [happ, List.append_assoc, List.getElem?_append_right (by omega)]
            all_goals simp [List.getElem?_append_left ha])
        h
      exact ⟨⟨(v.val[mi.val]).atoms.val ++ ext ++ ext', by rw [grown, happ]; simp⟩, later⟩
    · try simp only at hx
      have e := Result.ok_injective hx
      subst e
      try dsimp only at h
      have e := Result.ok_injective h
      simp at e

/-- **Each module's atoms sit, in order, at its base** in the collector `collect_input_modules`
fills (fewer than `2^32` appearances, so the base is exact). -/
theorem collect_input_bases {prog : beam.BeamProgram} {col col' : ssa.atoms.AtomCollector} {y}
    (h : ssa.program.collect_input_modules prog col = ok (.Ok y, col')) :
    col'.appearances.val.length < 2 ^ 32 ∧
    ∀ k (hk : k < prog.modules.val.length), ∃ b, y.1.val[k]? = some b ∧
      b.val + (prog.modules.val[k]).atoms.val.length ≤ col'.appearances.val.length ∧
      ∀ a < (prog.modules.val[k]).atoms.val.length,
        col'.appearances.val[b.val + a]? = (prog.modules.val[k]).atoms.val[a]? := by
  obtain ⟨run, small⟩ := collect_input_modules_ok h
  unfold ssa.program.collect_modules at run
  have hn : (alloc.vec.Vec.len prog.modules).val = prog.modules.val.length := by
    rw [alloc.vec.Vec.len_val]
  obtain ⟨_, all⟩ := collect_loop_bases prog.modules _ hn _ col
    (alloc.vec.Vec.with_capacity U32 (alloc.vec.Vec.len prog.modules)) _ 0#usize y col' rfl (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) (fun k hk hkm => by simp at hkm) run
  refine ⟨small, fun k hk => ?_⟩
  obtain ⟨b, hb, L, bv, len, at_⟩ := all k hk
  have bL : b.val = L := by rw [bv]; exact Nat.mod_eq_of_lt (by omega)
  exact ⟨b, hb, by omega, fun a ha => by rw [bL]; exact at_ a ha⟩

/-! ### `build_module`: the atom map reads the appearance ids at the base -/

theorem build_module_loop_map (v : alloc.vec.Vec String) (atoms : ssa.atoms.AtomTable)
    (base : Usize) :
    ∀ (fuel : Nat) (map : alloc.vec.Vec U32) (a : Usize) (atoms' : ssa.atoms.AtomTable)
      (out : alloc.vec.Vec U32),
      v.val.length - a.val = fuel → a.val ≤ v.val.length → map.val.length = a.val →
      (∀ q < a.val, map.val[q]? = atoms.appearance_ids.val[base.val + q]?) →
      ssa.program.build_module_loop v atoms base map a = ok (atoms', out) →
      out.val.length = v.val.length ∧
      ∀ q < v.val.length, out.val[q]? = atoms.appearance_ids.val[base.val + q]? := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro map a atoms' out hfuel ha hmap held h
  unfold ssa.program.build_module_loop at h
  rw [loop.eq_1] at h
  obtain ⟨r, hr, h⟩ := (bind_ok_iff _ _ _).mp h
  try dsimp only at hr
  unfold ssa.program.build_module_loop.body at hr
  have lenv : (alloc.vec.Vec.len v).val = v.val.length := by rw [alloc.vec.Vec.len_val]
  by_cases hin : a < alloc.vec.Vec.len v
  · have hin' : a.val < v.val.length := by rw [← lenv]; exact hin
    simp only [hin, ↓reduceIte] at hr
    obtain ⟨i1, hi1, hr⟩ := (bind_ok_iff _ _ _).mp hr
    have i1v := add_val hi1
    obtain ⟨i2, hi2, hr⟩ := (bind_ok_iff _ _ _).mp hr
    obtain ⟨hi2i, rfl⟩ := vec_index_ok hi2
    obtain ⟨map1, hmap1, hr⟩ := (bind_ok_iff _ _ _).mp hr
    obtain ⟨a1, ha1, hr⟩ := (bind_ok_iff _ _ _).mp hr
    have na := add_one_val ha1
    have e := Result.ok_injective hr
    subst e
    try dsimp only at h
    have m1 := vec_push_ok hmap1
    refine ih (v.val.length - a1.val) (by omega) map1 a1 atoms' out rfl (by omega)
      (by rw [m1, List.length_append, hmap, na]; rfl) ?_ h
    intro q hq
    rw [m1]
    rcases Nat.lt_or_ge q a.val with old | new
    · rw [List.getElem?_append_left (by omega)]; exact held q old
    · have qa : q = a.val := by omega
      subst qa
      rw [List.getElem?_append_right (by omega), hmap, Nat.sub_self]
      simp only [List.getElem?_cons_zero]
      rw [← List.getElem?_eq_getElem hi2i, i1v]
  · have hin' : ¬ a.val < v.val.length := by rw [← lenv]; exact hin
    simp only [hin, ↓reduceIte] at hr
    have e := Result.ok_injective hr
    subst e
    try dsimp only at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨_, rfl⟩ := e
    exact ⟨by omega, fun q hq => held q (by omega)⟩

private theorem branch_ok {α E : Type} (value : α) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok value : core.result.Result α E) =
      ok (.Continue value) := rfl

/-- The atom map `build_module` builds. -/
def MapAt (atoms : ssa.atoms.AtomTable) (m : beam.BeamModule) (b : Nat)
    (map : alloc.vec.Vec U32) : Prop :=
  map.val.length = m.atoms.val.length ∧
    ∀ q < m.atoms.val.length, map.val[q]? = atoms.appearance_ids.val[b + q]?

theorem build_module_map {mi : Usize} {m : beam.BeamModule} {atoms : ssa.atoms.AtomTable}
    {base : Usize} {decoded : Slice beam.etf.EtfTerm} {tab after : ssa.program.Tables}
    {mc : ssa.program.ModCtx}
    (run : ssa.program.build_module mi m atoms base decoded tab = ok (.Ok mc, after)) :
    MapAt atoms m base.val mc.atom_map := by
  unfold ssa.program.build_module at run
  obtain ⟨⟨atoms1, map1⟩, hloop, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  have mapped := build_module_loop_map m.atoms atoms base _ _ 0#usize atoms1 map1 rfl (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) (fun q hq => by simp at hq) hloop
  obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain ⟨⟨literals, pool⟩, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  cases literals with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok _ =>
    simp only [uncurry_apply_pair] at run
    rw [branch_ok, bind_ok] at run
    obtain ⟨⟨functions, tables⟩, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    cases functions with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok labels =>
      simp only [uncurry_apply_pair] at run
      rw [branch_ok, bind_ok] at run
      obtain ⟨⟨exported, keys⟩, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
      cases exported with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok _ =>
        simp only [uncurry_apply_pair] at run
        rw [branch_ok, bind_ok] at run
        obtain ⟨made, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        obtain rfl := core.result.Result.Ok.inj made
        exact mapped

/-- Each built module's atom map reads the appearance ids at its base. -/
def ModuleMaps (prog : beam.BeamProgram) (atoms : ssa.atoms.AtomTable) (base : List U32)
    (mods : List ssa.program.ModCtx) : Prop :=
  ∀ (k : Nat) mc, mods[k]? = some mc →
    ∃ m b, prog.modules.val[k]? = some m ∧ base[k]? = some b ∧ MapAt atoms m b.val mc.atom_map

theorem module_tables_maps {prog : beam.BeamProgram} {atoms : ssa.atoms.AtomTable}
    {base : Slice U32} {decoded : Slice (alloc.vec.Vec beam.etf.EtfTerm)} {tab : ssa.program.Tables} :
    Post (ssa.program.build_module_tables prog atoms base decoded tab) (fun out =>
      match out.1 with
      | .Ok (mods, _) => ModuleMaps prog atoms base.val mods.val
      | .Err _ => True) := by
  intro out run
  unfold ssa.program.build_module_tables at run
  refine post_loop (invariant := fun (state : ssa.program.Tables × alloc.vec.Vec ssa.program.ModCtx ×
        alloc.vec.Vec (U64 × U32) × Usize) =>
      state.2.1.val.length = state.2.2.2.val ∧ ModuleMaps prog atoms base.val state.2.1.val)
    (property := fun out =>
      match out.1 with
      | .Ok (mods, _) => ModuleMaps prog atoms base.val mods.val
      | .Err _ => True)
    ⟨rfl, fun _ _ found => by cases found⟩ ?_ out run
  rintro ⟨current, mods, keys, mi⟩ ⟨size, held⟩ step stepped
  change mods.val.length = mi.val at size
  change ModuleMaps prog atoms base.val mods.val at held
  dsimp only at stepped
  unfold ssa.program.build_module_tables_loop.body at stepped
  dsimp only at stepped
  split at stepped
  · obtain rfl := Result.ok_injective stepped
    exact held
  · obtain ⟨bm, hbm, stepped⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp stepped
    obtain ⟨bi, hbi, stepped⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp stepped
    simp only [lift, bind_ok] at stepped
    obtain ⟨_, _, stepped⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp stepped
    obtain ⟨⟨result, updated⟩, built, stepped⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp stepped
    cases result with
    | Err _ =>
      obtain rfl := Result.ok_injective stepped
      trivial
    | Ok mc =>
      obtain ⟨_, _, stepped⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp stepped
      obtain ⟨added, pushed, stepped⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp stepped
      obtain ⟨next, advanced, stepped⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp stepped
      obtain rfl := Result.ok_injective stepped
      have fresh := build_module_map built
      obtain ⟨hmi, rfl⟩ := vec_index_ok hbm
      obtain ⟨hbii, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hbi
      have appended := BeamcProofs.Ssa.push_ok _ _ _ pushed
      have counted := BeamcProofs.Ssa.add1_ok _ _ advanced
      refine ⟨by simp [appended, size, counted], ?_⟩
      intro k module found
      change added.val[k]? = some module at found
      rw [appended] at found
      by_cases old : k < mods.val.length
      · rw [List.getElem?_append_left old] at found
        exact held k module found
      · rw [List.getElem?_append_right (by omega)] at found
        obtain ⟨zero, rfl⟩ : k - mods.val.length = 0 ∧ module = mc := by
          rcases h : k - mods.val.length with _ | n
          · rw [h] at found
            exact ⟨rfl, (Option.some.inj found).symm⟩
          · rw [h] at found
            cases found
        have : k = mi.val := by omega
        subst this
        refine ⟨_, _, List.getElem?_eq_getElem hmi, List.getElem?_eq_getElem hbii, ?_⟩
        rw [← cast_u32_usize]
        exact fresh

/-! ### Import resolution keeps the atom maps -/

def SameMaps (before after : List ssa.program.ModCtx) : Prop :=
  ∀ (k : Nat) changed, after[k]? = some changed →
    ∃ mc, before[k]? = some mc ∧ changed.atom_map = mc.atom_map

theorem resolve_row_map {module : beam.BeamModule} {keys deferred : Slice (U64 × U32)}
    {ctx after : ssa.program.ModCtx} {literals literals' : alloc.vec.Vec ssa.LitNode}
    {records records' : alloc.vec.Vec ssa.SsaRecordDef} {r}
    (run : ssa.program.resolve_module_tables_row module keys deferred ctx literals records =
      ok (r, after, literals', records')) : after.atom_map = ctx.atom_map := by
  unfold ssa.program.resolve_module_tables_row at run
  obtain ⟨resolved, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  cases resolved with
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    rw [← (Prod.mk.inj (Prod.mk.inj (Result.ok_injective run)).2).1]
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    rw [← (Prod.mk.inj (Prod.mk.inj (Result.ok_injective run)).2).1]

theorem resolve_tables_maps {prog : beam.BeamProgram} {keys deferred : Slice (U64 × U32)}
    {mods : Slice ssa.program.ModCtx} {literals : alloc.vec.Vec ssa.LitNode} :
    Post (ssa.program.resolve_module_tables prog keys deferred mods literals)
      (fun out => SameMaps mods.val out.2.1.val) := by
  intro out run
  unfold ssa.program.resolve_module_tables ssa.program.resolve_module_tables_loop at run
  refine post_loop (invariant := fun (state : Slice ssa.program.ModCtx × alloc.vec.Vec ssa.LitNode ×
        alloc.vec.Vec ssa.SsaRecordDef × Usize) => SameMaps mods.val state.1.val)
    (property := fun out => SameMaps mods.val out.2.1.val)
    (fun k changed found => ⟨changed, found, rfl⟩) ?_ out run
  rintro ⟨current, pool, records, mi⟩ held step stepped
  change SameMaps mods.val current.val at held
  dsimp only at stepped
  unfold ssa.program.resolve_module_tables_loop.body at stepped
  dsimp only at stepped
  split at stepped
  · obtain rfl := Result.ok_injective stepped
    exact held
  · obtain ⟨_, _, stepped⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp stepped
    obtain ⟨⟨mc, back⟩, opened, stepped⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp stepped
    obtain ⟨⟨result, changed, pool', records'⟩, row, stepped⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp stepped
    have kept := resolve_row_map row
    unfold Slice.index_mut_usize at opened
    obtain ⟨_, read, opened⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp opened
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective opened)
    obtain ⟨_, value⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ read
    have updated : SameMaps mods.val (current.set mi changed).val := by
      intro k entry found
      rw [Slice.set_val_eq] at found
      by_cases here : mi.val = k
      · subst here
        rw [List.getElem?_set_self'] at found
        obtain ⟨_, inside, rfl⟩ := Option.map_eq_some_iff.mp found
        obtain ⟨original, atOriginal, same⟩ := held mi.val _ inside
        refine ⟨original, atOriginal, ?_⟩
        change changed.atom_map = _
        obtain ⟨_, entry⟩ := List.getElem?_eq_some_iff.mp inside
        rw [kept, ← same, value]
        simp [entry]
      · rw [List.getElem?_set_ne here] at found
        exact held k entry found
    cases result with
    | Ok _ =>
      obtain ⟨_, _, stepped⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp stepped
      obtain rfl := Result.ok_injective stepped
      exact updated
    | Err _ =>
      obtain rfl := Result.ok_injective stepped
      exact updated

/-! ### `lift_prepare` -/

/-- **The prepared atom maps.** `lift_prepare` numbers the collector it filled with `finish`, and
module `k`'s atom map reads the appearance ids at the base where module `k`'s atoms sit. -/
theorem prepared_atom_maps {prog : beam.BeamProgram} {plan : ssa.program.LiftPlan}
    {d : Bool} (prepared : ssa.program.lift_prepare_with_on_load prog d = ok (.Ok plan)) :
    ∃ (col : ssa.atoms.AtomCollector) (bases : alloc.vec.Vec U32),
      ssa.atoms.AtomCollector.finish col = ok plan.ctx.atoms ∧
      col.appearances.val.length < 2 ^ 32 ∧
      (∀ k (hk : k < prog.modules.val.length), ∃ b, bases.val[k]? = some b ∧
        b.val + (prog.modules.val[k]).atoms.val.length ≤ col.appearances.val.length ∧
        ∀ a < (prog.modules.val[k]).atoms.val.length,
          col.appearances.val[b.val + a]? = (prog.modules.val[k]).atoms.val[a]?) ∧
      ModuleMaps prog plan.ctx.atoms bases.val plan.ctx.mods.val := by
  unfold ssa.program.lift_prepare_with_on_load at prepared
  simp only [lift, bind_ok] at prepared
  obtain ⟨_, _, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
  obtain ⟨⟨_, col1⟩, _, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
  obtain ⟨⟨collected, col2⟩, hcoll, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
  cases collected with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
  | Ok result =>
    obtain ⟨bases, decoded⟩ := result
    have based := collect_input_bases hcoll
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue (bases, decoded))) _ = _ at prepared
    rw [bind_ok] at prepared
    obtain ⟨atoms, hfin, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
    obtain ⟨⟨atoms1, extra1⟩, hloop, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
    have a1 := prepare_loop0_atoms _ atoms _ _ 0#usize atoms1 extra1 rfl hloop
    obtain ⟨⟨built, tab⟩, tables, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
    have mapped := module_tables_maps _ tables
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
        -- both modes: the deferred modules only reach `resolve_module_tables` (their imports resolve
        -- to `Apply`); every other step is the same
        split at prepared
        all_goals
          repeat (first
            | (obtain ⟨⟨resolved, changed, _⟩, resolving, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared
               have same := resolve_tables_maps _ resolving
               cases resolved with
               | Err _ =>
                 simp [core.result.Result.Insts.CoreOpsTry.branch,
                   core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
               | Ok records =>
                 change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue records)) _ = _ at prepared
                 rw [bind_ok] at prepared
                 simp at prepared
                 subst plan
                 refine ⟨col2, bases, by rw [a1]; exact hfin, based.1, based.2, ?_⟩
                 intro k changedMc found
                 obtain ⟨mc, old, eq⟩ := same k changedMc found
                 obtain ⟨m, b, hm, hb, map⟩ := mapped k mc old
                 have dv : (alloc.vec.Vec.deref bases).val = bases.val := by
                   first | rfl | simp [alloc.vec.Vec.deref]
                 rw [dv] at hb
                 exact ⟨m, b, hm, hb, by rw [MapAt, eq]; exact map⟩)
            | obtain ⟨_, _, prepared⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp prepared)

end BeamcProofs.Top.LiftAtomMap

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcProofs.Lift.AtomSort
open BeamcProofs.Top.LiftAtomMap

/-- **READ-IMM-LINK, from the lifter's two runs.** The atom map is the linked atom table given only the lifter's `lift_prepare` and
`lift_program` runs and the linkage's names. -/
theorem atomMap_linked_of {beam : BeamcCore.Lift.beam.BeamProgram} {core : BeamcCore.Opt.ssa.SsaProgram}
    {plan : BeamcCore.Lift.ssa.program.LiftPlan} {link : Frontend.Linkage}
    {mode : Std.U64} (lifts : BeamcCore.Lift.ssa.program.lift_program_mode beam mode = ok (.Ok core))
    (prepares : BeamcCore.Lift.ssa.program.lift_prepare beam = ok (.Ok plan))
    (linkNames : link.names = core.atom_table.val)
    {mi : Nat} {m : beamc_core.beam.BeamModule} {mc : BeamcCore.Opt.ssa.program.ModCtx}
    (atModule : beam.modules.val[mi]? = some m)
    (atCtx : plan.ctx.mods.val[mi]? = some mc)
    {i : Nat} {g : U32} (mapped : mc.atom_map.val[i]? = some g) :
    Frontend.atomId link m i = some g.val := by
  obtain ⟨plan', prepared, _, _, atoms, _⟩ := BeamcProofs.Sim.BeamToSsa.LiftProgram.lift_program_tables lifts
  have samePlan : plan' = plan := by
    rw [prepares] at prepared
    have e := Result.ok_injective prepared
    injection e with e
    exact e.symm
  subst samePlan
  obtain ⟨col, bases, finished, small, based, maps⟩ := LiftAtomMap.prepared_atom_maps prepares
  obtain ⟨nd, _, ids⟩ := BeamcProofs.Lift.AtomSort.finish_ids small finished
  obtain ⟨m', b, hm', hb, len, at_⟩ := maps mi mc atCtx
  rw [atModule] at hm'
  obtain rfl := Option.some.inj hm'
  have hi : i < m.atoms.val.length := by
    rw [← len]; exact (List.getElem?_eq_some_iff.mp mapped).1
  have hmi : mi < beam.modules.val.length := (List.getElem?_eq_some_iff.mp atModule).1
  obtain ⟨b', hb', fits, sits⟩ := based mi hmi
  have mEq : beam.modules.val[mi] = m := by
    rw [List.getElem?_eq_getElem hmi] at atModule; exact Option.some.inj atModule
  rw [mEq] at fits sits
  rw [hb] at hb'
  obtain rfl := Option.some.inj hb'
  have idAt : (plan'.ctx.atoms.appearance_ids.val)[b.val + i]? = some g := by
    rw [← at_ i hi]; exact mapped
  obtain ⟨g', hg', named⟩ := ids (b.val + i) (by omega)
  rw [idAt] at hg'
  obtain rfl := Option.some.inj hg'
  rw [sits i hi] at named
  obtain ⟨text, atomText⟩ : ∃ text, m.atoms.val[i]? = some text :=
    ⟨_, List.getElem?_eq_getElem hi⟩
  rw [atomText] at named
  have gLt : g.val < plan'.ctx.atoms.names.val.length := (List.getElem?_eq_some_iff.mp named).1
  have gName : plan'.ctx.atoms.names.val[g.val] = text := by
    rw [List.getElem?_eq_getElem gLt] at named; exact Option.some.inj named
  unfold Frontend.atomId
  rw [atomText, Option.bind_some, linkNames, atoms]
  apply List.idxOf?_eq_some_iff.mpr
  refine ⟨gLt, gName, fun j hj same => ?_⟩
  have := List.pairwise_iff_getElem.mp nd j g.val (by omega) gLt hj
  exact this (same.trans gName.symm)

/-! ### The source export table of a projected module -/

/-- **READ-IMM-LINK: the atom map is the linked atom table.** For a real lifter output whose
linkage names are the program's atom table, module `mi`'s atom map sends its `i`-th atom to the
index of that atom's text in the linked names (`Frontend.atomId`). -/
theorem RealLift.atomMap_linked {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core)
    (linkNames : real.link.names = core.atom_table.val)
    {mi : Nat} {m : beamc_core.beam.BeamModule} {mc : BeamcCore.Opt.ssa.program.ModCtx}
    (atModule : real.beam.modules.val[mi]? = some m)
    (atCtx : real.plan.ctx.mods.val[mi]? = some mc)
    {i : Nat} {g : U32} (mapped : mc.atom_map.val[i]? = some g) :
    Frontend.atomId real.link m i = some g.val :=
  atomMap_linked_of real.lifts real.prepares linkNames atModule atCtx mapped

/-- **The linked atom table has no duplicate names** (`AX_IMM_ARITH`'s `names.Nodup`; the
program's global table is `AtomCollector.finish`'s `names`, `finish_ids`). Unlike the per-module
`atomNamesUnique`, this is the table the link's `names` are (`linkNames`). -/
theorem atomTable_nodup {beam : BeamcCore.Lift.beam.BeamProgram} {core : BeamcCore.Opt.ssa.SsaProgram}
    (lifts : BeamcCore.Lift.ssa.program.lift_program beam = ok (.Ok core)) :
    core.atom_table.val.Nodup := by
  obtain ⟨plan, prepared, _, _, atoms, _⟩ := BeamcProofs.Sim.BeamToSsa.LiftProgram.lift_program_tables lifts
  obtain ⟨col, _, finished, small, _⟩ := LiftAtomMap.prepared_atom_maps prepared
  rw [atoms]
  exact (BeamcProofs.Lift.AtomSort.finish_ids small finished).1

end BeamcProofs.Top.LiftHopGeneric
