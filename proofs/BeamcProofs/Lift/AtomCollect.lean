/-
The lifter collects every atom of every input module (`crates/beamc-core/src/ssa/program.rs`,
`collect_input_modules` / `collect_module`, slice `Lift`): each module's atom table is appended
to the collector's appearances, and the other steps only append. With `finish_names`, every atom
of every module is a name of the table `lift_prepare` builds.
-/
import BeamcProofs.Lift.AtomTable

namespace BeamcProofs.Lift.AtomTable

open Aeneas Aeneas.Std Result BeamcCore.Lift

/-! ### Strings -/

theorem bytesOf_utf8Bytes (s : String) : beamc_core.bytesOf (beamc_core.utf8Bytes s) = s.toByteArray := by
  unfold beamc_core.bytesOf beamc_core.utf8Bytes
  rw [List.map_map]
  have id : (fun b : UInt8 => UInt8.ofNat (UScalar.val (⟨BitVec.ofNat 8 b.toNat⟩ : U8))) = fun b => b := by
    funext b
    apply UInt8.toNat_inj.mp
    simp [UScalar.val, Nat.mod_eq_of_lt b.toNat_lt]
  have e : (fun b : UInt8 => UInt8.ofNat (UScalar.val (⟨BitVec.ofNat 8 b.toNat⟩ : U8))) =
      (fun x => UInt8.ofNat x.val) ∘ (fun b : UInt8 => (⟨BitVec.ofNat 8 b.toNat⟩ : U8)) := rfl
  rw [← e, id, List.map_id', String.toUTF8_eq_toByteArray, bytes_toList]

theorem strText_utf8 (s : String) (h) :
    beamc_core.strText (Slice.from (beamc_core.utf8Bytes s) h) = s := by
  unfold beamc_core.strText
  rw [Slice.from_val, bytesOf_utf8Bytes]
  unfold String.fromUTF8?
  rw [dite_cond_eq_true (eq_true s.isValidUTF8)]
  cases s
  rfl

theorem strText_deref {s : String} {v : Str}
    (h : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s = ok v) :
    beamc_core.strText v = s := by
  unfold alloc.string.String.Insts.CoreOpsDerefDerefStr.deref at h
  split at h
  · rw [← Result.ok_injective h]
    exact strText_utf8 s _
  · simp at h

/-! ### The collector only appends -/

theorem add_appends {col col' : ssa.atoms.AtomCollector} {nm : Str} {i : U32}
    (h : ssa.atoms.AtomCollector.add col nm = ok (i, col')) :
    col'.appearances.val = col.appearances.val ++ [beamc_core.strText nm] := by
  unfold ssa.atoms.AtomCollector.add at h
  obtain ⟨s, hs, h⟩ := (bind_ok_iff _ _ _).mp h
  obtain ⟨v, hv, h⟩ := (bind_ok_iff _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_ok_iff _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_ok_iff _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨_, rfl⟩ := e
  have s' : s = beamc_core.strText nm := (Result.ok_injective hs).symm
  rw [vec_push_ok hv, s']

theorem etf_loop_appends (t : beamc_core.beam.etf.EtfTerm) :
    ∀ (fuel : Nat) (c : ssa.atoms.AtomCollector) (i : Usize) (c' : ssa.atoms.AtomCollector),
      t.nodes.val.length - i.val = fuel →
      ssa.program.collect_etf_atoms_loop t c i = ok c' →
      ∃ ext, c'.appearances.val = c.appearances.val ++ ext := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro c i c' hfuel h
  unfold ssa.program.collect_etf_atoms_loop at h
  rw [loop.eq_1] at h
  obtain ⟨r, hr, h⟩ := (bind_ok_iff _ _ _).mp h
  try dsimp only at hr
  unfold ssa.program.collect_etf_atoms_loop.body at hr
  by_cases hin : i < alloc.vec.Vec.len t.nodes
  · simp only [hin, ↓reduceIte] at hr
    have hin' : i.val < t.nodes.val.length := by
      have : i.val < (alloc.vec.Vec.len t.nodes).val := hin
      rw [alloc.vec.Vec.len_val] at this; simpa [alloc.vec.Vec.length] using this
    obtain ⟨en, _, hr⟩ := (bind_ok_iff _ _ _).mp hr
    obtain ⟨c1, hc1, hr⟩ := (bind_ok_iff _ _ _).mp hr
    obtain ⟨i2, hi2, hr⟩ := (bind_ok_iff _ _ _).mp hr
    have ni := add_one_val hi2
    have e := Result.ok_injective hr
    subst e
    try dsimp only at h
    have step : ∃ ext, c1.appearances.val = c.appearances.val ++ ext := by
      cases en
      all_goals try (exact ⟨[], by rw [← Result.ok_injective hc1]; simp⟩)
      obtain ⟨s1, _, hc1⟩ := (bind_ok_iff _ _ _).mp hc1
      obtain ⟨⟨_, c2⟩, hadd, hc1⟩ := (bind_ok_iff _ _ _).mp hc1
      try dsimp only at hc1
      have e := Result.ok_injective hc1
      subst e
      exact ⟨_, add_appends hadd⟩
    obtain ⟨ext1, h1⟩ := step
    obtain ⟨ext2, h2⟩ := ih (t.nodes.val.length - i2.val) (by omega) c1 i2 c' rfl h
    exact ⟨ext1 ++ ext2, by rw [h2, h1, List.append_assoc]⟩
  · simp only [hin, ↓reduceIte] at hr
    have e := Result.ok_injective hr
    subst e
    try dsimp only at h
    have e := Result.ok_injective h
    subst e
    exact ⟨[], by simp⟩

theorem module_loop0_atoms (m : beamc_core.beam.BeamModule) :
    ∀ (fuel : Nat) (col : ssa.atoms.AtomCollector) (a : Usize)
      (v : alloc.vec.Vec (alloc.vec.Vec U8)) (col' : ssa.atoms.AtomCollector),
      m.atoms.val.length - a.val = fuel →
      ssa.program.collect_module_loop0 m col a = ok (v, col') →
      v = m.literals ∧ col'.appearances.val = col.appearances.val ++ m.atoms.val.drop a.val := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro col a v col' hfuel h
  unfold ssa.program.collect_module_loop0 at h
  rw [loop.eq_1] at h
  obtain ⟨r, hr, h⟩ := (bind_ok_iff _ _ _).mp h
  try dsimp only at hr
  unfold ssa.program.collect_module_loop0.body at hr
  by_cases hin : a < alloc.vec.Vec.len m.atoms
  · simp only [hin, ↓reduceIte] at hr
    have hin' : a.val < m.atoms.val.length := by
      have : a.val < (alloc.vec.Vec.len m.atoms).val := hin
      rw [alloc.vec.Vec.len_val] at this; simpa [alloc.vec.Vec.length] using this
    obtain ⟨s, hs, hr⟩ := (bind_ok_iff _ _ _).mp hr
    obtain ⟨_, rfl⟩ := vec_index_ok hs
    obtain ⟨s1, hs1, hr⟩ := (bind_ok_iff _ _ _).mp hr
    obtain ⟨⟨_, col1⟩, hadd, hr⟩ := (bind_ok_iff _ _ _).mp hr
    try dsimp only at hr
    obtain ⟨a1, ha1, hr⟩ := (bind_ok_iff _ _ _).mp hr
    have na := add_one_val ha1
    have e := Result.ok_injective hr
    subst e
    try dsimp only at h
    obtain ⟨hv, happ⟩ := ih (m.atoms.val.length - a1.val) (by omega) col1 a1 v col' rfl h
    refine ⟨hv, ?_⟩
    rw [happ, add_appends hadd, strText_deref hs1, na, List.append_assoc]
    congr 1
    rw [List.drop_eq_getElem_cons hin']
    rfl
  · simp only [hin, ↓reduceIte] at hr
    have hin' : ¬ a.val < m.atoms.val.length := by
      intro c; apply hin
      show a.val < (alloc.vec.Vec.len m.atoms).val
      rw [alloc.vec.Vec.len_val]; simpa [alloc.vec.Vec.length] using c
    have e := Result.ok_injective hr
    subst e
    try dsimp only at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    refine ⟨rfl, ?_⟩
    rw [List.drop_eq_nil_of_le (by omega)]
    simp

theorem module_loop1_appends (v : alloc.vec.Vec (alloc.vec.Vec U8)) :
    ∀ (fuel : Nat) (col : ssa.atoms.AtomCollector) (lits : alloc.vec.Vec beamc_core.beam.etf.EtfTerm)
      (l : Usize) (r : core.result.Result (alloc.vec.Vec beamc_core.beam.etf.EtfTerm) beamc_core.CompileError)
      (col' : ssa.atoms.AtomCollector),
      v.val.length - l.val = fuel →
      ssa.program.collect_module_loop1 v col lits l = ok (r, col') →
      ∃ ext, col'.appearances.val = col.appearances.val ++ ext := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro col lits l r col' hfuel h
  unfold ssa.program.collect_module_loop1 at h
  rw [loop.eq_1] at h
  obtain ⟨x, hx, h⟩ := (bind_ok_iff _ _ _).mp h
  try dsimp only at hx
  unfold ssa.program.collect_module_loop1.body at hx
  by_cases hin : l < alloc.vec.Vec.len v
  · simp only [hin, ↓reduceIte] at hx
    have hin' : l.val < v.val.length := by
      have : l.val < (alloc.vec.Vec.len v).val := hin
      rw [alloc.vec.Vec.len_val] at this; simpa [alloc.vec.Vec.length] using this
    obtain ⟨_, _, hx⟩ := (bind_ok_iff _ _ _).mp hx
    obtain ⟨_, _, hx⟩ := (bind_ok_iff _ _ _).mp hx
    obtain ⟨cf, _, hx⟩ := (bind_ok_iff _ _ _).mp hx
    split at hx
    · obtain ⟨col1, hcol1, hx⟩ := (bind_ok_iff _ _ _).mp hx
      obtain ⟨_, _, hx⟩ := (bind_ok_iff _ _ _).mp hx
      obtain ⟨l1, hl1, hx⟩ := (bind_ok_iff _ _ _).mp hx
      have nl := add_one_val hl1
      have e := Result.ok_injective hx
      subst e
      try dsimp only at h
      obtain ⟨ext1, h1⟩ := etf_loop_appends _ _ col 0#usize col1 rfl hcol1
      obtain ⟨ext2, h2⟩ := ih (v.val.length - l1.val) (by omega) col1 _ l1 r col' rfl h
      exact ⟨ext1 ++ ext2, by rw [h2, h1, List.append_assoc]⟩
    · obtain ⟨_, _, hx⟩ := (bind_ok_iff _ _ _).mp hx
      have e := Result.ok_injective hx
      subst e
      try dsimp only at h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨_, rfl⟩ := e
      exact ⟨[], by simp⟩
  · simp only [hin, ↓reduceIte] at hx
    have e := Result.ok_injective hx
    subst e
    try dsimp only at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨_, rfl⟩ := e
    exact ⟨[], by simp⟩

/-- `collect_module` appends the module's atom table, then more. -/
theorem collect_module_atoms {m : beamc_core.beam.BeamModule} {col col' : ssa.atoms.AtomCollector}
    {r : core.result.Result (alloc.vec.Vec beamc_core.beam.etf.EtfTerm) beamc_core.CompileError}
    (h : ssa.program.collect_module m col = ok (r, col')) :
    ∃ ext, col'.appearances.val = col.appearances.val ++ m.atoms.val ++ ext := by
  unfold ssa.program.collect_module at h
  obtain ⟨⟨v, col1⟩, h0, h⟩ := (bind_ok_iff _ _ _).mp h
  try dsimp only at h
  obtain ⟨_, h0'⟩ := module_loop0_atoms m _ col 0#usize v col1 rfl h0
  obtain ⟨ext, h1⟩ := module_loop1_appends v _ col1 _ 0#usize r col' rfl h
  exact ⟨ext, by rw [h1, h0']; simp⟩

theorem input_loop_atoms (v : alloc.vec.Vec beamc_core.beam.BeamModule) (nmods : Usize)
    (hn : nmods.val = v.val.length) :
    ∀ (fuel : Nat) (col : ssa.atoms.AtomCollector) (base : alloc.vec.Vec U32)
      (decoded : alloc.vec.Vec (alloc.vec.Vec beamc_core.beam.etf.EtfTerm)) (mi : Usize) (y)
      (col' : ssa.atoms.AtomCollector),
      nmods.val - mi.val = fuel → mi.val ≤ nmods.val →
      ssa.program.collect_modules_loop v col nmods base decoded mi = ok (.Ok y, col') →
      (∀ x ∈ col.appearances.val, x ∈ col'.appearances.val) ∧
      ∀ j (hj : j < v.val.length), mi.val ≤ j →
        ∀ a ∈ (v.val[j]).atoms.val, a ∈ col'.appearances.val := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro col base decoded mi y col' hfuel hle h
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
    simp only [Prod.mk.injEq] at e
    obtain ⟨_, rfl⟩ := e
    refine ⟨fun x xm => xm, fun j hj hj' => ?_⟩
    have : mi.val = nmods.val := by rw [heq]
    omega
  · rename_i hne
    have hne' : mi.val ≠ nmods.val := fun e => hne (UScalar.eq_of_val_eq e)
    obtain ⟨_, _, hx⟩ := (bind_ok_iff _ _ _).mp hx
    obtain ⟨_, _, hx⟩ := (bind_ok_iff _ _ _).mp hx
    obtain ⟨bm, hbm, hx⟩ := (bind_ok_iff _ _ _).mp hx
    obtain ⟨hmi, rfl⟩ := vec_index_ok hbm
    obtain ⟨⟨r, col1⟩, hcm, hx⟩ := (bind_ok_iff _ _ _).mp hx
    cases r
    · try simp only at hx
      obtain ⟨_, _, hx⟩ := (bind_ok_iff _ _ _).mp hx
      obtain ⟨mi1, hmi1, hx⟩ := (bind_ok_iff _ _ _).mp hx
      have nm := add_one_val hmi1
      have e := Result.ok_injective hx
      subst e
      try dsimp only at h
      obtain ⟨keep, later⟩ := ih (nmods.val - mi1.val) (by omega) col1 _ _ mi1 y col' rfl
        (by omega) h
      obtain ⟨ext, happ⟩ := collect_module_atoms hcm
      refine ⟨fun x xm => keep x (by rw [happ]; simp [xm]), fun j hj hj' a am => ?_⟩
      rcases Nat.eq_or_lt_of_le hj' with e | lt
      · subst e
        exact keep a (by rw [happ]; simp [am])
      · exact later j hj (by omega) a am
    · try simp only at hx
      have e := Result.ok_injective hx
      subst e
      try dsimp only at h
      have e := Result.ok_injective h
      simp at e

/-- Every atom of every input module is collected by `collect_modules`. -/
theorem collect_modules_atoms {prog : beam.BeamProgram} {col col' : ssa.atoms.AtomCollector} {y}
    (h : ssa.program.collect_modules prog col = ok (.Ok y, col')) :
    ∀ m ∈ prog.modules.val, ∀ a ∈ m.atoms.val, a ∈ col'.appearances.val := by
  unfold ssa.program.collect_modules at h
  have hn : (alloc.vec.Vec.len prog.modules).val = prog.modules.val.length := by
    rw [alloc.vec.Vec.len_val]
  obtain ⟨_, all⟩ := input_loop_atoms prog.modules _ hn _ col _ _ 0#usize y col' rfl (by simp) h
  intro m mm a am
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mm
  exact all j hj (by simp) a am

/-! ### `lift_prepare` -/

private theorem branch_ok_cases' {T E} {r : core.result.Result T E} {cf}
    (h : core.result.Result.Insts.CoreOpsTry.branch r = ok cf) :
    (∃ v, r = .Ok v ∧ cf = .Continue v) ∨ (∃ e, r = .Err e ∧ cf = .Break (.Err e)) := by
  cases r with
  | Ok v =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    exact .inl ⟨v, rfl, (Result.ok_injective h).symm⟩
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    exact .inr ⟨e, rfl, (Result.ok_injective h).symm⟩

private theorem from_residual_ne_ok' {T E F} (inst : core.convert.From F E)
    (r : core.result.Result Never E) (x : T) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T inst r ≠
      ok (.Ok x) := by
  intro h
  cases r with
  | Ok n => cases n
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    obtain ⟨_, _, h⟩ := (bind_ok_iff _ _ _).mp h
    simp at h

theorem prepare_loop0_atoms (extra_app : Array U32 7#usize) (atoms : ssa.atoms.AtomTable) :
    ∀ (fuel : Nat) (extra : Array U32 7#usize) (i : Usize) (a : ssa.atoms.AtomTable) e,
      7 - i.val = fuel →
      ssa.program.lift_prepare_with_on_load_loop0 extra_app atoms extra i = ok (a, e) →
      a = atoms := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro extra i a e hfuel h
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
    obtain ⟨_, _, hr⟩ := (bind_ok_iff _ _ _).mp hr
    obtain ⟨i4, hi4, hr⟩ := (bind_ok_iff _ _ _).mp hr
    have ni := add_one_val hi4
    have e1 := Result.ok_injective hr
    subst e1
    try dsimp only at h
    exact ih (7 - i4.val) (by omega) _ i4 a e rfl h
  · simp only [hin, ↓reduceIte] at hr
    have e1 := Result.ok_injective hr
    subst e1
    try dsimp only at h
    have e2 := Result.ok_injective h
    simp only [Prod.mk.injEq] at e2
    exact e2.1.symm

/-- **The fail-closed appearance bound.** A successful `collect_input_modules` is a successful
`collect_modules` whose collector holds fewer than `2^32` appearances (`ssa/program.rs`). -/
theorem collect_input_modules_ok {prog : beam.BeamProgram} {col col' : ssa.atoms.AtomCollector} {y}
    (h : ssa.program.collect_input_modules prog col = ok (.Ok y, col')) :
    ssa.program.collect_modules prog col = ok (.Ok y, col') ∧
      col'.appearances.val.length < 2 ^ 32 := by
  unfold ssa.program.collect_input_modules at h
  obtain ⟨⟨r, col1⟩, run, h⟩ := (bind_ok_iff _ _ _).mp h
  try simp only at h
  obtain ⟨cf, hcf, h⟩ := (bind_ok_iff _ _ _).mp h
  rcases branch_ok_cases' hcf with ⟨v, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · try simp only at h
    obtain ⟨bound, hbound, h⟩ := (bind_ok_iff _ _ _).mp h
    have boundVal : bound.val = 2 ^ 32 - 1 := by
      have e : UScalar.cast .Usize core.num.U32.MAX = bound := Result.ok_injective hbound
      subst e
      rw [UScalar.cast_val_eq]
      have m : core.num.U32.MAX.val = 2 ^ 32 - 1 := by
        (simp [core.num.U32.MAX]) <;> first | rfl | decide | simp [U32.rMax, U32.numBits]
      rw [m]
      cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]
    split at h
    · obtain ⟨_, _, h⟩ := (bind_ok_iff _ _ _).mp h
      simp at h
    rename_i small
    have same := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    refine ⟨run, ?_⟩
    have nlen : (alloc.vec.Vec.len col1.appearances).val = col1.appearances.val.length := by
      rw [alloc.vec.Vec.len_val]
    have le : (alloc.vec.Vec.len col1.appearances).val ≤ bound.val := by
      have := small
      simp only [gt_iff_lt, not_lt] at this
      scalar_tac
    omega
  · try simp only at h
    obtain ⟨r1, hr1, h⟩ := (bind_ok_iff _ _ _).mp h
    have same := Result.ok_injective h
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    exact absurd hr1 (from_residual_ne_ok' _ _ _)

/-- **Every atom of every input module is collected.** -/
theorem collect_input_atoms {prog : beam.BeamProgram} {col col' : ssa.atoms.AtomCollector} {y}
    (h : ssa.program.collect_input_modules prog col = ok (.Ok y, col')) :
    ∀ m ∈ prog.modules.val, ∀ a ∈ m.atoms.val, a ∈ col'.appearances.val :=
  collect_modules_atoms (collect_input_modules_ok h).1

set_option maxHeartbeats 2000000 in
/-- `lift_prepare` builds its atom table with `finish` from the collector that
`seed_atom_names` started (from an empty collector) and `collect_input_modules` filled. -/
theorem lift_prepare_atoms {prog : beam.BeamProgram} {plan : ssa.program.LiftPlan}
    {d : Bool} (h : ssa.program.lift_prepare_with_on_load prog d = ok (.Ok plan)) :
    ∃ ea col1 y col2,
      ssa.program.seed_atom_names { appearances := alloc.vec.Vec.new String } = ok (ea, col1) ∧
      ssa.program.collect_input_modules prog col1 = ok (.Ok y, col2) ∧
      ssa.atoms.AtomCollector.finish col2 = ok plan.ctx.atoms ∧
      col2.appearances.val.length < 2 ^ 32 := by
  unfold ssa.program.lift_prepare_with_on_load at h
  obtain ⟨col, hcol, h⟩ := (bind_ok_iff _ _ _).mp h
  have hc : col = { appearances := alloc.vec.Vec.new String } := (Result.ok_injective hcol).symm
  subst hc
  obtain ⟨⟨ea, col1⟩, hseed, h⟩ := (bind_ok_iff _ _ _).mp h
  try simp only at h
  obtain ⟨⟨r, col2⟩, hcoll, h⟩ := (bind_ok_iff _ _ _).mp h
  try simp only at h
  obtain ⟨cf, hcf, h⟩ := (bind_ok_iff _ _ _).mp h
  rcases branch_ok_cases' hcf with ⟨v, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · try simp only at h
    obtain ⟨atoms, hfin, h⟩ := (bind_ok_iff _ _ _).mp h
    obtain ⟨⟨atoms1, extra1⟩, hloop, h⟩ := (bind_ok_iff _ _ _).mp h
    have a1 := prepare_loop0_atoms ea atoms _ _ 0#usize atoms1 extra1 rfl hloop
    refine ⟨ea, col1, v, col2, hseed, hcoll, ?_, (collect_input_modules_ok hcoll).2⟩
    try simp only at h
    obtain ⟨⟨r1, tab⟩, _, h⟩ := (bind_ok_iff _ _ _).mp h
    try simp only at h
    obtain ⟨cf1, hcf1, h⟩ := (bind_ok_iff _ _ _).mp h
    rcases branch_ok_cases' hcf1 with ⟨v1, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    swap
    · exact absurd h (from_residual_ne_ok' _ _ _)
    obtain ⟨mods, mod_keys⟩ := v1
    try simp only at h
    obtain ⟨⟨_, _⟩, _, h⟩ := (bind_ok_iff _ _ _).mp h
    try simp only at h
    obtain ⟨_, _, h⟩ := (bind_ok_iff _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_ok_iff _ _ _).mp h
    obtain ⟨cf2, hcf2, h⟩ := (bind_ok_iff _ _ _).mp h
    rcases branch_ok_cases' hcf2 with ⟨v2, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    swap
    · exact absurd h (from_residual_ne_ok' _ _ _)
    try simp only at h
    obtain ⟨⟨_, _⟩, _, h⟩ := (bind_ok_iff _ _ _).mp h
    try simp only at h
    obtain ⟨_, _, h⟩ := (bind_ok_iff _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_ok_iff _ _ _).mp h
    obtain ⟨⟨_, _⟩, _, h⟩ := (bind_ok_iff _ _ _).mp h
    try simp only at h
    obtain ⟨_, _, h⟩ := (bind_ok_iff _ _ _).mp h
    -- both modes: the deferred modules only reach `resolve_module_tables` (their imports resolve
    -- to `Apply`); every other step is the same
    split at h
    all_goals
      repeat (first
        | (obtain ⟨⟨_, _⟩, _, h⟩ := (bind_ok_iff _ _ _).mp h
           try simp only at h
           obtain ⟨⟨r3, s12, lits⟩, _, h⟩ := (bind_ok_iff _ _ _).mp h
           try simp only at h
           obtain ⟨cf3, hcf3, h⟩ := (bind_ok_iff _ _ _).mp h
           rcases branch_ok_cases' hcf3 with ⟨v3, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
           swap
           · exact absurd h (from_residual_ne_ok' _ _ _)
           try simp only at h
           have e := core.result.Result.Ok.inj (Result.ok_injective h)
           rw [← e]
           show _ = ok atoms1
           rw [a1]
           exact hfin)
        | obtain ⟨_, _, h⟩ := (bind_ok_iff _ _ _).mp h)
  · exact absurd h (from_residual_ne_ok' _ _ _)

end BeamcProofs.Lift.AtomTable
