/-
`validate::check_conformance` (`crates/beamc-core/src/beam/validate.rs`, slice Beam) accepts a
module only with distinct export keys, lambda indices, lambda labels and record names: rows
`U2`–`U5` of `SCOPE-FRAGMENT` (`Top.Fragment.InFragment`).

The keys `check_conformance` compares are name ids (`name_ids`), a function of the atom index;
equal atom indices give equal keys, so distinct keys give distinct atom indices whatever
`name_ids` computes.
-/
import BeamcProofs.Frontend.KeysUnique
import BeamcProofs.Frontend.DecodeShapes

namespace BeamcProofs.Frontend.ConformanceUnique

open Aeneas Aeneas.Std Result beamc_core
open BeamcProofs.Lift.AtomTable (bind_ok_iff add_one_val slice_index_ok vec_push_ok cast_u32_usize)

private theorem slice_some {α : Type} {s : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  obtain ⟨hi, rfl⟩ := slice_index_ok h
  exact List.getElem?_eq_getElem hi

private theorem slen {α : Type} (s : Slice α) : (Slice.len s).val = s.val.length := by
  simp only [Slice.len_val, Slice.length]

private theorem cast_u64_val (a : U32) : (UScalar.cast .U64 a).val = a.val :=
  UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)

/-- Keys computed entry by entry, as a function of `g entry`, have no repeats only if the
`g`-images have none. -/
theorem nodup_of_keyed {α β : Type} {l : List α} {keys : List U64} {P : α → U64 → Prop}
    (g : α → β) (hlen : keys.length = l.length)
    (spec : ∀ (a : Nat) e, l[a]? = some e → ∃ x, keys[a]? = some x ∧ P e x)
    (det : ∀ e e' x y, P e x → P e' y → g e = g e' → x = y)
    (nd : keys.Nodup) : (l.map g).Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij e
  simp only [List.length_map] at hi hj
  simp only [List.getElem_map] at e
  obtain ⟨x, hx, px⟩ := spec i l[i] (List.getElem?_eq_getElem hi)
  obtain ⟨y, hy, py⟩ := spec j l[j] (List.getElem?_eq_getElem hj)
  have exy := det _ _ _ _ px py e
  rw [List.Nodup, List.pairwise_iff_getElem] at nd
  have hi' : i < keys.length := by omega
  have hj' : j < keys.length := by omega
  apply nd i j hi' hj' hij
  rw [List.getElem?_eq_getElem hi'] at hx
  rw [List.getElem?_eq_getElem hj'] at hy
  rw [Option.some.inj hx, Option.some.inj hy, exy]

/-! ### Export keys -/

/-- The key `export_keys` computes for `e` under the name ids `ids`. -/
def ExportKey (ids : List U32) (e : beam.ExportEntry) (x : U64) : Prop :=
  ∃ (i2 : U32) (i4 : U64), ids[e.fun_atom.val]? = some i2 ∧
    (UScalar.cast .U64 i2 <<< 32#i32 : Result U64) = ok i4 ∧
    x = (i4 ||| UScalar.cast .U64 e.arity)

theorem exportKey_det {ids : List U32} {e e' : beam.ExportEntry} {x y : U64}
    (px : ExportKey ids e x) (py : ExportKey ids e' y)
    (same : (e.fun_atom.val, e.arity.val) = (e'.fun_atom.val, e'.arity.val)) : x = y := by
  obtain ⟨a, b, ha, hb, rfl⟩ := px
  obtain ⟨a', b', ha', hb', rfl⟩ := py
  simp only [Prod.mk.injEq] at same
  rw [same.1, ha'] at ha
  cases Option.some.inj ha
  rw [hb'] at hb
  cases Result.ok_injective hb
  have : e.arity = e'.arity := UScalar.eq_of_val_eq same.2
  rw [this]

private theorem export_loop_exit (t : Slice beam.ExportEntry) (ids : Slice Std.U32)
    (keys : alloc.vec.Vec Std.U64) (ok1 : Bool) (k : Std.Usize) (hk : t.val.length ≤ k.val) :
    beam.validate.export_keys_loop t ids keys ok1 k = ok (keys, ok1) := by
  unfold beam.validate.export_keys_loop
  have : ¬ k < Slice.len t := fun g => by
    have : k.val < (Slice.len t).val := g
    rw [slen] at this; omega
  simp only [this, ↓reduceIte]

theorem export_keys_loop_spec (t : Slice beam.ExportEntry) (ids : Slice Std.U32) :
    ∀ (f : Nat) (keys : alloc.vec.Vec Std.U64) (k : Std.Usize) (out : alloc.vec.Vec Std.U64),
      t.val.length - k.val = f → k.val ≤ t.val.length → keys.val.length = k.val →
      (∀ (a : Nat) e, a < k.val → t.val[a]? = some e →
        ∃ x, keys.val[a]? = some x ∧ ExportKey ids.val e x) →
      beam.validate.export_keys_loop t ids keys true k = ok (out, true) →
      out.val.length = t.val.length ∧
        ∀ (a : Nat) e, t.val[a]? = some e → ∃ x, out.val[a]? = some x ∧ ExportKey ids.val e x := by
  intro f
  induction f with
  | zero =>
    intro keys k out hf hk hl inv h
    rw [export_loop_exit t ids keys true k (by omega)] at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    rw [← e.1]
    exact ⟨by omega, fun a e he =>
      inv a e (by have := (List.getElem?_eq_some_iff.mp he).1; omega) he⟩
  | succ f ih =>
    intro keys k out hf hk hl inv h
    have hlt : k < Slice.len t := by
      show k.val < (Slice.len t).val
      rw [slen]; omega
    unfold beam.validate.export_keys_loop at h
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨ee, hee, h⟩ := (bind_ok_iff _ _ _).mp h
    have hee' := slice_some hee
    simp only [lift, bind_ok] at h
    split at h
    · obtain ⟨i2, hi2, h⟩ := (bind_ok_iff _ _ _).mp h
      obtain ⟨i4, hi4, h⟩ := (bind_ok_iff _ _ _).mp h
      obtain ⟨keys1, hk1, h⟩ := (bind_ok_iff _ _ _).mp h
      obtain ⟨k1, hk1', h⟩ := (bind_ok_iff _ _ _).mp h
      have hkv := add_one_val hk1'
      have hpush := vec_push_ok hk1
      have hi2' := slice_some hi2
      rw [cast_u32_usize] at hi2'
      refine ih keys1 k1 out (by omega) (by omega) (by rw [hpush]; simp [hl, hkv]) ?_ h
      intro a e ha he
      rw [hpush]
      rcases Nat.lt_or_ge a k.val with lt | ge
      · obtain ⟨x, hx, px⟩ := inv a e lt he
        exact ⟨x, by rw [List.getElem?_append_left (by omega)]; exact hx, px⟩
      · have e' : a = k.val := by omega
        subst e'
        rw [hee'] at he; cases Option.some.inj he
        refine ⟨_, ?_, i2, i4, hi2', hi4, rfl⟩
        rw [List.getElem?_append_right (by omega), hl]; simp
    · exfalso
      rw [export_loop_exit t ids keys false _ (by rw [slen])] at h
      have e := Result.ok_injective h
      simp at e

theorem export_keys_some {t : Slice beam.ExportEntry} {ids : Slice Std.U32}
    {keys : alloc.vec.Vec Std.U64} (h : beam.validate.export_keys t ids = ok (some keys)) :
    keys.val.length = t.val.length ∧
      ∀ (a : Nat) e, t.val[a]? = some e → ∃ x, keys.val[a]? = some x ∧ ExportKey ids.val e x := by
  unfold beam.validate.export_keys at h
  obtain ⟨⟨k1, ok1⟩, hl, h⟩ := (bind_ok_iff _ _ _).mp h
  try simp only [uncurry_apply_pair] at h
  cases ok1 with
  | false => simp at h
  | true =>
    simp only [↓reduceIte] at h
    cases Option.some.inj (Result.ok_injective h)
    exact export_keys_loop_spec t ids _ _ 0#usize _ rfl (by simp)
      (by simp [alloc.vec.Vec.with_capacity]) (fun a e ha => by simp at ha) hl

/-! ### Record name keys -/

def RecordKey (ids : List U32) (r : beam.NativeRecordDef) (x : U64) : Prop :=
  ∃ i2 : U32, ids[r.name_atom.val]? = some i2 ∧ x = UScalar.cast .U64 i2

private theorem record_loop_exit (t : Slice beam.NativeRecordDef) (ids : Slice Std.U32)
    (keys : alloc.vec.Vec Std.U64) (ok1 : Bool) (k : Std.Usize) (hk : t.val.length ≤ k.val) :
    beam.validate.record_keys_loop t ids keys ok1 k = ok (keys, ok1) := by
  unfold beam.validate.record_keys_loop
  have : ¬ k < Slice.len t := fun g => by
    have : k.val < (Slice.len t).val := g
    rw [slen] at this; omega
  simp only [this, ↓reduceIte]

theorem record_keys_loop_spec (t : Slice beam.NativeRecordDef) (ids : Slice Std.U32) :
    ∀ (f : Nat) (keys : alloc.vec.Vec Std.U64) (k : Std.Usize) (out : alloc.vec.Vec Std.U64),
      t.val.length - k.val = f → k.val ≤ t.val.length → keys.val.length = k.val →
      (∀ (a : Nat) e, a < k.val → t.val[a]? = some e →
        ∃ x, keys.val[a]? = some x ∧ RecordKey ids.val e x) →
      beam.validate.record_keys_loop t ids keys true k = ok (out, true) →
      out.val.length = t.val.length ∧
        ∀ (a : Nat) e, t.val[a]? = some e → ∃ x, out.val[a]? = some x ∧ RecordKey ids.val e x := by
  intro f
  induction f with
  | zero =>
    intro keys k out hf hk hl inv h
    rw [record_loop_exit t ids keys true k (by omega)] at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    rw [← e.1]
    exact ⟨by omega, fun a e he =>
      inv a e (by have := (List.getElem?_eq_some_iff.mp he).1; omega) he⟩
  | succ f ih =>
    intro keys k out hf hk hl inv h
    have hlt : k < Slice.len t := by
      show k.val < (Slice.len t).val
      rw [slen]; omega
    unfold beam.validate.record_keys_loop at h
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨ee, hee, h⟩ := (bind_ok_iff _ _ _).mp h
    have hee' := slice_some hee
    simp only [lift, bind_ok] at h
    split at h
    · obtain ⟨i2, hi2, h⟩ := (bind_ok_iff _ _ _).mp h
      obtain ⟨keys1, hk1, h⟩ := (bind_ok_iff _ _ _).mp h
      obtain ⟨k1, hk1', h⟩ := (bind_ok_iff _ _ _).mp h
      have hkv := add_one_val hk1'
      have hpush := vec_push_ok hk1
      have hi2' := slice_some hi2
      rw [cast_u32_usize] at hi2'
      refine ih keys1 k1 out (by omega) (by omega) (by rw [hpush]; simp [hl, hkv]) ?_ h
      intro a e ha he
      rw [hpush]
      rcases Nat.lt_or_ge a k.val with lt | ge
      · obtain ⟨x, hx, px⟩ := inv a e lt he
        exact ⟨x, by rw [List.getElem?_append_left (by omega)]; exact hx, px⟩
      · have e' : a = k.val := by omega
        subst e'
        rw [hee'] at he; cases Option.some.inj he
        refine ⟨_, ?_, i2, hi2', rfl⟩
        rw [List.getElem?_append_right (by omega), hl]; simp
    · exfalso
      rw [record_loop_exit t ids keys false _ (by rw [slen])] at h
      have e := Result.ok_injective h
      simp at e

theorem record_keys_some {t : Slice beam.NativeRecordDef} {ids : Slice Std.U32}
    {keys : alloc.vec.Vec Std.U64} (h : beam.validate.record_keys t ids = ok (some keys)) :
    keys.val.length = t.val.length ∧
      ∀ (a : Nat) e, t.val[a]? = some e → ∃ x, keys.val[a]? = some x ∧ RecordKey ids.val e x := by
  unfold beam.validate.record_keys at h
  obtain ⟨⟨k1, ok1⟩, hl, h⟩ := (bind_ok_iff _ _ _).mp h
  try simp only [uncurry_apply_pair] at h
  cases ok1 with
  | false => simp at h
  | true =>
    simp only [↓reduceIte] at h
    cases Option.some.inj (Result.ok_injective h)
    exact record_keys_loop_spec t ids _ _ 0#usize _ rfl (by simp)
      (by simp [alloc.vec.Vec.with_capacity]) (fun a e ha => by simp at ha) hl

/-! ### Lambda index keys -/

theorem fun_index_loop_spec (t : Slice beam.FunEntry) :
    ∀ (f : Nat) (keys : alloc.vec.Vec Std.U64) (k : Std.Usize) (out : alloc.vec.Vec Std.U64),
      t.val.length - k.val = f → k.val ≤ t.val.length →
      keys.val = (t.val.take k.val).map (fun e => UScalar.cast .U64 e.index) →
      beam.validate.fun_index_keys_loop t keys k = ok out →
      out.val = t.val.map (fun e => UScalar.cast .U64 e.index) := by
  intro f
  induction f with
  | zero =>
    intro keys k out hf hk hkeys h
    unfold beam.validate.fun_index_keys_loop at h
    have : ¬ k < Slice.len t := fun g => by
      have : k.val < (Slice.len t).val := g
      rw [slen] at this; omega
    simp only [this, ↓reduceIte] at h
    cases Result.ok_injective h
    rw [hkeys, show k.val = t.val.length by omega, List.take_length]
  | succ f ih =>
    intro keys k out hf hk hkeys h
    have hlt : k < Slice.len t := by
      show k.val < (Slice.len t).val
      rw [slen]; omega
    unfold beam.validate.fun_index_keys_loop at h
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨fe, hfe, h⟩ := (bind_ok_iff _ _ _).mp h
    obtain ⟨hfi, hfv⟩ := slice_index_ok hfe
    simp only [lift, bind_ok] at h
    obtain ⟨keys1, hk1, h⟩ := (bind_ok_iff _ _ _).mp h
    obtain ⟨k1, hk1', h⟩ := (bind_ok_iff _ _ _).mp h
    have hkv := add_one_val hk1'
    refine ih keys1 k1 out (by omega) (by omega) ?_ h
    rw [vec_push_ok hk1, hkeys, hkv, List.take_succ, List.map_append,
      List.getElem?_eq_getElem hfi, hfv]
    rfl

/-! ### Lambda labels -/

private theorem shared_exit (t : Slice beam.FunEntry) (seen : alloc.vec.Vec Bool)
    (bad k : Std.Usize) (hk : t.val.length ≤ k.val) :
    beam.validate.first_shared_fun_label_loop t seen bad k = ok bad := by
  unfold beam.validate.first_shared_fun_label_loop
  have : ¬ k < Slice.len t := fun g => by
    have : k.val < (Slice.len t).val := g
    rw [slen] at this; omega
  simp only [this, ↓reduceIte]

theorem shared_loop (t : Slice beam.FunEntry) :
    ∀ (f : Nat) (seen : alloc.vec.Vec Bool) (k out : Std.Usize),
      t.val.length - k.val = f → k.val ≤ t.val.length →
      (∀ (a : Nat) e, a < k.val → t.val[a]? = some e → seen.val[e.label.val]? = some true) →
      (∀ (a b : Nat) ea eb, a < b → b < k.val → t.val[a]? = some ea → t.val[b]? = some eb →
        ea.label ≠ eb.label) →
      beam.validate.first_shared_fun_label_loop t seen (Slice.len t) k = ok out →
      t.val.length ≤ out.val →
      ∀ (a b : Nat) ea eb, a < b → t.val[a]? = some ea → t.val[b]? = some eb → ea.label ≠ eb.label := by
  intro f
  induction f with
  | zero =>
    intro seen k out hf hk _ dist _ _ a b ea eb hab ha hb
    exact dist a b ea eb hab (by have := (List.getElem?_eq_some_iff.mp hb).1; omega) ha hb
  | succ f ih =>
    intro seen k out hf hk inv dist h hout
    have hlt : k < Slice.len t := by
      show k.val < (Slice.len t).val
      rw [slen]; omega
    unfold beam.validate.first_shared_fun_label_loop at h
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨fe, hfe, h⟩ := (bind_ok_iff _ _ _).mp h
    have hfe' := slice_some hfe
    simp only [lift, bind_ok] at h
    obtain ⟨used, hused, h⟩ := (bind_ok_iff _ _ _).mp h
    cases used with
    | true =>
      simp only [↓reduceIte] at h
      rw [shared_exit t seen k _ (by rw [slen])] at h
      cases Result.ok_injective h
      omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hl : (UScalar.cast .Usize fe.label).val = fe.label.val := cast_u32_usize fe.label
      have unseen : seen.val[fe.label.val]? = some false := by
        split at hused
        · obtain ⟨hi, hv⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hused
          rw [← hl, List.getElem?_eq_getElem hi, ← hv]
        · cases Result.ok_injective hused
      obtain ⟨⟨x, back⟩, hmut, h⟩ := (bind_ok_iff _ _ _).mp h
      try simp only [uncurry_apply_pair] at h
      obtain ⟨hli, hback⟩ := BeamcProofs.Lift.AtomTable.vec_index_mut_ok hmut
      obtain ⟨k1, hk1, h⟩ := (bind_ok_iff _ _ _).mp h
      have hkv := add_one_val hk1
      try dsimp only at h
      have hs : (back true).val = seen.val.set fe.label.val true := by rw [hback, hl]
      refine ih (back true) k1 out (by omega) (by omega) ?_ ?_ h hout
      · intro a e ha he
        rw [hs]
        rcases Nat.lt_or_ge a k.val with lt | ge
        · have old := inv a e lt he
          by_cases same : e.label.val = fe.label.val
          · rw [same]; simp [List.getElem?_set]; omega
          · rw [List.getElem?_set_ne (Ne.symm same)]; exact old
        · have e' : a = k.val := by omega
          subst e'
          rw [hfe'] at he; cases Option.some.inj he
          simp [List.getElem?_set]; omega
      · intro a b ea eb hab hb ha hbb
        rcases Nat.lt_or_ge b k.val with lt | ge
        · exact dist a b ea eb hab lt ha hbb
        · have e' : b = k.val := by omega
          subst e'
          rw [hfe'] at hbb; cases Option.some.inj hbb
          intro same
          have := inv a ea hab ha
          rw [same, unseen] at this
          cases this

theorem first_shared_ok {t : Slice beam.FunEntry} {lc : Std.U32} {f : Std.Usize}
    (h : beam.validate.first_shared_fun_label t lc = ok f) (hf : t.val.length ≤ f.val) :
    (t.val.map fun e => e.label.val).Nodup := by
  unfold beam.validate.first_shared_fun_label at h
  simp only [lift, bind_ok] at h
  obtain ⟨seen, -, h⟩ := (bind_ok_iff _ _ _).mp h
  have d := shared_loop t _ seen 0#usize f rfl (by simp) (fun a e ha => by simp at ha)
    (fun a b ea eb _ hb => by simp at hb) h hf
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij e
  simp only [List.length_map] at hi hj
  simp only [List.getElem_map] at e
  exact d i j _ _ hij (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)
    (UScalar.eq_of_val_eq e)

/-! ### `check_conformance` -/

set_option maxHeartbeats 1000000 in
/-- **`check_conformance m` accepts ⇒ `U2`–`U5`** (record names; record fields are the
fragment check's). -/
theorem check_conformance_unique {m : beam.BeamModule}
    (h : beam.validate.check_conformance m = ok (.Ok ())) :
    (m.exports.val.map fun e => (e.fun_atom.val, e.arity.val)).Nodup ∧
    (m.funs.val.map fun f => f.index.val).Nodup ∧
    (m.funs.val.map fun f => f.label.val).Nodup ∧
    (m.records.val.map fun r => r.name_atom.val).Nodup := by
  unfold beam.validate.check_conformance at h
  obtain ⟨o, -, h⟩ := (bind_ok_iff _ _ _).mp h
  rcases o with _ | ids
  · obtain ⟨_, -, h⟩ := (bind_ok_iff _ _ _).mp h
    simp at h
  try dsimp only at h
  obtain ⟨_, -, h⟩ := (bind_ok_iff _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_ok_iff _ _ _).mp h
  split at h
  · obtain ⟨_, -, h⟩ := (bind_ok_iff _ _ _).mp h
    simp only [lift, bind_ok] at h
    obtain ⟨_, -, h⟩ := (bind_ok_iff _ _ _).mp h
    simp at h
  obtain ⟨o1, ho1, h⟩ := (bind_ok_iff _ _ _).mp h
  rcases o1 with _ | keys
  · obtain ⟨_, -, h⟩ := (bind_ok_iff _ _ _).mp h
    simp at h
  try dsimp only at h
  obtain ⟨o2, ho2, h⟩ := (bind_ok_iff _ _ _).mp h
  rcases o2 with _ | _
  swap
  · simp only [lift, bind_ok] at h
    obtain ⟨_, -, h⟩ := (bind_ok_iff _ _ _).mp h
    simp at h
  try dsimp only at h
  obtain ⟨v1, hv1, h⟩ := (bind_ok_iff _ _ _).mp h
  obtain ⟨o3, ho3, h⟩ := (bind_ok_iff _ _ _).mp h
  rcases o3 with _ | _
  swap
  · simp only [lift, bind_ok] at h
    obtain ⟨_, -, h⟩ := (bind_ok_iff _ _ _).mp h
    simp at h
  try dsimp only at h
  obtain ⟨o4, ho4, h⟩ := (bind_ok_iff _ _ _).mp h
  rcases o4 with _ | keys1
  · obtain ⟨_, -, h⟩ := (bind_ok_iff _ _ _).mp h
    simp at h
  try dsimp only at h
  obtain ⟨o5, ho5, h⟩ := (bind_ok_iff _ _ _).mp h
  rcases o5 with _ | _
  swap
  · simp only [lift, bind_ok] at h
    obtain ⟨_, -, h⟩ := (bind_ok_iff _ _ _).mp h
    simp at h
  try dsimp only at h
  obtain ⟨fl, hfl, h⟩ := (bind_ok_iff _ _ _).mp h
  split at h
  · obtain ⟨_, -, h⟩ := (bind_ok_iff _ _ _).mp h
    simp only [lift, bind_ok] at h
    obtain ⟨_, -, h⟩ := (bind_ok_iff _ _ _).mp h
    simp at h
  rename_i hge
  have hge' : m.funs.val.length ≤ fl.val := by
    have : ¬ fl.val < (alloc.vec.Vec.len m.funs).val := hge
    rw [alloc.vec.Vec.len_val] at this
    simp only [alloc.vec.Vec.length] at this
    omega
  have shared := first_shared_ok hfl (by rw [KeysUnique.deref_val]; exact hge')
  rw [KeysUnique.deref_val] at shared
  refine ⟨?_, ?_, shared, ?_⟩
  · obtain ⟨hlen, spec⟩ := export_keys_some ho1
    rw [← KeysUnique.deref_val m.exports]
    exact nodup_of_keyed (fun e => (e.fun_atom.val, e.arity.val)) hlen spec
      (fun _ _ _ _ px py same => exportKey_det px py same)
      (by have := KeysUnique.first_repeated_key_none ho2; rwa [KeysUnique.deref_val] at this)
  · have hv1' : beam.validate.fun_index_keys_loop (alloc.vec.Vec.deref m.funs)
        (alloc.vec.Vec.with_capacity U64 (Slice.len (alloc.vec.Vec.deref m.funs))) 0#usize = ok v1 := by
      unfold beam.validate.fun_index_keys at hv1; exact hv1
    have hk := fun_index_loop_spec _ _ _ 0#usize v1 rfl (by simp)
      (by simp [alloc.vec.Vec.with_capacity]) hv1'
    have nd := KeysUnique.first_repeated_key_none ho3
    have e : (alloc.vec.Vec.deref v1).val = v1.val := KeysUnique.deref_val v1
    rw [e, hk] at nd
    have nd2 := nd.map (f := fun x : U64 => x.val) (fun x y e => UScalar.eq_of_val_eq e)
    rw [List.map_map] at nd2
    have : ((fun x : U64 => x.val) ∘ fun e : beam.FunEntry => UScalar.cast .U64 e.index) =
        fun e : beam.FunEntry => e.index.val := funext fun e => cast_u64_val e.index
    rw [this, KeysUnique.deref_val] at nd2
    exact nd2
  · obtain ⟨hlen, spec⟩ := record_keys_some ho4
    rw [← KeysUnique.deref_val m.records]
    refine nodup_of_keyed (fun r => r.name_atom.val) hlen spec ?_
      (by have := KeysUnique.first_repeated_key_none ho5; rwa [KeysUnique.deref_val] at this)
    intro e e' x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩ same
    try simp only at same
    rw [same, hb] at ha
    cases Option.some.inj ha
    rw [hx, hy]

set_option maxHeartbeats 1000000 in
/-- `validate_module` accepts a module only after `check_conformance` accepted it. -/
theorem validate_module_conformance {m : beam.BeamModule}
    (h : beam.validate.validate_module m = ok (.Ok ())) :
    beam.validate.check_conformance m = ok (.Ok ()) := by
  unfold beam.validate.validate_module at h
  obtain ⟨r, hr, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  rcases branch_ok_cases hcf with ⟨v, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · try dsimp only at h
    obtain ⟨r1, hr1, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    obtain ⟨cf1, hcf1, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    rcases branch_ok_cases hcf1 with ⟨v1, rfl, rfl⟩ | ⟨e1, rfl, rfl⟩
    · try dsimp only at h
      obtain ⟨r2, hr2, h⟩ := (bind_tc_ok_iff _ _ _).mp h
      obtain ⟨cf2, hcf2, h⟩ := (bind_tc_ok_iff _ _ _).mp h
      rcases branch_ok_cases hcf2 with ⟨v2, rfl, rfl⟩ | ⟨e2, rfl, rfl⟩
      · cases v2; exact hr2
      · exact absurd h (from_residual_ne_ok _ _ _)
    · exact absurd h (from_residual_ne_ok _ _ _)
  · exact absurd h (from_residual_ne_ok _ _ _)

end BeamcProofs.Frontend.ConformanceUnique
