/-
Labels a validated module defines are defined once (`crates/beamc-core/src/beam/validate.rs`,
`define_labels`: `label_def` refuses a label already marked, "duplicate label").

`check_labels_unique`: after `check_labels` passes, two `label` instructions of the module with
the same label number are the same instruction. Used by `EXPORT-ENTRY-F0` (Front C): the
entry label of an export names one position of the code.
-/
import BeamcProofs.Frontend.DecodeShapeArgs

namespace BeamcProofs.Frontend

open Aeneas Aeneas.Std Result beamc_core beam

/-- A `label` instruction at position `k` of the module's code defines label `v`. -/
def LabelAt (m : BeamModule) (k : Nat) (v : Nat) : Prop :=
  ∃ ins, m.code.val[k]? = some ins ∧ ins.opcode = beam.opcodes.OP_LABEL ∧
    ∃ w : U64, ins.args.val[0]? = some (.Unsigned w) ∧ w.val = v

private theorem slice_index_some {α} {s : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i y hy
    simp at h
    subst h
    exact hy

/-- `label_def` accepts a label only while it is unmarked. -/
theorem label_def_fresh {ins : BeamInstr} {lc : U32} {d : Slice Bool} {v : U64}
    (h : beam.validate.label_def ins lc d = ok (.Ok v)) :
    d.val[v.val]? = some false := by
  have arg0 := (label_def_ok h).1
  have bound := (label_def_ok h).2
  unfold beam.validate.label_def at h
  obtain ⟨e, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h; simp at h
  obtain ⟨a, ha, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  have ha' : ins.args.val[0]? = some a := vec_index_some ha
  rw [arg0] at ha'
  cases Option.some.inj ha'
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h; simp at h
  · obtain ⟨i, hi, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    split at h
    · obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h; simp at h
    · obtain ⟨i1, hi1, h⟩ := (bind_tc_ok_iff _ _ _).mp h
      obtain ⟨b, hb, h⟩ := (bind_tc_ok_iff _ _ _).mp h
      split at h
      · obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h; simp at h
      · rename_i nb
        have i1v : i1.val = v.val := by
          have e : i1 = UScalar.cast .Usize v := (Result.ok_injective hi1).symm
          subst e
          exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
        have hb' := slice_index_some hb
        rw [i1v] at hb'
        rw [hb']
        simp only [Bool.not_eq_true] at nb
        rw [nb]

/-- The loop of `define_labels`, finishing without an error: from position `i` on, every label
is unmarked at the start, is nonzero and below the label count, and is not defined again later. -/
theorem define_labels_loop_unique {m : BeamModule} :
    ∀ (n : Nat) (d : Slice Bool) (err : Option CompileError) (i : Usize) (d' : Slice Bool),
      m.code.val.length - i.val = n →
      beam.validate.define_labels_loop m d err i = ok (d', none) →
      ∀ k v, i.val ≤ k → LabelAt m k v →
        d.val[v]? ≠ some true ∧ (v < m.label_count.val ∧ v ≠ 0) ∧
          ∀ k2, k < k2 → LabelAt m k2 v → False := by
  intro n
  induction n with
  | zero =>
    intro d err i d' hn h k v hk ⟨ins, hins, _⟩
    have : k < m.code.val.length := (List.getElem?_eq_some_iff.mp hins).1
    omega
  | succ n ih =>
    intro d err i d' hn h k v hk lab
    have hlt : i < alloc.vec.Vec.len m.code := by
      show i.val < (alloc.vec.Vec.len m.code).val
      rw [alloc.vec.Vec.len_val]; simp only [alloc.vec.Vec.length]; omega
    unfold beam.validate.define_labels_loop at h
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨bi, hbi, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    have atI : m.code.val[i.val]? = some bi := vec_index_some hbi
    split at h
    · rename_i isLabel
      obtain ⟨r, hr, h⟩ := (bind_tc_ok_iff _ _ _).mp h
      cases r with
      | Err ce =>
        try simp only at h
        unfold beam.validate.define_labels_loop at h
        simp at h
      | Ok w =>
        try simp only at h
        obtain ⟨i2, hi2, h⟩ := (bind_tc_ok_iff _ _ _).mp h
        obtain ⟨s, hs, h⟩ := (bind_tc_ok_iff _ _ _).mp h
        obtain ⟨i3, hi3, h⟩ := (bind_tc_ok_iff _ _ _).mp h
        have next := add_one_val hi3
        have arg0 := (label_def_ok hr).1
        have bound := (label_def_ok hr).2
        have fresh := label_def_fresh hr
        have i2v : i2.val = w.val := by
          have e : i2 = UScalar.cast .Usize w := (Result.ok_injective hi2).symm
          subst e
          exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
        have sval : s.val = d.val.set i2.val true := by
          unfold Slice.update at hs
          split at hs
          · simp at hs
          · rw [← Result.ok_injective hs]
            simp [Slice.from_val]
        have wlt : w.val < d.val.length := (List.getElem?_eq_some_iff.mp fresh).1
        have sw : s.val[w.val]? = some true := by
          rw [sval, i2v, List.getElem?_set_self wlt]
        -- `d ⊆ s`: a label marked in `d` stays marked in `s`.
        have grow : ∀ l : Nat, s.val[l]? ≠ some true → d.val[l]? ≠ some true := by
          intro l ns nd
          apply ns
          by_cases e : l = w.val
          · subst e; exact sw
          · rw [sval, List.getElem?_set_ne (by omega)]; exact nd
        have rest := ih s err i3 d' (by omega) h
        rcases Nat.lt_or_ge i.val k with gt | le
        · obtain ⟨ns, bnd, later⟩ := rest k v (by omega) lab
          exact ⟨grow v ns, bnd, later⟩
        · have ki : k = i.val := by omega
          subst ki
          obtain ⟨ins, hins, _, w', hw', vw⟩ := lab
          rw [atI] at hins
          cases Option.some.inj hins
          rw [arg0] at hw'
          cases BeamArg.Unsigned.inj (Option.some.inj hw')
          subst vw
          refine ⟨by rw [fresh]; simp, bound, fun k2 gt2 lab2 => ?_⟩
          exact (rest k2 w.val (by omega) lab2).1 sw
    · rename_i notLabel
      obtain ⟨i2, hi2, h⟩ := (bind_tc_ok_iff _ _ _).mp h
      have next := add_one_val hi2
      rcases Nat.lt_or_ge i.val k with gt | le
      · exact ih d err i2 d' (by omega) h k v (by omega) lab
      · have ki : k = i.val := by omega
        subst ki
        obtain ⟨ins, hins, op, _⟩ := lab
        rw [atI] at hins
        cases Option.some.inj hins
        exact absurd op notLabel

/-- A passing `check_labels` ran the `define_labels` loop from position 0 to the end without
an error. -/
theorem check_labels_loop {m : BeamModule} {dv : alloc.vec.Vec Bool}
    (h : beam.validate.check_labels m = ok (.Ok dv)) :
    ∃ (s d1 : Slice Bool), beam.validate.define_labels_loop m s none 0#usize = ok (d1, none) := by
  unfold beam.validate.check_labels at h
  obtain ⟨b, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h; simp at h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h; simp at h
  obtain ⟨i, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  obtain ⟨i2, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h; simp at h
  obtain ⟨i3, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  obtain ⟨d0, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  obtain ⟨⟨s, back⟩, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  try dsimp only at h
  obtain ⟨⟨r, s1⟩, hr, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  try dsimp only at h
  obtain ⟨cf, hcf, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  rcases branch_ok_cases hcf with ⟨u, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · unfold beam.validate.define_labels at hr
    obtain ⟨⟨d1, err⟩, hl, hr⟩ := (bind_tc_ok_iff _ _ _).mp hr
    cases err with
    | some ce => simp at hr
    | none => exact ⟨s, d1, hl⟩
  · exact absurd h (from_residual_ne_ok _ _ _)

/-- **Labels are defined once (E1, for `EXPORT-ENTRY-F0`)**: after `check_labels` passes, two
`label` instructions defining the same label number are at the same position. -/
theorem check_labels_unique {m : BeamModule} {dv : alloc.vec.Vec Bool}
    (h : beam.validate.check_labels m = ok (.Ok dv)) :
    ∀ i j v, LabelAt m i v → LabelAt m j v → i = j := by
  obtain ⟨s, d1, hl⟩ := check_labels_loop h
  have unique := define_labels_loop_unique _ s none 0#usize d1 rfl hl
  intro p q v hp hq
  rcases Nat.lt_trichotomy p q with lt | eq | gt
  · exact ((unique p v (by simp) hp).2.2 q lt hq).elim
  · exact eq
  · exact ((unique q v (by simp) hq).2.2 p gt hp).elim

/-- After `check_labels` passes, every defined label is below the label count. -/
theorem check_labels_bound {m : BeamModule} {dv : alloc.vec.Vec Bool}
    (h : beam.validate.check_labels m = ok (.Ok dv)) :
    ∀ k v, LabelAt m k v → v < m.label_count.val := by
  obtain ⟨s, d1, hl⟩ := check_labels_loop h
  intro k v lab
  exact (define_labels_loop_unique _ s none 0#usize d1 rfl hl k v (by simp) lab).2.1.1

/-- After `check_labels` passes, no `label` instruction defines label 0. -/
theorem check_labels_nonzero {m : BeamModule} {dv : alloc.vec.Vec Bool}
    (h : beam.validate.check_labels m = ok (.Ok dv)) :
    ∀ k v, LabelAt m k v → v ≠ 0 := by
  obtain ⟨s, d1, hl⟩ := check_labels_loop h
  intro k v lab
  exact (define_labels_loop_unique _ s none 0#usize d1 rfl hl k v (by simp) lab).2.1.2

/-- `label_of` names the label a `label` instruction defines (before the `u32` cast). -/
theorem label_of_some {m : BeamModule} {i : Usize} {l : U32}
    (h : beam.validate.label_of m i = ok (some l)) :
    ∃ w : U64, LabelAt m i.val w.val ∧ l = UScalar.cast .U32 w := by
  unfold beam.validate.label_of at h
  by_cases hlt : i < alloc.vec.Vec.len m.code
  · simp only [hlt, ↓reduceIte] at h
    obtain ⟨bi, hbi, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    have atI : m.code.val[i.val]? = some bi := vec_index_some hbi
    by_cases isLabel : bi.opcode = beam.opcodes.OP_LABEL
    · simp only [isLabel, ↓reduceIte] at h
      obtain ⟨e, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
      split at h
      · simp at h
      obtain ⟨a, ha, h⟩ := (bind_tc_ok_iff _ _ _).mp h
      have arg0 : bi.args.val[0]? = some a := vec_index_some ha
      cases a
      all_goals try (simp at h; done)
      rename_i w
      obtain ⟨c, hc, h⟩ := (bind_tc_ok_iff _ _ _).mp h
      have e := Option.some.inj (Result.ok_injective h)
      subst e
      exact ⟨w, ⟨bi, atI, isLabel, w, arg0, rfl⟩, (Result.ok_injective hc).symm⟩
    · simp only [isLabel, ↓reduceIte] at h
      simp at h
  · simp only [hlt, ↓reduceIte] at h
    simp at h

/-- **Labels are defined once, by `label_of` (Front C's form)**: after `check_labels` passes,
two positions whose `label_of` is the same `u32` label are the same position (the label is
below the label count, a `u32`, so the cast loses nothing). -/
theorem check_labels_label_of_unique {m : BeamModule} {dv : alloc.vec.Vec Bool}
    (h : beam.validate.check_labels m = ok (.Ok dv)) {i j : Usize} {l : U32}
    (hi : beam.validate.label_of m i = ok (some l))
    (hj : beam.validate.label_of m j = ok (some l)) : i = j := by
  obtain ⟨w, li, lw⟩ := label_of_some hi
  obtain ⟨w', lj, lw'⟩ := label_of_some hj
  have b := check_labels_bound h _ _ li
  have b' := check_labels_bound h _ _ lj
  have lc : m.label_count.val < 2 ^ 32 := by scalar_tac
  have cw : (UScalar.cast .U32 w).val = w.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simp [UScalarTy.numBits]; omega)
  have cw' : (UScalar.cast .U32 w').val = w'.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simp [UScalarTy.numBits]; omega)
  have ww : w.val = w'.val := by
    rw [← cw, ← cw', ← lw, ← lw']
  rw [← ww] at lj
  exact UScalar.eq_of_val_eq (check_labels_unique h _ _ _ li lj)

/-- The loop of `define_labels`, finishing without an error: from position `i` on, every `label`
instruction has an `Unsigned` first operand (`label_def` accepted it). -/
theorem define_labels_loop_unsigned {m : BeamModule} :
    ∀ (n : Nat) (d : Slice Bool) (err : Option CompileError) (i : Usize) (d' : Slice Bool),
      m.code.val.length - i.val = n →
      beam.validate.define_labels_loop m d err i = ok (d', none) →
      ∀ k ins, i.val ≤ k → m.code.val[k]? = some ins → ins.opcode = beam.opcodes.OP_LABEL →
        ∃ w : U64, ins.args.val[0]? = some (.Unsigned w) := by
  intro n
  induction n with
  | zero =>
    intro d err i d' hn h k ins hk hins _
    have : k < m.code.val.length := (List.getElem?_eq_some_iff.mp hins).1
    omega
  | succ n ih =>
    intro d err i d' hn h k ins hk hins op
    have hlt : i < alloc.vec.Vec.len m.code := by
      show i.val < (alloc.vec.Vec.len m.code).val
      rw [alloc.vec.Vec.len_val]; simp only [alloc.vec.Vec.length]; omega
    unfold beam.validate.define_labels_loop at h
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨bi, hbi, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    have atI : m.code.val[i.val]? = some bi := vec_index_some hbi
    split at h
    · obtain ⟨r, hr, h⟩ := (bind_tc_ok_iff _ _ _).mp h
      cases r with
      | Err ce =>
        try simp only at h
        unfold beam.validate.define_labels_loop at h
        simp at h
      | Ok w =>
        try simp only at h
        obtain ⟨i2, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
        obtain ⟨s, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
        obtain ⟨i3, hi3, h⟩ := (bind_tc_ok_iff _ _ _).mp h
        have next := add_one_val hi3
        rcases Nat.lt_or_ge i.val k with gt | le
        · exact ih s err i3 d' (by omega) h k ins (by omega) hins op
        · have ki : k = i.val := by omega
          subst ki
          rw [atI] at hins
          cases Option.some.inj hins
          exact ⟨w, (label_def_ok hr).1⟩
    · rename_i notLabel
      obtain ⟨i2, hi2, h⟩ := (bind_tc_ok_iff _ _ _).mp h
      have next := add_one_val hi2
      rcases Nat.lt_or_ge i.val k with gt | le
      · exact ih d err i2 d' (by omega) h k ins (by omega) hins op
      · have ki : k = i.val := by omega
        subst ki
        rw [atI] at hins
        cases Option.some.inj hins
        exact absurd op notLabel

/-- **Label definitions (E1, for `ENTRY-LIFT-F0`; the body of Front C's `LabelDefsF0`)**: after
`check_labels` passes, every `label` instruction defines an `Unsigned` label below the label
count, and two `label` instructions defining the same label are at the same position. -/
theorem check_labels_defs {m : BeamModule} {dv : alloc.vec.Vec Bool}
    (h : beam.validate.check_labels m = ok (.Ok dv)) :
    (∀ (k : Nat) (ins : BeamInstr), m.code.val[k]? = some ins → ins.opcode = beam.opcodes.OP_LABEL →
      ∃ w : U64, ins.args.val[0]? = some (.Unsigned w) ∧ w.val < m.label_count.val) ∧
    ∀ (i j : Nat) (ins ins' : BeamInstr) (w : U64),
      m.code.val[i]? = some ins → ins.opcode = beam.opcodes.OP_LABEL →
        ins.args.val[0]? = some (.Unsigned w) →
      m.code.val[j]? = some ins' → ins'.opcode = beam.opcodes.OP_LABEL →
        ins'.args.val[0]? = some (.Unsigned w) → i = j := by
  obtain ⟨s, d1, hl⟩ := check_labels_loop h
  refine ⟨fun k ins hins op => ?_, fun i j ins ins' w hi oi ai hj oj aj => ?_⟩
  · obtain ⟨w, hw⟩ := define_labels_loop_unsigned _ s none 0#usize d1 rfl hl k ins (by simp) hins op
    exact ⟨w, hw, check_labels_bound h k w.val ⟨ins, hins, op, w, hw, rfl⟩⟩
  · exact check_labels_unique h i j w.val ⟨ins, hi, oi, w, ai, rfl⟩ ⟨ins', hj, oj, w, aj, rfl⟩

end BeamcProofs.Frontend
