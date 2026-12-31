import BeamcProofs.Top.LiftHopF0EntryNames
import BeamcProofs.Top.LiftHopF0NameIdsMain

/-! **`check_conformance` on exports (Front C, `EXPORT-ENTRY-F0`).** Every export's name has the id of
the name in the `func_info` of the function its label enters. -/

namespace BeamcProofs.Frontend

open Aeneas Aeneas.Std Result beamc_core beam
open BeamcProofs.Lift.AtomTable (bind_ok_iff add_one_val slice_index_ok vec_index_ok cast_u32_usize)

/-- The export passed `first_misnamed_export`: the entry-name table at its label (or `MAX` off the
table) and its own name atom have the same id. -/
def NamedLike (names ids : List U32) (e : ExportEntry) : Prop :=
  ∃ own : U32, (e.label.val < names.length → names[e.label.val]? = some own) ∧
    (names.length ≤ e.label.val → own = core.num.U32.MAX) ∧
    ∃ v, ids[own.val]? = some v ∧ ids[e.fun_atom.val]? = some v

theorem first_misnamed_loop_ok {t : Slice ExportEntry} {names ids : Slice U32} :
    ∀ (k : Nat) (bad i out : Usize), t.val.length - i.val = k →
      beam.validate.first_misnamed_export_loop t names ids bad i = ok out → t.val.length ≤ out.val →
      bad.val = t.val.length →
      ∀ j e, i.val ≤ j → t.val[j]? = some e → NamedLike names.val ids.val e := by
  intro k
  induction k with
  | zero =>
    intro bad i out hk _ _ _ j e hj at'
    have h1 : j < t.val.length := (List.getElem?_eq_some_iff.mp at').1
    omega
  | succ k ih =>
    intro bad i out hk h hout hbad j e hj at'
    have hlt : i < Slice.len t := by
      show i.val < (Slice.len t).val
      rw [Slice.len_val]; simp only [Slice.length]; omega
    unfold beam.validate.first_misnamed_export_loop at h
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨ee, hee, h⟩ := (bind_ok_iff _ _ _).mp h
    obtain ⟨hei, rfl⟩ := slice_index_ok hee
    obtain ⟨l, hl, h⟩ := (bind_ok_iff _ _ _).mp h
    have lv : l.val = (t.val[i.val]).label.val := by rw [← Result.ok_injective hl]; exact cast_u32_usize _
    obtain ⟨own, hown, h⟩ := (bind_ok_iff _ _ _).mp h
    obtain ⟨i2, hi2, h⟩ := (bind_ok_iff _ _ _).mp h
    have i2v : i2.val = own.val := by rw [← Result.ok_injective hi2]; exact cast_u32_usize _
    obtain ⟨same, hsame, h⟩ := (bind_ok_iff _ _ _).mp h
    split at h
    · rename_i sameTrue
      obtain ⟨i1, hi1, h⟩ := (bind_ok_iff _ _ _).mp h
      have next := add_one_val hi1
      rcases Nat.eq_or_lt_of_le hj with eq | later
      · subst eq
        rw [List.getElem?_eq_getElem hei] at at'
        obtain rfl := Option.some.inj at'
        refine ⟨own, fun inside => ?_, fun outside => ?_, ?_⟩
        · have : l < Slice.len names := by
            show l.val < (Slice.len names).val
            rw [Slice.len_val]; simp only [Slice.length]; omega
          rw [if_pos this] at hown
          obtain ⟨hni, rfl⟩ := slice_index_ok hown
          rw [← lv]; exact List.getElem?_eq_getElem hni
        · have : ¬ l < Slice.len names := by
            intro lt
            have : l.val < (Slice.len names).val := lt
            rw [Slice.len_val] at this; simp only [Slice.length] at this; omega
          rw [if_neg this] at hown
          exact (Result.ok_injective hown).symm
        · subst sameTrue
          split at hsame
          · obtain ⟨i4, hi4, hsame⟩ := (bind_ok_iff _ _ _).mp hsame
            have i4v : i4.val = (t.val[i.val]).fun_atom.val := by
              rw [← Result.ok_injective hi4]; exact cast_u32_usize _
            split at hsame
            · obtain ⟨i6, hi6, hsame⟩ := (bind_ok_iff _ _ _).mp hsame
              have i6v : i6.val = own.val := by rw [← Result.ok_injective hi6]; exact cast_u32_usize _
              obtain ⟨i7, hi7, hsame⟩ := (bind_ok_iff _ _ _).mp hsame
              obtain ⟨h7, rfl⟩ := slice_index_ok hi7
              obtain ⟨i8, hi8, hsame⟩ := (bind_ok_iff _ _ _).mp hsame
              have i8v : i8.val = (t.val[i.val]).fun_atom.val := by
                rw [← Result.ok_injective hi8]; exact cast_u32_usize _
              obtain ⟨i9, hi9, hsame⟩ := (bind_ok_iff _ _ _).mp hsame
              obtain ⟨h9, rfl⟩ := slice_index_ok hi9
              have eq : ids.val[i6.val] = ids.val[i8.val] := by
                have := Result.ok_injective hsame
                simpa using this
              refine ⟨ids.val[i6.val], ?_, ?_⟩
              · rw [← i6v]; exact List.getElem?_eq_getElem _
              · rw [← i8v, eq]; exact List.getElem?_eq_getElem _
            · simp at hsame
          · simp at hsame
      · exact ih bad i1 out (by omega) h hout hbad j e (by omega) at'
    · exfalso
      unfold beam.validate.first_misnamed_export_loop at h
      have hge : ¬ Slice.len t < Slice.len t := lt_irrefl _
      simp only [hge, ↓reduceIte] at h
      have e := Result.ok_injective h
      rw [← e] at hout
      omega

/-- `check_conformance` accepts a module only if every export is named like its function. -/
theorem conformance_exports {m : BeamModule} (h : beam.validate.check_conformance m = ok (.Ok ())) :
    ∃ (ids nv : alloc.vec.Vec U32), beam.keys.name_ids (alloc.vec.Vec.deref m.atoms) = ok (some ids) ∧
      beam.validate.entry_names m = ok nv ∧ ∀ e ∈ m.exports.val, NamedLike nv.val ids.val e := by
  unfold beam.validate.check_conformance at h
  obtain ⟨o, ho, h⟩ := (bind_ok_iff _ _ _).mp h
  cases o with
  | none =>
    obtain ⟨_, _, h⟩ := (bind_ok_iff _ _ _).mp h
    simp at h
  | some ids =>
    simp only at h
    obtain ⟨nv, hnv, h⟩ := (bind_ok_iff _ _ _).mp h
    obtain ⟨out, hout, h⟩ := (bind_ok_iff _ _ _).mp h
    try dsimp only at h
    split at h
    · obtain ⟨_, _, h⟩ := (bind_ok_iff _ _ _).mp h
      obtain ⟨_, _, h⟩ := (bind_ok_iff _ _ _).mp h
      obtain ⟨_, _, h⟩ := (bind_ok_iff _ _ _).mp h
      simp at h
    · rename_i notLess
      refine ⟨ids, nv, ho, hnv, fun e member => ?_⟩
      obtain ⟨j, at'⟩ := List.mem_iff_getElem?.mp member
      unfold beam.validate.first_misnamed_export at hout
      have ge : m.exports.val.length ≤ out.val := by
        have : ¬ out.val < (alloc.vec.Vec.len m.exports).val := notLess
        rw [alloc.vec.Vec.len_val] at this
        simp only [alloc.vec.Vec.length] at this
        omega
      have := first_misnamed_loop_ok _ (Slice.len (alloc.vec.Vec.deref m.exports)) 0#usize out rfl hout
        (by simpa using ge) (by simp) j e (by simp) (by simpa using at')
      simpa using this

/-- The entry-name table: its length is the label count, and each entry is untouched or written by
a `func_info` before its label. -/
theorem entry_names_spec {m : BeamModule} {nv : alloc.vec.Vec U32} (h : beam.validate.entry_names m = ok nv) :
    nv.val.length = (UScalar.cast .Usize m.label_count).val ∧ ∀ (l : Nat) (v : U32), nv.val[l]? = some v →
      (v = core.num.U32.MAX ∧ ∀ i w, ¬ EntryAt m i l w) ∨ ∃ i, EntryAt m i l v := by
  unfold beam.validate.entry_names at h
  obtain ⟨n, hn, h⟩ := (bind_ok_iff _ _ _).mp h
  obtain ⟨names, hnames, h⟩ := (bind_ok_iff _ _ _).mp h
  have namesVal : names.val = List.replicate n.val core.num.U32.MAX := by
    have := BeamcProofs.Frontend.of_spec (alloc.vec.Vec.resize_spec _ _ _ _ rfl) hnames
    simpa [alloc.vec.Vec.new, List.resize] using this
  have r := entry_names_loop_inv _ names 0#usize nv rfl h ?_
  · refine ⟨r.1.trans ?_, r.2⟩
    rw [namesVal, List.length_replicate, ← Result.ok_injective hn]
  intro l v at'
  rw [namesVal, List.getElem?_replicate] at at'
  split at at'
  · left
    exact ⟨(Option.some.inj at').symm, fun i lt => absurd lt (by simp)⟩
  · simp at at'

/-- **What `validate_module` guarantees of an export** (given that each label is defined once): it
points at the entry label after a `func_info` of its arity, and that `func_info`'s name (when an atom)
has the export's name. -/
theorem validated_export_entry {m : BeamModule} (hv : beam.validate.validate_module m = ok (.Ok ()))
    (unique : ∀ (i j : Usize) (l : U32), beam.validate.label_of m i = ok (some l) →
      beam.validate.label_of m j = ok (some l) → i = j)
    {e : ExportEntry} (mem : e ∈ m.exports.val) :
    ∃ (i : Usize) (ins : BeamInstr) (n : U64) (i1 : Usize) (l : U32),
      m.code.val[i.val]? = some ins ∧ ins.opcode = beam.opcodes.OP_FUNC_INFO ∧
      ins.args.val[2]? = some (.Unsigned n) ∧ i1.val = i.val + 1 ∧
      beam.validate.label_of m i1 = ok (some l) ∧ l.val = e.label.val ∧
      (UScalar.cast .U32 n).val = e.arity.val ∧
      ∀ a : U32, ins.args.val[1]? = some (.Atom a) → m.atoms.val[a.val]? = m.atoms.val[e.fun_atom.val]? := by
  obtain ⟨ea, table, eaLen, entries, conf⟩ := validate_exports hv
  have ie := entries e mem
  unfold beam.validate.is_entry at ie
  obtain ⟨li, hli, ie⟩ := (bind_ok_iff _ _ _).mp ie
  have liv : li.val = e.label.val := by rw [← Result.ok_injective hli]; exact cast_u32_usize _
  dsimp only at ie
  split at ie
  · rename_i inside
    have insideV : e.label.val < ea.val.length := by
      have : li.val < (Slice.len (alloc.vec.Vec.deref ea)).val := inside
      rw [Slice.len_val] at this; simp [Slice.length] at this; omega
    obtain ⟨i2, hi2, ie⟩ := (bind_ok_iff _ _ _).mp ie
    obtain ⟨i3, hi3, ie⟩ := (bind_ok_iff _ _ _).mp ie
    obtain ⟨h3, i3eq⟩ := slice_index_ok hi3
    obtain ⟨i4, hi4, ie⟩ := (bind_ok_iff _ _ _).mp ie
    obtain ⟨i5, hi5, ie⟩ := (bind_ok_iff _ _ _).mp ie
    obtain ⟨i6, hi6, ie⟩ := (bind_ok_iff _ _ _).mp ie
    have eqv : i4 = i6 := by simpa using Result.ok_injective ie
    have i2v : i2.val = e.label.val := by rw [← Result.ok_injective hi2]; exact cast_u32_usize _
    have i4v : i4.val = i3.val := by
      rw [← Result.ok_injective hi4]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    have i5v : i5.val = e.arity.val := by
      rw [← Result.ok_injective hi5]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    have sum := UScalar.add_equiv i5 1#u64
    rw [hi6] at sum
    simp at sum
    have i6v : i6.val = i5.val + 1 := by omega
    have vAt : ea.val[e.label.val]? = some i3 := by
      have : (alloc.vec.Vec.deref ea).val[i2.val]? = some i3 := by
        rw [i3eq]; exact List.getElem?_eq_getElem h3
      simpa [i2v] using this
    have i3v : i3.val = e.arity.val + 1 := by rw [← i4v, eqv, i6v, i5v]
    have vne : i3 ≠ 0#u32 := by
      intro z
      have : i3.val = 0 := by rw [z]; rfl
      omega
    obtain ⟨i, ins, n, i1, l', insAt, op, arg2, next, lab, l'v, val, -⟩ := table e.label.val i3 vAt vne
    obtain ⟨insIn, rfl⟩ := vec_index_ok insAt
    have nextV := add_one_val next
    have valSum := UScalar.add_equiv (UScalar.cast .U32 n) 1#u32
    rw [val] at valSum
    obtain ⟨_, cv, _⟩ := valSum
    have one : (1#u32).val = 1 := rfl
    refine ⟨i, m.code.val[i.val], n, i1, l', List.getElem?_eq_getElem insIn, op, ?_, nextV, lab, l'v,
      by omega, fun a hA => ?_⟩
    · obtain ⟨arg2In, arg2Eq⟩ := vec_index_ok arg2
      simpa using (List.getElem?_eq_getElem arg2In).trans (congrArg some arg2Eq.symm)
    · -- the entry-name table at the label is this `func_info`'s name
      obtain ⟨ids, nv, hname, hnv, named⟩ := conformance_exports conf
      obtain ⟨nvLen, spec⟩ := entry_names_spec hnv
      obtain ⟨own, ownIn, _, w, idsOwn, idsFa⟩ := named e mem
      have labelIn : e.label.val < nv.val.length := by rw [nvLen, ← eaLen]; exact insideV
      have nvAt := ownIn labelIn
      have here : EntryAt m i.val e.label.val a :=
        ⟨_, List.getElem?_eq_getElem insIn, op, hA, i1, l', nextV, lab, l'v⟩
      rcases spec e.label.val own nvAt with ⟨_, none⟩ | ⟨i', e'⟩
      · exact absurd here (none i.val a)
      · obtain ⟨ins', ins'At, _, arg1', j1, l2, j1v, lab2, l2v⟩ := e'
        have ll : l2 = l' := UScalar.eq_of_val_eq (l2v.trans l'v.symm)
        subst ll
        have jj := unique j1 i1 l2 lab2 lab
        subst jj
        have ii : i' = i.val := by omega
        subst ii
        rw [List.getElem?_eq_getElem insIn] at ins'At
        obtain rfl := Option.some.inj ins'At
        rw [hA] at arg1'
        have := Option.some.inj arg1'
        injection this with aOwn
        subst aOwn
        have same := NameIds.name_ids_same hname a.val e.fun_atom.val w idsOwn idsFa
        simpa using same
  · simp at ie

end BeamcProofs.Frontend
