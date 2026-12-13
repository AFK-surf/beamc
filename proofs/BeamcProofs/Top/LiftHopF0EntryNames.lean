import BeamcProofs.Top.LiftHopF0ExportChecks
import BeamcProofs.Lift.AtomTable

/-! **`entry_names` (Front C, `EXPORT-ENTRY-F0`).** The name table `check_conformance` compares
exports against: each entry label holds the name atom of a `func_info` it follows, and every such
`func_info` (with an atom name and the label in range) wrote its label's entry. -/

namespace BeamcProofs.Frontend

open Aeneas Aeneas.Std Result beamc_core beam
open BeamcProofs.Lift.AtomTable (bind_ok_iff add_one_val vec_index_ok vec_index_mut_ok cast_u32_usize)

/-- The `func_info` at code position `i` names atom `v`, and the label after it is `l`. -/
def EntryAt (m : BeamModule) (i l : Nat) (v : U32) : Prop :=
  ∃ ins, m.code.val[i]? = some ins ∧ ins.opcode = beam.opcodes.OP_FUNC_INFO ∧
    ins.args.val[1]? = some (.Atom v) ∧
    ∃ (i1 : Usize) (l' : U32), i1.val = i + 1 ∧ beam.validate.label_of m i1 = ok (some l') ∧ l'.val = l

/-- The invariant of `entry_names`: an entry is either untouched (and no `func_info` before the
cursor targets it) or written by a `func_info` before the cursor. -/
def NamesInv (m : BeamModule) (names : List U32) (cur : Nat) : Prop :=
  ∀ (l : Nat) (v : U32), names[l]? = some v →
    (v = core.num.U32.MAX ∧ ∀ i < cur, ∀ w, ¬ EntryAt m i l w) ∨ ∃ i < cur, EntryAt m i l v

theorem label_of_none_past {m : BeamModule} {i1 : Usize} {l : U32}
    (h : beam.validate.label_of m i1 = ok (some l)) : i1.val < m.code.val.length := by
  unfold beam.validate.label_of at h
  dsimp only at h
  split at h
  · rename_i lt
    have : i1.val < (alloc.vec.Vec.len m.code).val := lt
    rw [alloc.vec.Vec.len_val] at this
    simpa [alloc.vec.Vec.length] using this
  · simp at h

set_option maxHeartbeats 1000000 in
/-- The loop of `entry_names` keeps `NamesInv`; at its end every `func_info` has been seen. -/
theorem entry_names_loop_inv {m : BeamModule} :
    ∀ (K : Nat) (names : alloc.vec.Vec U32) (i4 : Usize) (out : alloc.vec.Vec U32),
      m.code.val.length - i4.val = K →
      beam.validate.entry_names_loop m.name m.atoms m.exports m.imports m.funs m.literals m.records
        m.lines m.type_chunk m.code m.max_opcode m.label_count m.function_count m.locals m.strings
        m.line_files m.meta_chunk m.attr_chunk m.cinf_chunk m.on_load m.nifs m.code_format names i4 =
          ok out →
      NamesInv m names.val i4.val →
      out.val.length = names.val.length ∧ ∀ (l : Nat) (v : U32), out.val[l]? = some v →
        (v = core.num.U32.MAX ∧ ∀ i w, ¬ EntryAt m i l w) ∨ ∃ i, EntryAt m i l v := by
  intro K
  induction K with
  | zero =>
    intro names i4 out hK h inv
    unfold beam.validate.entry_names_loop at h
    obtain ⟨i5, hi5, h⟩ := (bind_ok_iff _ _ _).mp h
    have n5 := add_one_val hi5
    have hge : ¬ i5 < alloc.vec.Vec.len m.code := by
      intro lt
      have : i5.val < (alloc.vec.Vec.len m.code).val := lt
      rw [alloc.vec.Vec.len_val] at this; simp only [alloc.vec.Vec.length] at this; omega
    simp only [hge, ↓reduceIte] at h
    obtain rfl := Result.ok_injective h
    refine ⟨rfl, fun l v at' => ?_⟩
    rcases inv l v at' with ⟨hmax, none⟩ | ⟨i, _, e⟩
    · left
      refine ⟨hmax, fun i w e => ?_⟩
      rcases Nat.lt_or_ge i i4.val with lt | ge
      · exact none i lt w e
      · obtain ⟨_, _, _, _, i1, _, i1v, lab, _⟩ := e
        have := label_of_none_past lab
        omega
    · exact .inr ⟨i, e⟩
  | succ K ih =>
    intro names i4 out hK h inv
    unfold beam.validate.entry_names_loop at h
    obtain ⟨i5, hi5, h⟩ := (bind_ok_iff _ _ _).mp h
    have n5 := add_one_val hi5
    dsimp only at h
    split at h
    · rename_i lt
      obtain ⟨bi, hbi, h⟩ := (bind_ok_iff _ _ _).mp h
      obtain ⟨biIn, rfl⟩ := vec_index_ok hbi
      obtain ⟨names1, hn1, h⟩ := (bind_ok_iff _ _ _).mp h
      -- the step: `names1` either keeps `names` (no entry write at `i4`) or writes one entry
      have step : (names1 = names ∧ ∀ l w, l < names.val.length → ¬ EntryAt m i4.val l w) ∨
          ∃ l w, EntryAt m i4.val l w ∧ l < names.val.length ∧ names1.val = names.val.set l w := by
        have codeAt : m.code.val[i4.val]? = some m.code.val[i4.val] := List.getElem?_eq_getElem biIn
        split at hn1
        · rename_i isFi
          obtain ⟨ba, hba, hn1⟩ := (bind_ok_iff _ _ _).mp hn1
          obtain ⟨baIn, rfl⟩ := vec_index_ok hba
          have argAt : m.code.val[i4.val].args.val[1]? = some m.code.val[i4.val].args.val[1] :=
            List.getElem?_eq_getElem baIn
          split at hn1
          case h_3 a heq =>
            obtain ⟨o1, ho1, hn1⟩ := (bind_ok_iff _ _ _).mp hn1
            have ho1' : beam.validate.label_of m i5 = ok o1 := ho1
            split at hn1
            · left
              refine ⟨(Result.ok_injective hn1).symm, fun l w _ e => ?_⟩
              obtain ⟨_, _, _, _, j1, l', j1v, lab, _⟩ := e
              have : j1 = i5 := UScalar.eq_of_val_eq (by omega)
              subst this
              rw [lab] at ho1'
              cases Result.ok_injective ho1'
            · rename_i l
              obtain ⟨i7, hi7, hn1⟩ := (bind_ok_iff _ _ _).mp hn1
              have i7v : i7.val = l.val := by rw [← Result.ok_injective hi7]; exact cast_u32_usize _
              try dsimp only at hn1
              split at hn1
              · rename_i inside
                obtain ⟨i9, hi9, hn1⟩ := (bind_ok_iff _ _ _).mp hn1
                have i9v : i9.val = l.val := by rw [← Result.ok_injective hi9]; exact cast_u32_usize _
                obtain ⟨⟨_, back⟩, hback, hn1⟩ := (bind_ok_iff _ _ _).mp hn1
                obtain ⟨_, backEq⟩ := vec_index_mut_ok hback
                right
                refine ⟨l.val, a, ⟨_, codeAt, isFi, by simpa using argAt.trans (congrArg some heq), i5, l, n5, ho1', rfl⟩, ?_, ?_⟩
                · have : i7.val < (alloc.vec.Vec.len names).val := inside
                  rw [alloc.vec.Vec.len_val] at this; simp only [alloc.vec.Vec.length] at this; omega
                · rw [← Result.ok_injective hn1, backEq, i9v]
              · rename_i outside
                left
                refine ⟨(Result.ok_injective hn1).symm, fun l2 w lt e => ?_⟩
                obtain ⟨_, _, _, _, j1, l', j1v, lab, l'v⟩ := e
                have : j1 = i5 := UScalar.eq_of_val_eq (by omega)
                subst this
                rw [lab] at ho1'
                obtain rfl := Option.some.inj (Result.ok_injective ho1')
                have : ¬ i7.val < (alloc.vec.Vec.len names).val := outside
                rw [alloc.vec.Vec.len_val] at this; simp only [alloc.vec.Vec.length] at this
                omega
          all_goals
            left
            refine ⟨(Result.ok_injective hn1).symm, fun l w _ e => ?_⟩
            obtain ⟨ins, insAt, _, argAt', _⟩ := e
            rw [codeAt] at insAt
            obtain rfl := Option.some.inj insAt
            simp_all
        · rename_i notFi
          left
          refine ⟨(Result.ok_injective hn1).symm, fun l w _ e => ?_⟩
          obtain ⟨ins, insAt, op, -⟩ := e
          rw [codeAt] at insAt
          obtain rfl := Option.some.inj insAt
          exact notFi op
      have names1Len : names1.val.length = names.val.length := by
        rcases step with ⟨rfl, _⟩ | ⟨_, _, _, _, set⟩
        · rfl
        · rw [set, List.length_set]
      have inv1 : NamesInv m names1.val i5.val := by
        intro l2 v2 at2
        rcases step with ⟨rfl, noWrite⟩ | ⟨l1, w1, e1, inside, set⟩
        · rcases inv l2 v2 at2 with ⟨hmax, none⟩ | ⟨i, lt, e⟩
          · left
            refine ⟨hmax, fun i lt w e => ?_⟩
            rcases Nat.lt_or_ge i i4.val with lt' | ge
            · exact none i lt' w e
            · have : i = i4.val := by omega
              subst this
              have inside2 : l2 < names1.val.length := (List.getElem?_eq_some_iff.mp at2).1
              exact noWrite l2 w inside2 e
          · exact .inr ⟨i, by omega, e⟩
        · rw [set, List.getElem?_set] at at2
          by_cases same : l1 = l2
          · rw [if_pos same] at at2
            subst same
            have : v2 = w1 := by
              simp at at2
              first | exact at2.symm | exact at2.2.symm
            subst this
            exact .inr ⟨i4.val, by omega, e1⟩
          · rw [if_neg same] at at2
            rcases inv l2 v2 at2 with ⟨hmax, none⟩ | ⟨i, lt, e⟩
            · left
              refine ⟨hmax, fun i lt w e => ?_⟩
              rcases Nat.lt_or_ge i i4.val with lt' | ge
              · exact none i lt' w e
              · have : i = i4.val := by omega
                subst this
                obtain ⟨_, a1, _, _, j1, l1', j1v, lab1, l1v⟩ := e1
                obtain ⟨_, a2, _, _, j2, l2', j2v, lab2, l2v⟩ := e
                have : j1 = j2 := UScalar.eq_of_val_eq (by omega)
                subst this
                rw [lab1] at lab2
                have := Option.some.inj (Result.ok_injective lab2)
                subst this
                exact same (l1v.symm.trans l2v)
            · exact .inr ⟨i, by omega, e⟩
      have r := ih names1 i5 out (by omega) h inv1
      exact ⟨r.1.trans names1Len, r.2⟩
    · rename_i ge
      obtain rfl := Result.ok_injective h
      refine ⟨rfl, fun l v at' => ?_⟩
      rcases inv l v at' with ⟨hmax, none⟩ | ⟨i, _, e⟩
      · left
        refine ⟨hmax, fun i w e => ?_⟩
        rcases Nat.lt_or_ge i i4.val with lt | ge'
        · exact none i lt w e
        · obtain ⟨_, _, _, _, i1, _, i1v, lab, _⟩ := e
          have := label_of_none_past lab
          have : ¬ i5.val < (alloc.vec.Vec.len m.code).val := ge
          rw [alloc.vec.Vec.len_val] at this; simp only [alloc.vec.Vec.length] at this
          omega
      · exact .inr ⟨i, e⟩

end BeamcProofs.Frontend
