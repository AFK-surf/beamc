import BeamcProofs.Top.DecodeProj
import BeamcProofs.Frontend.ConformanceUnique
import BeamcProofs.Frontend.DecodeLiterals
import BeamcProofs.Top.LiftHopF0ExportChecks

/-!
**`FUNT-TABLES-DECODED`.** A module `decode_module` returns has distinct lambda indices and distinct
lambda labels: `decode_module` ends with `validate_module` (`decode_module_validated`), which accepts
only after `check_conformance` (`validate_module_conformance`), whose `fun_index_keys` /
`first_repeated_key` and `first_shared_fun_label` checks give the two `Nodup`s
(`check_conformance_unique`). So `tablesAccepted` holds with a non-empty FunT
(`tablesAccepted_of_decoded`), not only in the narrow case (`tablesAccepted_of_narrow`,
`narrow.funsEmpty`).

Every FunT entry also points to a function entry of its arity (`check_entry_tables`'
`first_bad_fun`): `validate_funs`, and `funs_entry_of_decoded` for a decoded module.
-/

namespace BeamcProofs.Frontend

open Aeneas Aeneas.Std Result beamc_core beam

/-- `first_bad_fun` reports no bad entry only if every lambda entry is a function entry of its
arity (`first_bad_export_loop_ok` for the FunT). -/
theorem first_bad_fun_loop_ok {t : Slice FunEntry} {ea : Slice Std.U32} :
    ∀ (k : Nat) (bad i : Usize) (out : Usize), t.val.length - i.val = k →
      beam.validate.first_bad_fun_loop t ea bad i = ok out → t.val.length ≤ out.val →
      bad.val = t.val.length →
      ∀ j e, i.val ≤ j → t.val[j]? = some e → beam.validate.is_entry ea e.label e.arity = ok true := by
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
    unfold beam.validate.first_bad_fun_loop at h
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨fe, hfe, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    obtain ⟨b, hb, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    have feAt : t.val[i.val]? = some fe := by
      obtain ⟨inside, eq⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hfe
      rw [eq]; exact List.getElem?_eq_getElem inside
    split at h
    · rename_i good
      obtain ⟨i1, hi1, h⟩ := (bind_tc_ok_iff _ _ _).mp h
      have next := add_one_val hi1
      rcases Nat.eq_or_lt_of_le hj with same | later
      · subst same
        rw [feAt] at at'
        obtain rfl := Option.some.inj at'
        rw [hb, good]
      · exact ih bad i1 out (by omega) h hout hbad j e (by omega) at'
    · exfalso
      unfold beam.validate.first_bad_fun_loop at h
      have hge : ¬ Slice.len t < Slice.len t := lt_irrefl _
      simp only [hge, ↓reduceIte] at h
      have e := Result.ok_injective h
      rw [← e] at hout
      have : i.val < t.val.length := by omega
      omega

/-- **`validate_module` accepts a module only if every FunT entry points to a function entry of
its arity** (`check_entry_tables`' `first_bad_fun`); `ea` is the entry-arity table of
`validate_exports`. -/
theorem validate_funs {m : BeamModule} (h : beam.validate.validate_module m = ok (.Ok ())) :
    ∃ ea : alloc.vec.Vec Std.U32, EntryTable m ea.val ∧
      ea.val.length = (UScalar.cast .Usize m.label_count).val ∧
      ∀ fe ∈ m.funs.val, beam.validate.is_entry (alloc.vec.Vec.deref ea) fe.label fe.arity = ok true := by
  unfold beam.validate.validate_module at h
  obtain ⟨r, hr, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  rcases branch_ok_cases hcf with ⟨ea, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · try dsimp only at h
    obtain ⟨r1, hr1, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    obtain ⟨cf1, hcf1, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    rcases branch_ok_cases hcf1 with ⟨v1, rfl, rfl⟩ | ⟨e1, rfl, rfl⟩
    · refine ⟨ea, (check_code_table hr).1, (check_code_table hr).2, ?_⟩
      unfold beam.validate.check_entry_tables at hr1
      obtain ⟨out, hout, hr1⟩ := (bind_tc_ok_iff _ _ _).mp hr1
      try dsimp only at hr1
      split at hr1
      · obtain ⟨_, _, hr1⟩ := (bind_tc_ok_iff _ _ _).mp hr1
        obtain ⟨_, _, hr1⟩ := (bind_tc_ok_iff _ _ _).mp hr1
        obtain ⟨_, _, hr1⟩ := (bind_tc_ok_iff _ _ _).mp hr1
        simp at hr1
      · obtain ⟨out1, hout1, hr1⟩ := (bind_tc_ok_iff _ _ _).mp hr1
        try dsimp only at hr1
        split at hr1
        · obtain ⟨_, _, hr1⟩ := (bind_tc_ok_iff _ _ _).mp hr1
          obtain ⟨_, _, hr1⟩ := (bind_tc_ok_iff _ _ _).mp hr1
          obtain ⟨_, _, hr1⟩ := (bind_tc_ok_iff _ _ _).mp hr1
          simp at hr1
        · obtain ⟨out2, hout2, hr1⟩ := (bind_tc_ok_iff _ _ _).mp hr1
          try dsimp only at hr1
          split at hr1
          · obtain ⟨_, _, hr1⟩ := (bind_tc_ok_iff _ _ _).mp hr1
            obtain ⟨_, _, hr1⟩ := (bind_tc_ok_iff _ _ _).mp hr1
            obtain ⟨_, _, hr1⟩ := (bind_tc_ok_iff _ _ _).mp hr1
            simp at hr1
          · rename_i notLess
            intro fe member
            obtain ⟨j, at'⟩ := List.mem_iff_getElem?.mp member
            unfold beam.validate.first_bad_fun at hout2
            have ge : m.funs.val.length ≤ out2.val := by
              have : ¬ out2.val < (alloc.vec.Vec.len m.funs).val := notLess
              rw [alloc.vec.Vec.len_val] at this
              simp only [alloc.vec.Vec.length] at this
              omega
            exact first_bad_fun_loop_ok _ (Slice.len (alloc.vec.Vec.deref m.funs)) 0#usize out2 rfl hout2
              (by simpa using ge) (by simp) j fe (by simp) (by simpa using at')
    · exact absurd h (from_residual_ne_ok _ _ _)
  · exact absurd h (from_residual_ne_ok _ _ _)

end BeamcProofs.Frontend

namespace BeamcProofs.Top.DecodeProj

open Aeneas Aeneas.Std Result beamc_core beam
open BeamcProofs.Frontend

/-- **The FunT keys of a decoded module are distinct** (`validate_module`'s `check_conformance`). -/
theorem funs_unique_of_decoded {bytes : Slice U8} {m : BeamModule}
    (decoded : beam.decode_module bytes = ok (.Ok m)) :
    (m.funs.val.map fun f => f.index.val).Nodup ∧ (m.funs.val.map fun f => f.label.val).Nodup := by
  have unique := ConformanceUnique.check_conformance_unique
    (ConformanceUnique.validate_module_conformance (decode_module_validated decoded))
  exact ⟨unique.2.1, unique.2.2.1⟩

/-- **`tablesAccepted` from its parts**, with any FunT: `tablesAccepted_of_narrow` without
`funsEmpty`. The lambda keys are distinct (`funs_unique_of_decoded` for a decoded module) and every
lambda's atom, label and free-variable count are in range. -/
theorem tablesAccepted_of_parts {m : BeamModule}
    (moduleAtom : m.atoms.val[0]? = some m.«name») (atomsUnique : m.atoms.val.Nodup)
    (labelsUnique : ((labels m).map Prod.fst).Nodup)
    (exportsUnique : (m.exports.val.map fun e => (e.fun_atom.val, e.arity.val)).Nodup)
    (funIdsUnique : (m.funs.val.map fun f => f.index.val).Nodup)
    (funLabelsUnique : (m.funs.val.map fun f => f.label.val).Nodup)
    (recordsEmpty : m.records.val = [])
    (imports : ∀ e ∈ m.imports.val, e.mod_atom.val < m.atoms.val.length ∧ e.fun_atom.val < m.atoms.val.length)
    (exportsIn : ∀ e ∈ m.exports.val, e.fun_atom.val < m.atoms.val.length ∧ (target m e.label.val).isSome)
    (funsIn : ∀ e ∈ m.funs.val, e.fun_atom.val < m.atoms.val.length ∧ (target m e.label.val).isSome ∧
      e.num_free.val ≤ e.arity.val) :
    tablesAccepted m = true := by
  have imps : m.imports.val.all
      (fun e => e.mod_atom.val < m.atoms.length && e.fun_atom.val < m.atoms.length) = true := by
    apply List.all_eq_true.mpr
    intro e em
    have := imports e em
    simp only [alloc.vec.Vec.length] at *
    simp [this.1, this.2]
  have exps : m.exports.val.all
      (fun e => e.fun_atom.val < m.atoms.length && (target m e.label.val).isSome) = true := by
    apply List.all_eq_true.mpr
    intro e em
    have := exportsIn e em
    simp only [alloc.vec.Vec.length] at *
    simp [this.1, this.2]
  have funs : m.funs.val.all (fun e => e.fun_atom.val < m.atoms.length && (target m e.label.val).isSome &&
      e.num_free.val ≤ e.arity.val) = true := by
    apply List.all_eq_true.mpr
    intro e em
    have := funsIn e em
    simp only [alloc.vec.Vec.length] at *
    simp [this.1, this.2.1, this.2.2]
  unfold tablesAccepted
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨moduleAtom, atomsUnique⟩, labelsUnique⟩, exportsUnique⟩, funIdsUnique⟩,
    funLabelsUnique⟩, by simp [recordsEmpty]⟩, imps⟩, exps⟩, funs⟩, by simp [recordsEmpty]⟩

/-- **`tablesAccepted` for a decoded module** with any FunT: the lambda keys come from
`validate_module` (`funs_unique_of_decoded`); the other parts as in `tablesAccepted_of_parts`. -/
theorem tablesAccepted_of_decoded {bytes : Slice U8} {m : BeamModule}
    (decoded : beam.decode_module bytes = ok (.Ok m))
    (moduleAtom : m.atoms.val[0]? = some m.«name») (atomsUnique : m.atoms.val.Nodup)
    (labelsUnique : ((labels m).map Prod.fst).Nodup)
    (exportsUnique : (m.exports.val.map fun e => (e.fun_atom.val, e.arity.val)).Nodup)
    (recordsEmpty : m.records.val = [])
    (imports : ∀ e ∈ m.imports.val, e.mod_atom.val < m.atoms.val.length ∧ e.fun_atom.val < m.atoms.val.length)
    (exportsIn : ∀ e ∈ m.exports.val, e.fun_atom.val < m.atoms.val.length ∧ (target m e.label.val).isSome)
    (funsIn : ∀ e ∈ m.funs.val, e.fun_atom.val < m.atoms.val.length ∧ (target m e.label.val).isSome ∧
      e.num_free.val ≤ e.arity.val) :
    tablesAccepted m = true :=
  tablesAccepted_of_parts moduleAtom atomsUnique labelsUnique exportsUnique (funs_unique_of_decoded decoded).1
    (funs_unique_of_decoded decoded).2 recordsEmpty imports exportsIn funsIn

/-- **Every FunT entry of a decoded module points to a function entry of its arity**
(`validate_funs` after `decode_module_validated`): the Lean side of Rust's `first_bad_fun`. -/
theorem funs_entry_of_decoded {bytes : Slice U8} {m : BeamModule}
    (decoded : beam.decode_module bytes = ok (.Ok m)) :
    ∃ ea : alloc.vec.Vec Std.U32, EntryTable m ea.val ∧
      ea.val.length = (UScalar.cast .Usize m.label_count).val ∧
      ∀ fe ∈ m.funs.val, beam.validate.is_entry (alloc.vec.Vec.deref ea) fe.label fe.arity = ok true :=
  validate_funs (decode_module_validated decoded)

end BeamcProofs.Top.DecodeProj
