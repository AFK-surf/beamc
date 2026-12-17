import BeamcProofs.Top.DecodeProj
import BeamcProofs.Frontend.ConformanceUnique
import BeamcProofs.Frontend.DecodeLiterals
import BeamcProofs.Top.LiftHopF0ExportChecks
import BeamcProofs.Lift.AtomTable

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

open BeamcProofs.Lift.AtomTable (bind_ok_iff slice_index_ok vec_index_ok cast_u32_usize) in
/-- **What `is_entry` against an entry-arity table means**: the label is the entry label after a
`func_info` whose arity argument `n` is the given arity (`n.val = arity.val`; `n ≤ 255` by `EntryTable`). -/
theorem entry_func_info_of_is_entry {m : BeamModule} {ea : alloc.vec.Vec Std.U32}
    (table : EntryTable m ea.val) {label arity : Std.U32}
    (ie : beam.validate.is_entry (alloc.vec.Vec.deref ea) label arity = ok true) :
    ∃ (i : Usize) (ins : BeamInstr) (n : Std.U64) (i1 : Usize) (l : Std.U32),
      m.code.val[i.val]? = some ins ∧ ins.opcode = beam.opcodes.OP_FUNC_INFO ∧
      ins.args.val[2]? = some (.Unsigned n) ∧ i1.val = i.val + 1 ∧
      beam.validate.label_of m i1 = ok (some l) ∧ l.val = label.val ∧
      n.val = arity.val := by
  unfold beam.validate.is_entry at ie
  obtain ⟨li, hli, ie⟩ := (bind_ok_iff _ _ _).mp ie
  dsimp only at ie
  split at ie
  · obtain ⟨i2, hi2, ie⟩ := (bind_ok_iff _ _ _).mp ie
    obtain ⟨i3, hi3, ie⟩ := (bind_ok_iff _ _ _).mp ie
    obtain ⟨h3, i3eq⟩ := slice_index_ok hi3
    obtain ⟨i4, hi4, ie⟩ := (bind_ok_iff _ _ _).mp ie
    obtain ⟨i5, hi5, ie⟩ := (bind_ok_iff _ _ _).mp ie
    obtain ⟨i6, hi6, ie⟩ := (bind_ok_iff _ _ _).mp ie
    have eqv : i4 = i6 := by simpa using Result.ok_injective ie
    have i2v : i2.val = label.val := by rw [← Result.ok_injective hi2]; exact cast_u32_usize _
    have i4v : i4.val = i3.val := by
      rw [← Result.ok_injective hi4]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    have i5v : i5.val = arity.val := by
      rw [← Result.ok_injective hi5]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    have sum := UScalar.add_equiv i5 1#u64
    rw [hi6] at sum
    simp at sum
    have i6v : i6.val = i5.val + 1 := by omega
    have vAt : ea.val[label.val]? = some i3 := by
      have : (alloc.vec.Vec.deref ea).val[i2.val]? = some i3 := by
        rw [i3eq]; exact List.getElem?_eq_getElem h3
      simpa [i2v] using this
    have i3v : i3.val = arity.val + 1 := by rw [← i4v, eqv, i6v, i5v]
    have vne : i3 ≠ 0#u32 := by
      intro z
      have : i3.val = 0 := by rw [z]; rfl
      omega
    obtain ⟨i, ins, n, i1, l', insAt, op, arg2, next, lab, l'v, val, small⟩ := table label.val i3 vAt vne
    have nSmall : n.val ≤ 255 := by
      have : n.val ≤ (255#u64).val := small
      simpa using this
    have castN : (UScalar.cast .U32 n).val = n.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    obtain ⟨insIn, rfl⟩ := vec_index_ok insAt
    have nextV := BeamcProofs.Lift.AtomTable.add_one_val next
    have valSum := UScalar.add_equiv (UScalar.cast .U32 n) 1#u32
    rw [val] at valSum
    obtain ⟨_, cv, _⟩ := valSum
    have one : (1#u32).val = 1 := rfl
    refine ⟨i, m.code.val[i.val], n, i1, l', List.getElem?_eq_getElem insIn, op, ?_, nextV, lab, l'v,
      by omega⟩
    obtain ⟨arg2In, arg2Eq⟩ := vec_index_ok arg2
    simpa using (List.getElem?_eq_getElem arg2In).trans (congrArg some arg2Eq.symm)
  · simp at ie

open BeamcProofs.Lift.AtomTable (bind_ok_iff slice_index_ok vec_index_ok cast_u32_usize) in
/-- `entry_func_info_of_is_entry` with the validator's arity bound (`EntryTable`: at most 255). -/
theorem entry_func_info_of_is_entry_small {m : BeamModule} {ea : alloc.vec.Vec Std.U32}
    (table : EntryTable m ea.val) {label arity : Std.U32}
    (ie : beam.validate.is_entry (alloc.vec.Vec.deref ea) label arity = ok true) :
    ∃ (i : Usize) (ins : BeamInstr) (n : Std.U64) (i1 : Usize) (l : Std.U32),
      m.code.val[i.val]? = some ins ∧ ins.opcode = beam.opcodes.OP_FUNC_INFO ∧
      ins.args.val[2]? = some (.Unsigned n) ∧ i1.val = i.val + 1 ∧
      beam.validate.label_of m i1 = ok (some l) ∧ l.val = label.val ∧
      n.val = arity.val ∧ n.val ≤ 255 := by
  unfold beam.validate.is_entry at ie
  obtain ⟨li, hli, ie⟩ := (bind_ok_iff _ _ _).mp ie
  dsimp only at ie
  split at ie
  · obtain ⟨i2, hi2, ie⟩ := (bind_ok_iff _ _ _).mp ie
    obtain ⟨i3, hi3, ie⟩ := (bind_ok_iff _ _ _).mp ie
    obtain ⟨h3, i3eq⟩ := slice_index_ok hi3
    obtain ⟨i4, hi4, ie⟩ := (bind_ok_iff _ _ _).mp ie
    obtain ⟨i5, hi5, ie⟩ := (bind_ok_iff _ _ _).mp ie
    obtain ⟨i6, hi6, ie⟩ := (bind_ok_iff _ _ _).mp ie
    have eqv : i4 = i6 := by simpa using Result.ok_injective ie
    have i2v : i2.val = label.val := by rw [← Result.ok_injective hi2]; exact cast_u32_usize _
    have i4v : i4.val = i3.val := by
      rw [← Result.ok_injective hi4]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    have i5v : i5.val = arity.val := by
      rw [← Result.ok_injective hi5]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    have sum := UScalar.add_equiv i5 1#u64
    rw [hi6] at sum
    simp at sum
    have i6v : i6.val = i5.val + 1 := by omega
    have vAt : ea.val[label.val]? = some i3 := by
      have : (alloc.vec.Vec.deref ea).val[i2.val]? = some i3 := by
        rw [i3eq]; exact List.getElem?_eq_getElem h3
      simpa [i2v] using this
    have i3v : i3.val = arity.val + 1 := by rw [← i4v, eqv, i6v, i5v]
    have vne : i3 ≠ 0#u32 := by
      intro z
      have : i3.val = 0 := by rw [z]; rfl
      omega
    obtain ⟨i, ins, n, i1, l', insAt, op, arg2, next, lab, l'v, val, small⟩ := table label.val i3 vAt vne
    have nSmall : n.val ≤ 255 := by
      have : n.val ≤ (255#u64).val := small
      simpa using this
    have castN : (UScalar.cast .U32 n).val = n.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    obtain ⟨insIn, rfl⟩ := vec_index_ok insAt
    have nextV := BeamcProofs.Lift.AtomTable.add_one_val next
    have valSum := UScalar.add_equiv (UScalar.cast .U32 n) 1#u32
    rw [val] at valSum
    obtain ⟨_, cv, _⟩ := valSum
    have one : (1#u32).val = 1 := rfl
    refine ⟨i, m.code.val[i.val], n, i1, l', List.getElem?_eq_getElem insIn, op, ?_, nextV, lab, l'v,
      by omega, nSmall⟩
    obtain ⟨arg2In, arg2Eq⟩ := vec_index_ok arg2
    simpa using (List.getElem?_eq_getElem arg2In).trans (congrArg some arg2Eq.symm)
  · simp at ie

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
`funsEmpty` (and with main's record declarations, `records_accepted`). The lambda keys are distinct (`funs_unique_of_decoded` for a decoded module) and every
lambda's atom, label and free-variable count are in range. -/
theorem tablesAccepted_of_parts {m : BeamModule}
    (moduleAtom : m.atoms.val[0]? = some m.«name») (atomsUnique : m.atoms.val.Nodup)
    (labelsUnique : ((labels m).map Prod.fst).Nodup)
    (exportsUnique : (m.exports.val.map fun e => (e.fun_atom.val, e.arity.val)).Nodup)
    (funIdsUnique : (m.funs.val.map fun f => f.index.val).Nodup)
    (funLabelsUnique : (m.funs.val.map fun f => f.label.val).Nodup)
    (recordNames : (m.records.val.map fun r => r.name_atom.val).Nodup)
    (recordsIn : m.records.val.all (fun e => e.name_atom.val < m.atoms.length &&
      e.field_atoms.length == e.field_defaults.length &&
      decide ((e.field_atoms.val.map (·.val)).Nodup) &&
      e.field_atoms.val.all (fun key => key.val < m.atoms.length) &&
      e.field_defaults.val.all (fun d => (d.map (referenceInBounds m (labels m))).getD true)) = true)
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
    funLabelsUnique⟩, recordNames⟩, imps⟩, exps⟩, funs⟩, recordsIn⟩

/-- **`tablesAccepted` for a decoded module** with any FunT: the lambda keys come from
`validate_module` (`funs_unique_of_decoded`); the other parts as in `tablesAccepted_of_parts`. -/
theorem tablesAccepted_of_decoded {bytes : Slice U8} {m : BeamModule}
    (decoded : beam.decode_module bytes = ok (.Ok m))
    (moduleAtom : m.atoms.val[0]? = some m.«name») (atomsUnique : m.atoms.val.Nodup)
    (labelsUnique : ((labels m).map Prod.fst).Nodup)
    (exportsUnique : (m.exports.val.map fun e => (e.fun_atom.val, e.arity.val)).Nodup)
    (recordNames : (m.records.val.map fun r => r.name_atom.val).Nodup)
    (recordsIn : m.records.val.all (fun e => e.name_atom.val < m.atoms.length &&
      e.field_atoms.length == e.field_defaults.length &&
      decide ((e.field_atoms.val.map (·.val)).Nodup) &&
      e.field_atoms.val.all (fun key => key.val < m.atoms.length) &&
      e.field_defaults.val.all (fun d => (d.map (referenceInBounds m (labels m))).getD true)) = true)
    (imports : ∀ e ∈ m.imports.val, e.mod_atom.val < m.atoms.val.length ∧ e.fun_atom.val < m.atoms.val.length)
    (exportsIn : ∀ e ∈ m.exports.val, e.fun_atom.val < m.atoms.val.length ∧ (target m e.label.val).isSome)
    (funsIn : ∀ e ∈ m.funs.val, e.fun_atom.val < m.atoms.val.length ∧ (target m e.label.val).isSome ∧
      e.num_free.val ≤ e.arity.val) :
    tablesAccepted m = true :=
  tablesAccepted_of_parts moduleAtom atomsUnique labelsUnique exportsUnique (funs_unique_of_decoded decoded).1
    (funs_unique_of_decoded decoded).2 recordNames recordsIn imports exportsIn funsIn

/-- **Every FunT entry of a decoded module points to a function entry of its arity**
(`validate_funs` after `decode_module_validated`): the Lean side of Rust's `first_bad_fun`. -/
theorem funs_entry_of_decoded {bytes : Slice U8} {m : BeamModule}
    (decoded : beam.decode_module bytes = ok (.Ok m)) :
    ∃ ea : alloc.vec.Vec Std.U32, EntryTable m ea.val ∧
      ea.val.length = (UScalar.cast .Usize m.label_count).val ∧
      ∀ fe ∈ m.funs.val, beam.validate.is_entry (alloc.vec.Vec.deref ea) fe.label fe.arity = ok true :=
  validate_funs (decode_module_validated decoded)

/-- **Every FunT entry of a decoded module names the entry label of a `func_info` of its arity**
(`funs_entry_of_decoded` through `entry_func_info_of_is_entry`). -/
theorem funs_func_info_of_decoded {bytes : Slice U8} {m : BeamModule}
    (decoded : beam.decode_module bytes = ok (.Ok m)) {fe : FunEntry} (mem : fe ∈ m.funs.val) :
    ∃ (i : Usize) (ins : BeamInstr) (n : Std.U64) (i1 : Usize) (l : Std.U32),
      m.code.val[i.val]? = some ins ∧ ins.opcode = beam.opcodes.OP_FUNC_INFO ∧
      ins.args.val[2]? = some (.Unsigned n) ∧ i1.val = i.val + 1 ∧
      beam.validate.label_of m i1 = ok (some l) ∧ l.val = fe.label.val ∧
      n.val = fe.arity.val := by
  obtain ⟨ea, table, _, entries⟩ := funs_entry_of_decoded decoded
  exact entry_func_info_of_is_entry table (entries fe mem)

end BeamcProofs.Top.DecodeProj
