import BeamcProofs.Top.DecodeProj
import BeamcProofs.Frontend.ConformanceUnique
import BeamcProofs.Frontend.DecodeLiterals

/-!
**`FUNT-TABLES-DECODED`.** A module `decode_module` returns has distinct lambda indices and distinct
lambda labels: `decode_module` ends with `validate_module` (`decode_module_validated`), which accepts
only after `check_conformance` (`validate_module_conformance`), whose `fun_index_keys` /
`first_repeated_key` and `first_shared_fun_label` checks give the two `Nodup`s
(`check_conformance_unique`). So `tablesAccepted` holds with a non-empty FunT
(`tablesAccepted_of_decoded`), not only in the narrow case (`tablesAccepted_of_narrow`,
`narrow.funsEmpty`).
-/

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

end BeamcProofs.Top.DecodeProj
