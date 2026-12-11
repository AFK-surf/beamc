/-
F0 row 24' (rule R10): the F0 run's link table and the runtime's ids of the caller-sensitive
atoms. beamrt registers the image's atom table at ids from 0 (`register_program`,
`crates/beamrt/src/program.rs:408` / `:413`)
and interns any other name after it (`crates/beamrt/src/atom.rs`), so its id for an atom is the
atom's index in the table when the table has it and an id past the table otherwise: the
`FullSsa.AtomIdAgrees` shape `NativeModel.InternedAtomsAgree` asks for. Stated on `RunData.f0Link`
(`names := stF0.core.atom_table.val`). Not an R10 witness of `InternedAtomsAgree`: `f0_interned` is a
general lemma at the F0 table; that beamrt gives these ids is `META-LOAD` trust (`interned_of_loader`'s
premise `ids`). Outside the `Top` closure.
-/
import BeamcProofs.Top.F0.RunData

namespace BeamcProofs.Top.F0.InternedAtoms

open BeamcProofs.Spec
open BeamcProofs.Top.F0.RunData

/-- The id a loader that registers `table` first gives `atom`: its index, or the next id past the
table (`List.idxOf` is the length when `atom` is absent). -/
theorem atomIdAgrees_idxOf (table : List String) (atom : String) :
    FullSsa.AtomIdAgrees table (table.idxOf atom) atom := by
  induction table with
  | nil => exact .inr ⟨by simp, by simp⟩
  | cons head tail ih =>
    by_cases same : head = atom
    · subst same
      exact .inl (by simp)
    · rw [List.idxOf_cons_ne _ same]
      rcases ih with found | ⟨absent, past⟩
      · exact .inl (by simpa using found)
      · exact .inr ⟨by simp [absent, Ne.symm same], by simp; omega⟩

/-- A runtime model whose ids are the loader's meets `InternedAtomsAgree`. -/
theorem interned_of_loader {St World : Type} {model : NativeModel St World}
    (ids : model.runtime.atoms =
      ⟨model.link.names.idxOf "erlang", model.link.names.idxOf "load_nif"⟩) :
    model.InternedAtomsAgree := by
  unfold NativeModel.InternedAtomsAgree
  rw [ids]
  exact ⟨atomIdAgrees_idxOf _ _, atomIdAgrees_idxOf _ _⟩

/-- On the F0 run: the loader's ids for `erlang` / `load_nif` agree with `f0Link`. -/
theorem f0_interned :
    FullSsa.AtomIdAgrees f0Link.names (f0Link.names.idxOf "erlang") "erlang" ∧
      FullSsa.AtomIdAgrees f0Link.names (f0Link.names.idxOf "load_nif") "load_nif" :=
  ⟨atomIdAgrees_idxOf _ _, atomIdAgrees_idxOf _ _⟩

/-- `f0` calls `erlang:get_module_info/1,2`: the F0 table has `erlang` at 25, so the runtime's id
for it is the table's (the left disjunct), not one past it. -/
theorem f0_erlang_id : f0Link.names.idxOf "erlang" = 25 := by
  decide

/-- The F0 table (35 names) has no `load_nif`: the loader's id for it is 35, past the table. -/
theorem f0_load_nif_id : f0Link.names.idxOf "load_nif" = 35 := by
  decide

/-- The atom table does not change from the lifter to selection on the F0 run (`lower_rt` and
selection copy it): the step from `ATOMS-ENCODED`'s `st.core` to `check_atoms`' `st.mach`. -/
theorem f0_atoms_core_mach : stF0.mach.atom_table = stF0.core.atom_table :=
  rfl

/-- The `linkTable` argument of `RunTrace.sound` on the F0 run. -/
theorem f0_linkTable : f0Link.names = stF0.core.atom_table.val :=
  rfl

end BeamcProofs.Top.F0.InternedAtoms
