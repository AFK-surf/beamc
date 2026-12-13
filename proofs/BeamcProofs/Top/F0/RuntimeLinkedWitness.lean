import BeamcProofs.Top.Pipeline
import BeamcProofs.Sim.BeamToSsa.LiftFixtureData

/-!
# Witnesses for `InternedAtomsAgree` and the relaxed `LoaderAtomsAgree` (rule R10)

The premise `NativeModel.InternedAtomsAgree` is `Spec.RuntimeAtomsAgree` at the linked table:
`FullSsa.AtomIdAgrees` on each of the runtime model's nine well-known atom fields. The relaxed
`FullSsa.Program.LoaderAtomsAgree` is its first two fields. Both disjuncts are met by real atom
tables:
* `echoAtoms`, the atom table the lifter builds for the echo fixture (`LiftFixtureData`), names
  `erlang` at 25, `try_clause` at 27, `all` at 28 and `load_nif` at 33: the runtime registers the
  program table first (`register_static_program_atoms`), so its ids for these are the table's
  (left disjuncts); `EXIT`, `infinity`, `timeout_value`, `badfield` and `novalue` are not in it,
  and beamrt interns them lazily after the 34 registered atoms (ids 34 to 38 here), past the
  table (right disjuncts);
* the same module without the `load_nif` call has the table `echoAtoms.take 33` (the 25
  well-known atoms, the 7 lifter seeds and `m`, `f`): `load_nif` too is then interned past the
  table, at id 33.
-/

namespace BeamcProofs.Top.RuntimeLinkedWitness

open BeamcProofs.Spec
open BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture (echoAtoms)

/-- A model whose linked table is given meets the premise when its runtime agrees with that
table. -/
theorem interned_of {St World : Type} {model : NativeModel St World} {table : List String}
    (names : model.link.names = table) (agrees : RuntimeAtomsAgree table model.runtime) :
    model.InternedAtomsAgree := by
  unfold NativeModel.InternedAtomsAgree
  rw [names]
  exact agrees

/-- The echo program mentions `load_nif`: the ids of the atoms it names are the table's, the
others lie past it. -/
theorem echo_agrees {World : Type} (runtime : Runtime World)
    (atoms : runtime.atoms = ⟨25, 33⟩) (tryClause : runtime.tryClauseAtom = 27)
    (exceptionExit : runtime.exceptionExitAtom = 34) (infinity : runtime.infinityAtom = 35)
    (timeoutValue : runtime.timeoutValueAtom = 36) (all : runtime.allAtom = 28)
    (badfield : runtime.badfieldAtom = 37) (novalue : runtime.novalueAtom = 38)
    (atomNames : runtime.atomNames = echoAtoms) :
    RuntimeAtomsAgree echoAtoms runtime where
  erlang := by rw [atoms]; exact Or.inl rfl
  loadNif := by rw [atoms]; exact Or.inl rfl
  tryClause := by rw [tryClause]; exact Or.inl rfl
  exceptionExit := by rw [exceptionExit]; exact Or.inr ⟨by decide, by decide⟩
  infinity := by rw [infinity]; exact Or.inr ⟨by decide, by decide⟩
  timeoutValue := by rw [timeoutValue]; exact Or.inr ⟨by decide, by decide⟩
  all := by rw [all]; exact Or.inl rfl
  badfield := by rw [badfield]; exact Or.inr ⟨by decide, by decide⟩
  novalue := by rw [novalue]; exact Or.inr ⟨by decide, by decide⟩
  names := atomNames

/-- Without `load_nif` the runtime's id for it lies past the table too. -/
theorem no_load_nif_agrees {World : Type} (runtime : Runtime World)
    (atoms : runtime.atoms = ⟨25, 33⟩) (tryClause : runtime.tryClauseAtom = 27)
    (exceptionExit : runtime.exceptionExitAtom = 34) (infinity : runtime.infinityAtom = 35)
    (timeoutValue : runtime.timeoutValueAtom = 36) (all : runtime.allAtom = 28)
    (badfield : runtime.badfieldAtom = 37) (novalue : runtime.novalueAtom = 38)
    (atomNames : runtime.atomNames = echoAtoms.take 33) :
    RuntimeAtomsAgree (echoAtoms.take 33) runtime where
  erlang := by rw [atoms]; exact Or.inl rfl
  loadNif := by rw [atoms]; exact Or.inr ⟨by decide, by decide⟩
  tryClause := by rw [tryClause]; exact Or.inl rfl
  exceptionExit := by rw [exceptionExit]; exact Or.inr ⟨by decide, by decide⟩
  infinity := by rw [infinity]; exact Or.inr ⟨by decide, by decide⟩
  timeoutValue := by rw [timeoutValue]; exact Or.inr ⟨by decide, by decide⟩
  all := by rw [all]; exact Or.inl rfl
  badfield := by rw [badfield]; exact Or.inr ⟨by decide, by decide⟩
  novalue := by rw [novalue]; exact Or.inr ⟨by decide, by decide⟩
  names := atomNames

/-- The relaxed `LoaderAtomsAgree`'s two clauses on the table without `load_nif`. -/
theorem loader_no_load_nif :
    FullSsa.AtomIdAgrees (echoAtoms.take 33) 25 "erlang" ∧
      FullSsa.AtomIdAgrees (echoAtoms.take 33) 33 "load_nif" :=
  ⟨Or.inl rfl, Or.inr ⟨by decide, by decide⟩⟩

/-- The relaxed `LoaderAtomsAgree` holds for both programs' tables. -/
example (blocks : Nat → Array FullSsa.Block) (exports : FullMachine.Exports) :
    ({ blocks, exports, atomTable := echoAtoms.take 33 } : FullSsa.Program).LoaderAtomsAgree
      ⟨25, 33⟩ :=
  loader_no_load_nif

end BeamcProofs.Top.RuntimeLinkedWitness
