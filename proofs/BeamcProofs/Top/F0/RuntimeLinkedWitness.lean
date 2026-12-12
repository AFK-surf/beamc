import BeamcProofs.Top.Pipeline
import BeamcProofs.Sim.BeamToSsa.LiftFixtureData

/-!
# Witnesses for `InternedAtomsAgree` and the relaxed `LoaderAtomsAgree` (rule R10)

The premise `NativeModel.InternedAtomsAgree` and the relaxed `FullSsa.Program.LoaderAtomsAgree`
are both `FullSsa.AtomIdAgrees` on the two caller-sensitive atoms. Both disjuncts are met by
real atom tables:
* `echoAtoms`, the atom table the lifter builds for the echo fixture (`LiftFixtureData`), names
  `erlang` at 25 and `load_nif` at 33: the runtime registers the program table first
  (`register_static_program_atoms`), so its ids for both are the table's (left disjuncts);
* the same module without the `load_nif` call has the table `echoAtoms.take 33` (the 25
  well-known atoms, the 7 lifter seeds and `m`, `f`): `erlang` is still at 25, and beamrt
  interns `load_nif` lazily after the 33 registered atoms, at id 33, past the table (right
  disjunct).
-/

namespace BeamcProofs.Top.RuntimeLinkedWitness

open BeamcProofs.Spec
open BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture (echoAtoms)

/-- A model whose linked table and runtime ids are given meets the premise when the table and
ids do. -/
theorem interned_of {St World : Type} {model : NativeModel St World} {table : List String}
    {erlang loadNif : Nat} (names : model.link.names = table)
    (ids : model.runtime.atoms = ⟨erlang, loadNif⟩)
    (atomNames : model.runtime.atomNames = table)
    (agrees : FullSsa.AtomIdAgrees table erlang "erlang" ∧
      FullSsa.AtomIdAgrees table loadNif "load_nif") :
    model.InternedAtomsAgree := by
  unfold NativeModel.InternedAtomsAgree
  rw [names, ids]
  exact ⟨agrees.1, agrees.2, atomNames⟩

/-- The echo program mentions `load_nif`: both ids are the table's. -/
theorem echo_agrees :
    FullSsa.AtomIdAgrees echoAtoms 25 "erlang" ∧ FullSsa.AtomIdAgrees echoAtoms 33 "load_nif" :=
  ⟨Or.inl rfl, Or.inl rfl⟩

/-- Without `load_nif` the runtime's id for it lies past the table. -/
theorem no_load_nif_agrees :
    FullSsa.AtomIdAgrees (echoAtoms.take 33) 25 "erlang" ∧
      FullSsa.AtomIdAgrees (echoAtoms.take 33) 33 "load_nif" :=
  ⟨Or.inl rfl, Or.inr ⟨by decide, by decide⟩⟩

/-- The relaxed `LoaderAtomsAgree` holds for both programs' tables. -/
example (blocks : Nat → Array FullSsa.Block) (exports : FullMachine.Exports) :
    ({ blocks, exports, atomTable := echoAtoms.take 33 } : FullSsa.Program).LoaderAtomsAgree
      ⟨25, 33⟩ :=
  no_load_nif_agrees

end BeamcProofs.Top.RuntimeLinkedWitness
