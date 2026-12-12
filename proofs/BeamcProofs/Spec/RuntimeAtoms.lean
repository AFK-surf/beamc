/-
**The runtime's well-known atoms agree with the linked atom table.** One program-independent
clause on a `Runtime` and the linked table `table`: every atom id the runtime model carries as a
field (`Runtime.atoms`, `tryClauseAtom`, `exceptionExitAtom`, `infinityAtom`, `timeoutValueAtom`,
`allAtom`, `badfieldAtom`, `novalueAtom`) is the id of that atom's name in `table`, or lies past the
table when the table does not name it (`FullSsa.AtomIdAgrees`). The runtime loader interns these
names after the table (`META-RT`); this is the single statement of it, used by the generic lift
hop's `Setting` and by the native model's `InternedAtomsAgree`.
-/
import BeamcProofs.Spec.FullSsaSpec

namespace BeamcProofs.Spec

open FullSsa (AtomIdAgrees)

/-- Every well-known atom field of `runtime` agrees with `table` (one named field per runtime
field). -/
structure RuntimeAtomsAgree {World : Type} (table : List String) (runtime : Runtime World) : Prop where
  erlang : AtomIdAgrees table runtime.atoms.erlang "erlang"
  loadNif : AtomIdAgrees table runtime.atoms.loadNif "load_nif"
  tryClause : AtomIdAgrees table runtime.tryClauseAtom "try_clause"
  exceptionExit : AtomIdAgrees table runtime.exceptionExitAtom "EXIT"
  infinity : AtomIdAgrees table runtime.infinityAtom "infinity"
  timeoutValue : AtomIdAgrees table runtime.timeoutValueAtom "timeout_value"
  all : AtomIdAgrees table runtime.allAtom "all"
  badfield : AtomIdAgrees table runtime.badfieldAtom "badfield"
  novalue : AtomIdAgrees table runtime.novalueAtom "novalue"
  /-- The runtime reads the pure-BIF table (`Spec/PureBif.lean`) through `table`. -/
  names : runtime.atomNames = table

end BeamcProofs.Spec
