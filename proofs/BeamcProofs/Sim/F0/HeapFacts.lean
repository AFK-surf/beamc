/-
The three heap facts the F0 template lemmas take as named premises (`HopOk`'s fields `hv`,
`functional`, `notNonValue`, `Sim/F0/HopRows.lean`; `F0-WITNESS-OPEN`), as theorems whose types are
the fields' types verbatim:

* `f0_hv : HeapViewWriteOutside` (`Sim/F0/Moves.lean`) from `MachEv.heapView_write_outside`;
* `f0_functional : FullReprFunctional` (`Sim/F0/Return.lean`) from `FullRepr.functional`;
* `f0_notNonValue : FullReprNotNonValue` (`Sim/F0/Return.lean`) from `FullRepr.not_theNonValue`.

The lemmas are in `Sim/FullReprFacts.lean`; this file only states them in the premises' shapes, so
the composition (`f0_end_to_end`) can pass them instead of taking the premises as parameters.
-/
import BeamcProofs.Sim.F0.Moves
import BeamcProofs.Sim.F0.Return
import BeamcProofs.Sim.FullReprFacts

namespace BeamcProofs.Sim.F0

open BeamcProofs.Spec

/-- A store outside the young generation keeps the heap view. -/
theorem f0_hv : HeapViewWriteOutside :=
  fun _ _ _ _ _ _ mem proc heap noWrap outside =>
    MachEv.heapView_write_outside mem proc heap noWrap outside

/-- A word represents at most one value. -/
theorem f0_functional : FullReprFunctional :=
  fun _ _ _ _ r r' => FullRepr.functional r r'

/-- `THE_NON_VALUE` represents no value. -/
theorem f0_notNonValue : FullReprNotNonValue :=
  fun _ _ => FullRepr.not_theNonValue

end BeamcProofs.Sim.F0
