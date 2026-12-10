/-
# Witness: a lagging template simulation (R10)

`TemplateSim` (and through `TemplateSim.sim` the lagging `RankedSimulationRel`) is satisfiable with
a non-empty lag: the shape of a tail BIF call, where the middle emits the BIF event on the call
edge and the return at its end, while the source emits both in its one final step. The instance on
a real compiled program is V2's F0 `simulates` (`Sim/MachEvLow.lean`, F0 ledger row 21); this
file is the closed-form check that the hypotheses are not vacuous. Outside the `Top` closure.
-/
import BeamcProofs.Refine.TemplateSim

namespace BeamcProofs.Top.Witness

open BeamcProofs.Spec
open BeamcProofs.Opt.FullPassSound (StepFn Segment eraseRuntimeEvents)

/-- The BIF event and the return of a tail BIF call. -/
def bifEv : Event := .evApply 1 1 []
def retEv : Event := .evReturn .nil
def fin : Final := .returned .nil

/-- The middle: the call edge from `0` emits the BIF event; `1` ends with the return. -/
def midEdge : Nat → Trace → Nat → Prop := fun m trace m' => m = 0 ∧ trace = [bifEv] ∧ m' = 1
def midEnds : Nat → Trace → Final → Prop := fun m output final => m = 1 ∧ output = [retEv] ∧ final = fin

/-- The source: one step emitting both. -/
def low : StepFn Unit := fun _ => .done [bifEv, retEv] fin

def R : Nat → Unit → Prop := fun m _ => m = 0
def Rin : Nat → Unit → Trace → Prop := fun m _ owed => (m = 0 ∧ owed = []) ∨ (m = 1 ∧ owed = [bifEv])
def remaining : Nat → Unit → Trace → Nat := fun m _ _ => 1 - m

/-- The hypotheses hold, with `[bifEv]` owed in flight. -/
theorem tailBif : TemplateSim midEdge midEnds low R Rin (· < ·) remaining where
  wf := Nat.lt_wfRel.wf
  trans := Nat.lt_trans
  total := Nat.lt_trichotomy
  enter := by
    intro m s boundary
    exact .inl ⟨boundary, rfl⟩
  step := by
    rintro m s owed (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) trace m' ⟨start, rfl, rfl⟩
    · exact .inl ⟨.inr ⟨rfl, rfl⟩, show 1 - 1 < 1 - 0 by decide⟩
    · exact absurd start (by decide)
  ends := by
    rintro m s owed (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) output final ⟨stop, rfl, rfl⟩
    · exact absurd stop (by decide)
    · exact ⟨0, [], [bifEv, retEv], s, .nil s, rfl, rfl⟩
  realize := by
    rintro m s owed (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) owes
    · exact absurd rfl owes
    · exact ⟨0, [], s, .nil s, .inr ⟨[bifEv, retEv], fin, rfl, ⟨[retEv], rfl⟩⟩⟩

/-- The resulting lagging simulation relates the in-flight state with the BIF event owed. -/
theorem tailBif_owes : tailBif.sim.related 1 () [bifEv] :=
  .inr ⟨rfl, rfl⟩

end BeamcProofs.Top.Witness
