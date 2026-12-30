/-
# Witness: a lagging template simulation (R10)

`TemplateSim` (and through `TemplateSim.sim` the lagging `RankedSimulationRel`) is satisfiable with
a non-empty lag: the shape of a tail BIF call, where the middle emits the BIF event on the call
edge and the return at its end, while the source emits both in its one final step. The instance on
a real compiled program is V2's F0 `simulates` (`Sim/MachEvLow.lean`, F0 ledger row 21); this
file is the closed-form check that the hypotheses are not vacuous, with a lexicographic measure
as F0 uses. Outside the `Top` closure.
-/
import BeamcProofs.Refine.TemplateSim

namespace BeamcProofs.Refine.Witness.TailBif

open BeamcProofs.Top

open BeamcProofs.Spec
open BeamcProofs.Opt.FullPassSound (StepFn Segment eraseInternalEvents)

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
/-- A lexicographic measure (the shape F0 needs past runtime calls and frame entries). -/
def remaining : Nat → Unit → Trace → Nat × Nat := fun m _ _ => (0, 1 - m)

/-- The hypotheses hold, with `[bifEv]` owed in flight. -/
theorem tailBif :
    TemplateSim midEdge midEnds low R Rin (Prod.Lex (· < ·) (· < ·)) remaining where
  wf := (Prod.lex ⟨_, Nat.lt_wfRel.wf⟩ ⟨_, Nat.lt_wfRel.wf⟩).wf
  trans := by
    intro a b c first second
    simp only [Prod.lex_def] at first second ⊢
    omega
  total := by
    intro a b
    simp only [Prod.lex_def, Prod.ext_iff]
    omega
  enter := by
    intro m s boundary
    exact .inl ⟨boundary, rfl⟩
  step := by
    rintro m s owed (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) trace m' ⟨start, rfl, rfl⟩
    · exact .inl ⟨.inr ⟨rfl, rfl⟩, Prod.Lex.right _ (show 1 - 1 < 1 - 0 by decide)⟩
    · exact absurd start (by decide)
  ends := by
    rintro m s owed (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) output final ⟨stop, rfl, rfl⟩
    · exact absurd stop (by decide)
    · exact ⟨0, [], [bifEv, retEv], s, .nil s, EndsUpTo.exact (ends := stepEnds (resumeStep low)) rfl, rfl⟩
  realize := by
    rintro m s owed (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) owes
    · exact absurd rfl owes
    · exact ⟨0, [], s, .nil s, .inr ⟨[bifEv, retEv], fin, rfl, ⟨[retEv], rfl⟩⟩⟩

/-- The resulting lagging simulation relates the in-flight state with the BIF event owed. -/
theorem tailBif_owes : tailBif.sim.related 1 () [bifEv] :=
  .inr ⟨rfl, rfl⟩

end BeamcProofs.Refine.Witness.TailBif
