import BeamcProofs.Top.LiftBifCallSite
import BeamcProofs.Top.LiftOpcodeStops

/-! # The family `bif` from its opcodes (G4 and G5 `bif`)

`bif_family` and `bif_stops` are `FamilySites .bif` and `FamilyStops .bif`. They have three premises:

* `imports`: the import a BIF instruction names is a BIF (`LiftBifCallSite.BifImports`), for every program that meets
  `ProgramShape`;
* `rest`: a marked call of each name of `LiftMarkedBif.openNames` returns;
* `bif0`: the site of `bif0` (9), which the lifter gives no failure edge.
-/

namespace BeamcProofs.Top.LiftBifFamily

open BeamcProofs.Spec BeamcProofs.Spec.FullMachine
open BeamcProofs.Top.LiftFamilySites
open BeamcProofs.Top.LiftMarkedBif (CallReturns calls_of_rest marked_returns openNames)
open BeamcProofs.Top.LiftOpcodeSites
open BeamcProofs.Top.LiftOpcodeStops

/-- **Every BIF call with operands** (10, 11, 124, 125, 152, 185). -/
theorem call_opcodes (imports : ∀ prog, ProgramShape prog → LiftBifCallSite.BifImports prog)
    (rest : ∀ {World : Type} (runtime : Runtime World), ∀ called ∈ openNames, CallReturns runtime called) {op : Nat}
    (operandCall : op ≠ 9) : OpcodeRuns .bif op := by
  intro World runtime core _ real lifted folded entry s t instruction p family notStuck
  have marked : LiftTypedStep.MarkedReturns runtime real :=
    marked_returns p.setting.atoms.names (calls_of_rest (rest runtime))
  exact LiftBifCallSite.call_site (imports _ p.shape) marked p operandCall family notStuck

/-- **Every opcode of the family `bif`.** -/
theorem bif_opcodes (imports : ∀ prog, ProgramShape prog → LiftBifCallSite.BifImports prog)
    (rest : ∀ {World : Type} (runtime : Runtime World), ∀ called ∈ openNames, CallReturns runtime called)
    (bif0 : OpcodeRuns .bif 9) (op : Nat) : OpcodeRuns .bif op := by
  by_cases zero : op = 9
  · subst zero
    exact bif0
  · exact call_opcodes imports rest zero

/-- **G4 for the `bif` family.** -/
theorem bif_family (imports : ∀ prog, ProgramShape prog → LiftBifCallSite.BifImports prog)
    (rest : ∀ {World : Type} (runtime : Runtime World), ∀ called ∈ openNames, CallReturns runtime called)
    (bif0 : OpcodeRuns .bif 9) : FamilySites .bif := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape bifs clean exported safe _ s t s'
    events instruction reached _ fetched family agree moves
  rcases placed_or_piece setting shape bifs clean exported safe reached agree fetched
      (.inr (.inr (.inr (.inr family)))) with ⟨op, ⟨placed⟩⟩ | ⟨isBinary, -⟩
  · exact OpcodeRuns.sites (op := op) (bif_opcodes imports rest bif0 op) runtime core real lifted folded entry s t s'
      events instruction placed family moves
  · rw [family] at isBinary
    cases isBinary

/-- **G5 for the `bif` family.** -/
theorem bif_stops (imports : ∀ prog, ProgramShape prog → LiftBifCallSite.BifImports prog)
    (rest : ∀ {World : Type} (runtime : Runtime World), ∀ called ∈ openNames, CallReturns runtime called)
    (bif0 : OpcodeRuns .bif 9) : FamilyStops .bif := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape bifs clean exported safe _ s t
    instruction reached _ fetched family agree noNext
  rcases placed_or_piece setting shape bifs clean exported safe reached agree fetched
      (.inr (.inr (.inr (.inr family)))) with ⟨op, ⟨placed⟩⟩ | ⟨isBinary, -⟩
  · exact OpcodeRuns.stops (op := op) (bif_opcodes imports rest bif0 op) (.inr (.inr (.inr rfl))) runtime core real
      lifted folded entry s t instruction placed family noNext
  · rw [family] at isBinary
    cases isBinary

end BeamcProofs.Top.LiftBifFamily
