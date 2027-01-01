import BeamcProofs.Top.LiftBifCallSite
import BeamcProofs.Top.LiftOpcodeStops

/-! # The family `bif` from its opcodes (G4 and G5 `bif`)

`bif_family` and `bif_stops` are `FamilySites .bif` and `FamilyStops .bif`.
-/

namespace BeamcProofs.Top.LiftBifFamily

open BeamcProofs.Spec BeamcProofs.Spec.FullMachine
open BeamcProofs.Top.LiftFamilySites
open BeamcProofs.Top.LiftMarkedBif (marked_returns)
open BeamcProofs.Top.LiftOpcodeSites
open BeamcProofs.Top.LiftOpcodeStops

/-- **Every BIF call with operands** (10, 11, 124, 125, 152, 185). -/
theorem call_opcodes {op : Nat} (operandCall : op ≠ 9) : OpcodeRuns .bif op := by
  intro World runtime core _ real lifted folded entry s t instruction p family notStuck
  have marked : LiftTypedStep.MarkedReturns runtime real :=
    marked_returns p.setting.atoms.names
  exact LiftBifCallSite.call_site p.shape.bifImports marked p operandCall family notStuck

/-- **Every opcode of the family `bif`.** -/
theorem bif_opcodes (op : Nat) : OpcodeRuns .bif op := by
  by_cases zero : op = 9
  · subst zero
    exact LiftBifCallSite.bif0_opcode
  · exact call_opcodes zero

/-- **G4 for the `bif` family.** -/
theorem bif_family : FamilySites .bif := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape bifs clean exported safe _ s t s'
    events instruction reached _ fetched family agree moves
  rcases placed_or_piece setting shape bifs clean exported safe reached agree fetched
      (.inr (.inr (.inr (.inr family)))) with ⟨op, ⟨placed⟩⟩ | ⟨isBinary, -⟩
  · exact OpcodeRuns.sites (op := op) (bif_opcodes op) runtime core real lifted folded entry s t s'
      events instruction placed family moves
  · rw [family] at isBinary
    cases isBinary

/-- **G5 for the `bif` family.** -/
theorem bif_stops : FamilyStops .bif := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape bifs clean exported safe _ s t
    instruction reached _ fetched family agree noNext
  rcases placed_or_piece setting shape bifs clean exported safe reached agree fetched
      (.inr (.inr (.inr (.inr family)))) with ⟨op, ⟨placed⟩⟩ | ⟨isBinary, -⟩
  · exact OpcodeRuns.stops (op := op) (bif_opcodes op) (.inr (.inr (.inr rfl))) runtime core real
      lifted folded entry s t instruction placed family noNext
  · rw [family] at isBinary
    cases isBinary

/-- **G4 for the `bif` family**, generalized to `ReachableDrain` + `notStuck`. -/
theorem bif_family_drain : FamilySitesDrain .bif := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape bifs clean exported safe _ s t s'
    events instruction reached _ notStuck fetched family agree moves
  rcases placed_or_piece_drain setting shape bifs clean exported safe reached notStuck agree fetched
      (.inr (.inr (.inr (.inr family)))) with ⟨op, ⟨placed⟩⟩ | ⟨isBinary, -⟩
  · exact OpcodeRuns.sites (op := op) (bif_opcodes op) runtime core real lifted folded entry s t s'
      events instruction placed family moves
  · rw [family] at isBinary
    cases isBinary

/-- **G5 for the `bif` family**, generalized to `ReachableDrain` + `notStuck`. -/
theorem bif_stops_drain : FamilyStopsDrain .bif := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape bifs clean exported safe _ s t
    instruction reached _ notStuck fetched family agree noNext
  rcases placed_or_piece_drain setting shape bifs clean exported safe reached notStuck agree fetched
      (.inr (.inr (.inr (.inr family)))) with ⟨op, ⟨placed⟩⟩ | ⟨isBinary, -⟩
  · exact OpcodeRuns.stops (op := op) (bif_opcodes op) (.inr (.inr (.inr rfl))) runtime core real
      lifted folded entry s t instruction placed family noNext
  · rw [family] at isBinary
    cases isBinary

end BeamcProofs.Top.LiftBifFamily
