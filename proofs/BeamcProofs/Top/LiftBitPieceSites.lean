import BeamcProofs.Top.LiftOpcodeSites
import BeamcProofs.Top.LiftHop.BsMatchDispatch
import BeamcProofs.Top.LiftHopF0Closed

/-! # The later pieces of `bs_match` (G4 `binary`, 182)

`PieceSites`: after its entry (`LiftArithOpcodes.match_entry_opcode`), a `bs_match` runs one source piece for
each command, between two placements (`MatchPiecePlacement`). Every one is a continuing site
(`MatchPiecePlacement.continuing`), its premises read from the program's shape and the clean entry.
-/

namespace BeamcProofs.Top.LiftBitPieceSites

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftOpcodeSites

set_option maxHeartbeats 1000000

/-- **The pieces of `bs_match`** (182), given only `CaughtInv` (works under both deterministic
`Reachable` and `Sync`-closed `ReachableSync`). -/
theorem match_pieces_inv {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram)
    (s t : State World) (setting : Setting runtime core real lifted folded)
    (shape : LiftFamilySites.ProgramShape real.beam)
    (inv : LiftCaughtAtHead.CaughtInv folded s) (agree : StatesAgree core lifted s t)
    (piece : MatchPiecePlacement core s.frame t.frame) :
    ∃ width, ContinuingSite runtime folded lifted core s t width := by
  have layout := LiftCleanEntry.placed_layout setting shape.toPlainBytecode piece.site
  exact ⟨none, piece.continuing placementPieces inBlockWidth placementInsideAll uniqueIds placementFits
    registersBelow placementEntered setting shape.codeFits agree layout.2.1
    (LiftCleanEntry.placed_immediates setting piece.site)
    (shape.untyped _ layout.1 _ (List.mem_of_getElem? piece.fetched) piece.opcode) inv⟩

/-- **The pieces of `bs_match`** (182). -/
theorem match_pieces : PieceSites := by
  intro World runtime core _ real lifted folded entry s t s' events instruction setting shape _ clean _ reached
    _ _ agree piece _
  exact match_pieces_inv runtime core real lifted folded s t setting shape
    (LiftCleanEntry.caughtInv_reachable setting clean reached) agree piece

end BeamcProofs.Top.LiftBitPieceSites
