import BeamcProofs.Top.LiftOpcodeSites
import BeamcProofs.Top.LiftHop.BsMatchEntry
import BeamcProofs.Top.LiftHopF0Closed

/-! # The entry of `bs_match`, by opcode (G4 `arith`)

`OpcodeSites .arith 182`: a `bs_match` starts with the move of its context into the snapshot slot 2048
(`bsMatch_entry_site`). The commands after it are the pieces of the family `binary` (`PieceSites`).
-/

namespace BeamcProofs.Top.LiftArithOpcodes

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftOpcodeSites

set_option maxHeartbeats 1000000

variable {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
  {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {entry s t : State World} {op : Nat}
  {instruction : LiftGuard.SourceInstruction}

/-- The register areas of a placed function end below the snapshot slot 2048 = 1024 + 1024. -/
theorem snapshot_layout (p : PlacedAt runtime core real lifted folded entry s t op instruction) :
    p.site.state.lay.nx.val ≤ 1026 ∧ p.site.state.lay.ny.val ≤ 1024 := by
  constructor
  · have := (LiftCleanEntry.placed_layout p.setting p.shape.toPlainBytecode p.site).2.1
    omega
  · exact LayoutNarrow.placement_ny_le p.site fun _ ins atJ =>
      ⟨fun a arg => (DecoderFacts.decoded_keeps real p.inModule (List.mem_of_getElem? atJ) a arg).2,
        DecoderFacts.decoded_alloc real p.inModule (List.mem_of_getElem? atJ)⟩

/-- **The entry of `bs_match`** (182). -/
theorem match_entry_opcode : OpcodeSites .arith 182 := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p _ moves
  exact ⟨none, .placed p.site (bsMatch_entry_site placementPieces inBlockWidth placementInsideAll uniqueIds
    placementFits registersBelow p.setting p.site p.linked (snapshot_layout p) p.found
    (UScalar.eq_of_val_eq p.opcode) moves)⟩

end BeamcProofs.Top.LiftArithOpcodes
