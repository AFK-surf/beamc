import BeamcProofs.Top.LiftHop.BsMatchStart

/-!
G4-bsmatch: target fetches at a pair standing between the pieces of a `bs_match`
(`MatchPiecePlacement`). The block-level fields of the piece (its current block, dense rank, rows
and target PC) play the role of a `FramePlacement`'s; the function-level fields come from the
placement of the instruction's start (`piece.site`).
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted

/-- A data instruction emitted into the piece's current block, `i` rows past the piece's prefix,
is fetched `i` rows past the piece's target PC (`FramePlacement.fetch_data_instruction` at the
piece's block). -/
theorem MatchPiecePlacement.fetch_data_instruction {core : ssa.SsaProgram} {s t : Frame}
    (piece : MatchPiecePlacement core s t) {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (located : CoreToFullSsa.ModuleFunctionAt core piece.site.fn piece.site.base)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {instruction : ssa.SsaInstr} {i : Nat}
    (emitted : piece.original.instrs.val[piece.prefixRow.instrs.val.length + i]? = some instruction)
    (noEdge : ssa.verify.instr_edge instruction = ok none) :
    ∃ body, program.lowerInstr (.ofProgram core) piece.site.fn piece.site.base piece.site.entry.params.val instruction
      (CoreToFullSsa.programLink core) = some body ∧
      program.fetch { t.point with pc := t.point.pc + i } = some body := by
  obtain ⟨visited, _, _, width, _, _, reachable, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits piece.site.lifted.compaction
  obtain ⟨dense, moved, final, header, _, rank, remapped, row, _, _, _, instructions⟩ :=
    retained _ _ piece.originalAt piece.reachable
  have inside := (List.getElem?_eq_some_iff.mp piece.originalAt).1
  have denseEq : dense.val = piece.dense.val := by
    rw [rank, piece.rank]
    apply reachable_rank_congr (by rw [width]; omega) (by rw [piece.site.visitedWidth]; omega)
    intro i
    exact (reachable i).trans (piece.site.visitedRows i).symm
  have finalEq : final = piece.row := by
    rw [denseEq, piece.rowAt] at row
    exact (Option.some.inj row).symm
  obtain ⟨movedWidth, same⟩ := LiftEdges.remap_instructions remapped.2.2.1
  obtain ⟨updated, movedAt, operation⟩ := same _ _ emitted
  have shape : updated = instruction := by
    rcases operation.1 with ⟨_, equal⟩ | ⟨_, _, edge, _, _⟩
    · exact equal
    · rw [noEdge] at edge
      cases Result.ok_injective edge
  subst updated
  obtain ⟨shift, _, kept, finalWidth⟩ := LiftCfgSim.retained_header_instruction header movedAt
  rw [← instructions, finalEq] at kept finalWidth
  have position : piece.prefixRow.instrs.val.length + i + shift = piece.offset + i := by
    rw [piece.offsetEq, finalWidth, movedWidth]
    omega
  rw [position] at kept
  obtain ⟨entry, _, entryAt, _, _, bodyAt⟩ :=
    LiftSsaExt.linked_rows_at projected piece.site.lifted.installed located piece.dense.val piece.row piece.rowAt
  rw [piece.site.entryAt] at entryAt
  obtain rfl := Option.some.inj entryAt
  obtain ⟨body, translated, fetched⟩ := bodyAt _ _ kept
  refine ⟨body, translated, ?_⟩
  rw [piece.targetPc]
  simpa only [Nat.add_assoc] using fetched

end BeamcProofs.Sim.BeamToSsa.LiftMixed
