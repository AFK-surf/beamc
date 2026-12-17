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
theorem MatchPiecePlacement.fetch_data_instruction {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : Frame}
    (piece : MatchPiecePlacement core s t) {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external funIndex = some program)
    (located : CoreToFullSsa.ModuleFunctionAt core piece.site.fn piece.site.base)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {instruction : ssa.SsaInstr} {i : Nat}
    (emitted : piece.original.instrs.val[piece.prefixRow.instrs.val.length + i]? = some instruction)
    (noEdge : ssa.verify.instr_edge instruction = ok none) :
    ∃ body, program.lowerInstr (.ofProgram core) piece.site.fn piece.site.base piece.site.entry.params.val instruction
      (CoreToFullSsa.programLink core funIndex) = some body ∧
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

/-- **The piece's block terminator.** When the piece's current block holds `i` more rows past the
piece's prefix, its (compacted) terminator is fetched `i` rows past the piece's target PC; the
compacted terminator is the emitted one with block ids renumbered by `ids`, which maps every
reachable emitted block to its dense rank. -/
theorem MatchPiecePlacement.fetch_terminal {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : Frame}
    (piece : MatchPiecePlacement core s t) {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (located : CoreToFullSsa.ModuleFunctionAt core piece.site.fn piece.site.base)
    (fits : piece.site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val) {i : Nat}
    (width : piece.original.instrs.val.length = piece.prefixRow.instrs.val.length + i) :
    ∃ (ids : alloc.vec.Vec U32) (tail : LiftSsaExt.Block),
      ssa.verify.remap_term piece.original.term (alloc.vec.Vec.deref ids) = ok piece.row.term ∧
      (∀ (j : Nat) (block : ssa.SsaBlock), piece.site.lifted.emitted.blocks.val[j]? = some block →
        LiftReachability.Reachable piece.site.lifted.emitted.blocks j →
        ∃ id : U32, ids.val[j]? = some id ∧
          id.val = LiftNumbering.reachableRank piece.site.visited.val j) ∧
      LiftSsaExt.termBlock piece.site.fn piece.site.base piece.site.entry.params.val piece.row.term
        (CoreToFullSsa.programLink (funIndex := funIndex) core) = some tail ∧
      program.fetch { t.point with pc := t.point.pc + i } = some tail := by
  obtain ⟨visited, ids, _, visitedWidth, _, _, reachable, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits piece.site.lifted.compaction
  have sameRank : ∀ j, j < piece.site.lifted.emitted.blocks.val.length →
      LiftNumbering.reachableRank visited.val j = LiftNumbering.reachableRank piece.site.visited.val j := by
    intro j inside
    apply reachable_rank_congr (by rw [visitedWidth]; omega) (by rw [piece.site.visitedWidth]; omega)
    intro k
    exact (reachable k).trans (piece.site.visitedRows k).symm
  obtain ⟨dense, moved, final, _, _, rank, remapped, row, _, _, term, _⟩ :=
    retained _ _ piece.originalAt piece.reachable
  have inside := (List.getElem?_eq_some_iff.mp piece.originalAt).1
  have denseEq : dense.val = piece.dense.val := by
    rw [rank, piece.rank, sameRank _ inside]
  have finalEq : final = piece.row := by
    rw [denseEq, piece.rowAt] at row
    exact (Option.some.inj row).symm
  subst finalEq
  obtain ⟨entry, tail, entryAt, termAt, fetched, _⟩ :=
    LiftSsaExt.linked_rows_at projected piece.site.lifted.installed located piece.dense.val piece.row piece.rowAt
  rw [piece.site.entryAt] at entryAt
  obtain rfl := Option.some.inj entryAt
  refine ⟨ids, tail, by rw [term]; exact remapped.2.2.2, ?_, termAt, ?_⟩
  · intro j block atJ reachJ
    obtain ⟨id, _, _, _, idAt, idRank, _⟩ := retained j block atJ reachJ
    exact ⟨id, idAt, idRank.trans (sameRank _ (List.getElem?_eq_some_iff.mp atJ).1)⟩
  · rw [piece.targetPc]
    have lower := piece.widthLower
    have position : CoreToFullSsa.blockPc piece.site.fn piece.site.base piece.dense.val + piece.offset + i =
        CoreToFullSsa.blockPc piece.site.fn piece.site.base piece.dense.val + piece.row.instrs.val.length := by
      rw [piece.offsetEq]
      omega
    simpa only [position] using fetched

/-- The row view of a `bs_match` piece: its own row and compiler state, the instruction start's
function. -/
def MatchPiecePlacement.toRowSite {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : Frame} (piece : MatchPiecePlacement core s t) :
    RowSite core s t where
  fn := piece.site.fn
  lifted := piece.site.lifted
  context := piece.site.context
  bytecode := piece.site.bytecode
  state := piece.state
  base := piece.site.base
  current := piece.current
  original := piece.original
  prefixRow := piece.prefixRow
  entry := piece.site.entry
  active := piece.active
  prefixAt := piece.prefixAt
  linked := piece.site.linked
  registers := piece.registers
  bindingsBelow := piece.bindingsBelow
  litBase := piece.litBase
  fetchData := by
    intro _ _ _ projected located fits _ _ emitted noEdge
    exact piece.fetch_data_instruction projected located fits emitted noEdge

end BeamcProofs.Sim.BeamToSsa.LiftMixed
