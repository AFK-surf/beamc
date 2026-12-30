import BeamcProofs.Sim.BeamToSsa.LiftFrameAdvance

/-! # A placement that moves to a fresh row (the Placed cross-block site, #1930)

A dispatch that ends the open row (for `nif_start`, in a `Branch`) and opens a row it created leaves
the next bytecode placed at the start of that row. The BEAM block (`FramePlacement.block`) stays the
one the dispatch ran in; only the SSA row (`current`) moves. Nothing here reads `label_block`: the
fresh row is named by the dispatch, not by a label. Its dense number exists because the caller shows
it is reachable in the emitted function (through the retained edge that created it); compaction is
not assumed to keep every fresh row. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

/-- **The successor placement in a fresh row** (`advanceFresh`). The dispatch at `site` leaves the cursor on the row
`no` (`active`), empty there (`freshAt`, `empty`). The successor bytecode `next` is placed at that
row's start. The target lands at the row's compacted start, one instruction later at a loop header
(`landing`, as `edge_label_row`). The caller supplies the reachability of `no` in the emitted rows,
the successor's source position, and the register and handler relations after the dispatch. -/
theorem FramePlacement.advanceFresh {core : ssa.SsaProgram} [ProgOf core] {s t s' t' : Frame}
    (site : FramePlacement core s t) {skip stop next : Usize} {after : FnLift}
    {no : U32} {fresh original : ssa.SsaBlock}
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (step : next.val = site.bytecode.val + 1 + skip.val)
    (active : after.cur = some no)
    (freshAt : after.blocks.val[no.val]? = some fresh) (empty : fresh.instrs.val = [])
    (originalAt : site.lifted.emitted.blocks.val[no.val]? = some original)
    (reached : LiftReachability.Reachable site.lifted.emitted.blocks no.val)
    (sourcePc : site.context.offsets[next.val]? = some s'.point.pc)
    (sourceMod : s'.point.modAtom = s.point.modAtom)
    (landing : ∀ (dense : U32) (final : ssa.SsaBlock),
      dense.val = LiftNumbering.reachableRank site.visited.val no.val → site.fn.blocks.val[dense.val]? = some final →
      t'.point = ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val +
        (final.instrs.val.length - original.instrs.val.length)⟩)
    (registers : LiftFrame.RegistersAgree after site.entry.params.val s'.regs t'.regs)
    (registerWidth : LiftFrame.RegistersSized after)
    (handlers : FrameHandlersAgree site.context after s' t') :
    FrameSite core s' t' := by
  have emission : site.lifted.emitsIn site.block next after := by
    obtain ⟨index, width, emission⟩ :=
      site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
    obtain rfl : next = index := UScalar.eq_of_val_eq (step.trans width.symm)
    exact emission
  obtain ⟨visited, _, _, _, _, _, marked, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits site.lifted.compaction
  obtain ⟨dense, moved, final, header, _, rank, remapped, atFinal, _, _, _, body⟩ :=
    retained no.val original originalAt reached
  obtain ⟨widthMoved, _⟩ := LiftEdges.remap_instructions remapped.2.2.1
  obtain ⟨lower, upper⟩ := header_width header moved.instrs.val
  rw [← body, widthMoved] at lower upper
  have siteRank : dense.val = LiftNumbering.reachableRank site.visited.val no.val := by
    rw [rank]
    exact rank_congr (fun j => (marked j).trans (site.visitedRows j).symm) _
  exact ⟨{ site with
    bytecode := next
    state := after
    current := no
    dense := dense
    original := original
    prefixRow := fresh
    row := final
    offset := fresh.instrs.val.length + (final.instrs.val.length - original.instrs.val.length)
    sourcePc := sourcePc
    emission := emission
    active := active
    prefixAt := freshAt
    originalAt := originalAt
    reachable := reached
    rank := siteRank
    sourceMod := sourceMod.trans site.sourceMod
    rowAt := atFinal
    instructionPrefix := by rw [empty]; exact List.nil_prefix
    widthLower := lower
    widthUpper := upper
    offsetEq := rfl
    targetPc := by rw [landing dense final siteRank atFinal, empty]; simp
    registers := registers
    registerWidth := registerWidth
    handlers := handlers }⟩

end BeamcProofs.Sim.BeamToSsa.LiftMixed
