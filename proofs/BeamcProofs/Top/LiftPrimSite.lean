import BeamcProofs.Sim.BeamToSsa.LiftMixed

/-! The linked row of a primitive at a frame placement (`LinkedLift.primitive_site`), for every
family that closes `LocalStepSite.fallibleValues` / `fallibleJump` / `caughtValues` (binary, map,
record, bif).

`FramePlacement.fetch_data_instruction` covers rows without an exception or failure edge. A
primitive with a fail label is remapped by compaction (`set_instr_edge`): its failure block id
moves to the dense numbering, every other field is kept. -/

set_option maxHeartbeats 800000

namespace BeamcProofs.Top.LiftPrimSite

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed

/-- Compaction keeps a primitive row except for its failure block, which moves to the dense id. -/
theorem set_prim_edge {ids : Slice U32} {dsts args : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp}
    {fail : Option ssa.BlockId} {updated : ssa.SsaInstr}
    (run : ssa.verify.set_instr_edge (.Prim dsts op args fail) ids = ok updated) :
    ∃ moved : Option ssa.BlockId, updated = .Prim dsts op args moved ∧ (fail = none ↔ moved = none) := by
  cases fail with
  | none =>
    simp only [ssa.verify.set_instr_edge] at run
    exact ⟨none, (Result.ok_injective run).symm, Iff.rfl⟩
  | some b =>
    simp only [ssa.verify.set_instr_edge, lift, bind_ok] at run
    obtain ⟨i1, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    exact ⟨some i1, (Result.ok_injective run).symm, by simp⟩

/-- **The linked primitive row at a placement.** A primitive the lifter emitted `i` rows after the
placement's prefix is linked at `t.point.pc + i`, as the program's lowering of the same primitive
with its failure block renumbered by compaction. -/
theorem FramePlacement.fetch_prim_instruction {core : ssa.SsaProgram} {s t : Frame}
    (site : FramePlacement core s t) {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (located : CoreToFullSsa.ModuleFunctionAt core site.fn site.base)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {dsts args : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp} {fail : Option ssa.BlockId} {i : Nat}
    (emitted : site.original.instrs.val[site.prefixRow.instrs.val.length + i]? =
      some (.Prim dsts op args fail)) :
    ∃ (moved : Option ssa.BlockId) (body : LiftSsaExt.Block), (fail = none ↔ moved = none) ∧
      program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val
        (.Prim dsts op args moved) (CoreToFullSsa.programLink core) = some body ∧
      program.fetch { t.point with pc := t.point.pc + i } = some body := by
  obtain ⟨visited, _, _, width, _, _, reachable, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits site.lifted.compaction
  obtain ⟨dense, moved, final, header, _, rank, remapped, row, _, _, _, instructions⟩ :=
    retained _ _ site.originalAt site.reachable
  have inside := (List.getElem?_eq_some_iff.mp site.originalAt).1
  have denseEq : dense.val = site.dense.val := by
    rw [rank, site.rank]
    apply reachable_rank_congr (by rw [width]; omega) (by rw [site.visitedWidth]; omega)
    intro i
    exact (reachable i).trans (site.visitedRows i).symm
  have finalEq : final = site.row := by
    rw [denseEq, site.rowAt] at row
    exact (Option.some.inj row).symm
  obtain ⟨movedWidth, same⟩ := LiftEdges.remap_instruction_runs remapped.2.2.1
  obtain ⟨updated, movedAt, setEdge⟩ := same _ _ emitted
  obtain ⟨renumbered, rfl, noneIff⟩ := set_prim_edge setEdge
  obtain ⟨shift, _, kept, finalWidth⟩ := LiftCfgSim.retained_header_instruction header movedAt
  rw [← instructions, finalEq] at kept finalWidth
  have position : site.prefixRow.instrs.val.length + i + shift = site.offset + i := by
    rw [site.offsetEq, finalWidth, movedWidth]
    omega
  rw [position] at kept
  obtain ⟨entry, _, entryAt, _, _, bodyAt⟩ :=
    LiftSsaExt.linked_rows_at projected site.lifted.installed located site.dense.val site.row site.rowAt
  rw [site.entryAt] at entryAt
  obtain rfl := Option.some.inj entryAt
  obtain ⟨body, translated, fetched⟩ := bodyAt _ _ kept
  refine ⟨renumbered, body, noneIff, translated, ?_⟩
  rw [site.targetPc]
  simpa only [Nat.add_assoc] using fetched

end BeamcProofs.Top.LiftPrimSite
