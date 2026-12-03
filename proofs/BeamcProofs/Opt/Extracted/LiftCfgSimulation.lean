import BeamcProofs.Opt.Extracted.LiftLayout

namespace BeamcProofs.Opt.Extracted.LiftCfgSimulation

open Aeneas Aeneas.Std BeamcCore.Opt Result Spec FullMachine FullSsa
open BeamcProofs.Ssa (marked marked_in_range slot_of_lt)
open LiftCompaction LiftEdges LiftLayout LiftNumbering LiftReachability

/-- The traversal's reachable blocks account for every output row. -/
theorem compacted_output_origin {source output : alloc.vec.Vec ssa.SsaBlock}
    (fits : source.val.length < ssa.verify.NONE.val)
    (run : ssa.verify.compact_and_mark_loops_core source = ok (.Ok output))
    {j : Nat} {final : ssa.SsaBlock} (read : output.val[j]? = some final) :
    ∃ i original, source.val[i]? = some original ∧ Reachable source i ∧
      final.id.val = j ∧ final.params = original.params := by
  obtain ⟨visited, ids, count, length, outputSize, _, correct, numbered, retained⟩ :=
    compacted_retained_block fits run
  have total : count.val = reachableRank visited.val visited.val.length := by
    simpa using (compact_ids_rank numbered).2.1
  have inside := (List.getElem?_eq_some_iff.mp read).1
  rw [outputSize, total] at inside
  obtain ⟨i, _, inMap, present, rank⟩ :=
    rank_origin visited.val visited.val.length (Nat.le_refl _) j inside
  have inSource : i < source.val.length := length ▸ inMap
  let original := source.val[i]
  have sourceAt : source.val[i]? = some original := List.getElem?_eq_getElem inSource
  have seen : marked visited.val i := by
    simpa [marked, slot_of_lt inMap, List.getElem?_eq_getElem inMap] using present
  have reach := (correct i).mp seen
  obtain ⟨id, moved, result, header, _, idRank, _, atOutput, finalId, params, _⟩ :=
    retained i original sourceAt reach
  have position : id.val = j := idRank.trans rank
  rw [position] at atOutput
  have same : result = final := Option.some.inj (atOutput.symm.trans read)
  subst result
  exact ⟨i, original, sourceAt, reach, (congrArg UScalar.val finalId).trans position, params⟩

/-- Following a retained jump at the two actual terminator PCs takes the
same step, with the same reductions and identical parameter values. The
new PC includes any inserted header check. -/
theorem compacted_jump_step
    {source target : ssa.SsaFunction}
    (fits : source.blocks.val.length < ssa.verify.NONE.val)
    (run : ssa.verify.compact_and_mark_loops_core source.blocks = ok (.Ok target.blocks))
    (base : Nat) (entry : List ssa.ValId) (localEntry : ssa.FuncId → Option Nat)
    {i : Nat} {dest : U32} {args : alloc.vec.Vec ssa.ValId} {original destination : ssa.SsaBlock}
    (originalAt : source.blocks.val[i]? = some original)
    (destinationAt : source.blocks.val[dest.val]? = some destination)
    (reachable : Reachable source.blocks i) (targetReachable : Reachable source.blocks dest.val)
    (terminator : original.term = .Jump dest args)
    (arity : destination.params.val.length = args.val.length) :
    ∃ (sourceId targetId : U32) (newSource newDestination : ssa.SsaBlock),
      target.blocks.val[sourceId.val]? = some newSource ∧
      target.blocks.val[targetId.val]? = some newDestination ∧
      newSource.term = .Jump targetId args ∧
      ∀ (runtime : Runtime World) (before after : Program) (state : State World),
        let newPc := CoreToFullSsa.blockPc target base sourceId.val + newSource.instrs.val.length
        state.frame.point.pc = CoreToFullSsa.blockPc source base i + original.instrs.val.length →
        (before.blocks state.currentModule)[state.frame.point.pc]? =
          (CoreToFullSsa.term source base entry localEntry original.term).map Block.control →
        (after.blocks state.currentModule)[newPc]? =
          (CoreToFullSsa.term target base entry localEntry newSource.term).map Block.control →
        step runtime after (state.atPc newPc) =
          match step runtime before state with
          | .next trace next => .next trace (next.atPc (CoreToFullSsa.blockPc target base targetId.val))
          | other => other := by
  obtain ⟨visited, ids, count, _, _, _, correct, _, retained⟩ := compacted_retained_block fits run
  obtain ⟨sourceId, moved, newSource, _, _, sourceRank, remapped, newSourceAt, _, _, finalTerm, _⟩ :=
    retained i original originalAt reachable
  obtain ⟨targetId, _, newDestination, _, idAt, destRank, _, newDestinationAt, _, sameParams, _, _⟩ :=
    retained dest.val destination destinationAt targetReachable
  have rewritten := remapped.2.2.2
  rw [terminator] at rewritten
  obtain ⟨renamed, readId, mapped⟩ := remap_jump rewritten
  have newId : ids.val[dest.val]? = some renamed := by simpa using readId
  have renameEq : renamed = targetId := Option.some.inj (newId.symm.trans idAt)
  subst renamed
  have targetTerm := finalTerm.trans mapped
  refine ⟨sourceId, targetId, newSource, newDestination, newSourceAt, newDestinationAt,
    targetTerm, ?_⟩
  dsimp only
  intro runtime before after state stateAt codeBefore codeAfter
  have seen := (correct i).mpr reachable
  have inMap := marked_in_range seen
  have present : visited.val[i] ≠ ssa.verify.NONE := by
    simpa only [marked, slot_of_lt inMap] using seen
  have direction := compacted_edge_direction base originalAt newSourceAt
    (List.getElem?_eq_some_iff.mp destinationAt).1
    (List.getElem?_eq_some_iff.mp newDestinationAt).1 inMap present sourceRank destRank
  rw [terminator] at codeBefore
  rw [targetTerm] at codeAfter
  rw [mapped] at rewritten
  exact (remapped_jump_steps runtime source target before after state _ base entry localEntry
    rewritten destinationAt newDestinationAt sameParams arity
    (by simpa only [stateAt] using direction)
    codeBefore codeAfter).2

/-- If the production header check was missing, execution charges exactly
one reduction and reaches the first rewritten instruction. -/
theorem inserted_header_step (runtime : Runtime World) (code : Program) (state : State World)
    (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId) (link : CoreToFullSsa.Link)
    {original final : List ssa.SsaInstr}
    (markedHeader : final = headerInstructions true original)
    (noCheck : ∀ cost rest, original ≠ .RedsCheck cost :: rest)
    (placed : (code.blocks state.currentModule)[state.frame.point.pc]? =
      final.head?.bind (fun i => CoreToFullSsa.instr f base entry i link)) :
    final = .RedsCheck 1#u32 :: original ∧
      let (events, charged) := state.charge runtime 1
      step runtime code state = .next events charged.advance := by
  have inserted : final = .RedsCheck 1#u32 :: original := by
    rw [markedHeader]
    cases original with
    | nil => rfl
    | cons first rest =>
      cases first
      case RedsCheck cost => exact (noCheck cost rest rfl).elim
      all_goals rfl
  refine ⟨inserted, ?_⟩
  rw [inserted] at placed
  have codeAt : (code.blocks state.currentModule)[state.frame.point.pc]? =
      some (.control (.checkReductions 1)) := placed
  simp [step, codeAt, exec, execTerm]

end BeamcProofs.Opt.Extracted.LiftCfgSimulation
