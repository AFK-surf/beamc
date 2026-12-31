import BeamcProofs.Opt.FullPassSound.Licm.AppendedReference

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem contains_eq)
open BeamcProofs.Ssa (cast_usize)
open Spec FullMachine FullSsa Gvn
open Extracted.CoreToFullSsa (slot blockPc edge operand)

variable {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts}
  {round : HoistRound fi p q fx fx'} {source target : Program} {external : Exports}
  {linked : LinkedHoistRound round source target external}

theorem LinkedRetainedRows.redirected_destination (rows : LinkedRetainedRows linked)
    (rowsFit : round.source.blocks.val.length < 2 ^ 32)
    (orderFits : round.graph.rpo.val.length < 2 ^ 32)
    {before : SourcePoint round.source} {dest : U32} {block : ssa.SsaBlock}
    (atDest : round.source.blocks.val[dest.val]? = some block)
    (reachable : Extracted.Reaches round.graph.succs before.row.val)
    (transfers : CoreEdge before.block dest) :
    round.redirectFrom rows.outside.val before.row.val dest =
      if round.preheader.val = round.source.blocks.val.length ∧
        bmem round.body before.row.val = false ∧ bmem round.body dest.val = true
      then UScalar.cast .U32 round.preheader else dest := by
  have headerVal : round.rawHeader.val = round.header.val := by rw [← round.headerValue, cast_usize]
  have headerFits : round.header.val < 2 ^ 32 := headerVal ▸ round.rawHeader.bv.isLt
  have bounded := (List.getElem?_eq_some_iff.mp atDest).1
  by_cases appended : round.preheader.val = round.source.blocks.val.length
  · by_cases crossing : bmem round.body before.row.val = false ∧ bmem round.body dest.val = true
    · rw [ite_eq_left ⟨appended, crossing⟩]
      have header := round.crosses_header rowsFit orderFits before.atRow bounded transfers reachable
        crossing.1 crossing.2
      have found := round.selected_incoming_edge rowsFit orderFits rows.scanned before.atRow bounded
        transfers reachable header crossing.1
      have flag : rows.outside.val.any (fun pred => pred.val == before.row.val) = true :=
        List.any_eq_true.mpr ⟨_, found, beq_self_eq_true _⟩
      have destIsHeader : dest = UScalar.cast .U32 round.header := by
        apply UScalar.eq_of_val_eq
        simpa only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, Nat.mod_eq_of_lt headerFits] using header
      simp [HoistRound.redirectFrom, appended, flag, replaceDestination, destIsHeader]
    · rw [ite_eq_right (fun assumed => crossing assumed.2)]
      unfold HoistRound.redirectFrom
      split
      · rename_i decided
        unfold replaceDestination
        split
        · rename_i header
          obtain ⟨witness, member, equalVal⟩ := List.any_eq_true.mp decided.2
          have samePred : witness = before.row := UScalar.eq_of_val_eq (beq_iff_eq.mp equalVal)
          subst witness
          have outside := ((production_preheader_predecessors rows.scanned before.row).mp member).2.1
          rw [contains_eq, cast_usize] at outside
          have exterior := Result.ok_injective outside
          have exactHeader : dest.val = round.header.val := by
            rw [header, UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, Nat.mod_eq_of_lt headerFits]
          exact False.elim (crossing ⟨exterior, exactHeader.symm ▸ round.closedBody.headerMarked⟩)
        · rfl
      · rfl
  · simp [HoistRound.redirectFrom, appended]

/-- A retained edge reaches the relocated original row with the original
binders unless the actual incoming loop edge was redirected. -/
theorem LinkedRetainedRows.normal_edge (rows : LinkedRetainedRows linked)
    (rowsFit : round.source.blocks.val.length < 2 ^ 32)
    (orderFits : round.graph.rpo.val.length < 2 ^ 32)
    {before : SourcePoint round.source} {dest : U32} {args : List ssa.ValId} {old new : Edge}
    (reachable : Extracted.Reaches round.graph.succs before.row.val)
    (transfers : CoreEdge before.block dest)
    (sourceEdge : edge round.source linked.edit.referenceBase linked.original.entry.params.val dest args = some old)
    (targetEdge : edge round.result linked.edit.referenceBase linked.original.entry.params.val
      (round.redirectFrom rows.outside.val before.row.val dest) args = some new)
    (noRedirect : ¬ (round.preheader.val = round.source.blocks.val.length ∧
      bmem round.body before.row.val = false ∧ bmem round.body dest.val = true)) :
    new.arguments = old.arguments ∧
      new.target = roundLayout linked.edit round.candidates.val round.source.mod_atom.val old.target := by
  obtain ⟨base, atBase, width, shape⟩ := reference_edge_exists sourceEdge
  rw [rows.redirected_destination rowsFit orderFits atBase reachable transfers, ite_eq_right noRedirect] at targetEdge
  obtain ⟨result, atResult, parameters, _, _⟩ := rows.rows _ _ atBase
  have targetWidth : result.params.val.length = args.length := by rwa [parameters]
  have exactTarget := reference_edge_at (base := linked.edit.referenceBase)
    (entry := linked.original.entry.params.val) atResult targetWidth
  have equal := Option.some.inj (targetEdge.symm.trans exactTarget)
  have pc := rows.address atBase (col := 0) (Nat.zero_le _)
  rw [shape, equal, parameters]
  refine ⟨rfl, ?_⟩
  simpa only [Nat.add_zero, retainedColumn, Compaction.position] using pc.symm

end BeamcProofs.Opt.FullPassSound.Licm
