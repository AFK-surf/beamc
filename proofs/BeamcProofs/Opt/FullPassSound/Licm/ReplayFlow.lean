import BeamcProofs.Opt.FullPassSound.Licm.RegisterFlow
import BeamcProofs.Opt.FullPassSound.Licm.HoistCache
import BeamcProofs.Opt.FullPassSound.Licm.LinkedRetained

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem)
open Spec FullMachine FullSsa
open Gvn (ReferenceWriteSite CfgSuccessor instructionCount)
open Extracted.CoreToFullSsa (slot blockPc)

/-- The current target registers still contain the results of the insertion
made on the latest entrance into this activation's loop. -/
structure LoopCache {p q : ssa.SsaProgram} {fi : Usize}
    {fx fx' : opt.facts.Facts} {round : HoistRound fi p q fx fx'}
    {source target : Program} {external : Exports}
    {linked : LinkedHoistRound round source target external} (insertion : LinkedInsertion linked)
    (runtime : Runtime World) (sourceState : State World) (targetRegs : RegFile) : Prop where
  recorded : ∃ (initial first finish : State World),
    first.currentModule = round.source.mod_atom.val ∧
    InsertedEvaluations runtime insertion.bodies first finish ∧
    Relation.ReflTransGen (LoopTransfer linked.original runtime round.body) initial sourceState ∧
    (∀ id : ssa.ValId, id.val < round.source.val_types.val.length →
      slot linked.original.entry.params.val id ∉
        insertion.bodies.flatMap PrimBlock.replacements →
      initial.frame.regs (slot linked.original.entry.params.val id) =
        first.frame.regs (slot linked.original.entry.params.val id)) ∧
    ∀ physical ∈ insertion.bodies.flatMap PrimBlock.replacements,
      targetRegs physical = finish.frame.regs physical

theorem LoopCache.transfer {p q : ssa.SsaProgram} {fi : Usize}
    {fx fx' : opt.facts.Facts} {round : HoistRound fi p q fx fx'}
    {source target : Program} {external : Exports}
    {linked : LinkedHoistRound round source target external} {insertion : LinkedInsertion linked}
    {runtime : Runtime World} {before after : State World} {old new : RegFile}
    (cache : LoopCache insertion runtime before old)
    (takes : LoopTransfer linked.original runtime round.body before after)
    (unchanged : ∀ physical ∈ insertion.bodies.flatMap PrimBlock.replacements, new physical = old physical) :
    LoopCache insertion runtime after new := by
  obtain ⟨initial, first, finish, moduleAt, computed, within, initialValues, kept⟩ := cache.recorded
  exact ⟨initial, first, finish, moduleAt, computed, within.tail takes, initialValues,
    fun physical member => (unchanged physical member).trans (kept physical member)⟩

private theorem ReferenceWriteSite.instruction_value {f : ssa.SsaFunction} {base : Nat}
    {position : U32 × U32} {entry : List ssa.ValId}
    {link : Extracted.CoreToFullSsa.Link} {body : PrimBlock}
    (candidate : SelectedPrimitive f base entry link position body)
    (rowsFit : f.blocks.val.length < 2 ^ 32) {id : ssa.ValId}
    (site : ReferenceWriteSite f base id (blockPc f base position.1.val + (position.2.val + 1))) :
    id = candidate.id := by
  obtain ⟨row, column, block, definitions, atRow, found, member, address⟩ := site
  have validRow := (List.getElem?_eq_some_iff.mp atRow).1
  let rowIndex : U32 := UScalar.ofNatCore (row % 2 ^ UScalarTy.U32.numBits)
    (by exact Nat.mod_lt _ (by positivity))
  have indexVal : rowIndex.val = row := by
    simp only [rowIndex, UScalar.ofNatCore_val_eq, UScalarTy.U32_numBits_eq,
      Nat.mod_eq_of_lt (validRow.trans rowsFit)]
  have width : column ≤ block.instrs.val.length := by
    have bound := (List.getElem?_eq_some_iff.mp found).1
    change column < (block.params.val :: block.instrs.val.map Gvn.verifierDestinations).length at bound
    simp only [List.length_cons, List.length_map] at bound
    omega
  let atSite : SourcePoint f := ⟨rowIndex, block, indexVal.symm ▸ atRow, column, width⟩
  obtain ⟨writePoint, writeRow, writeColumn, _⟩ := candidate.writePoint
  have exactPc : atSite.pc base = writePoint.pc base := by
    simp only [SourcePoint.pc, atSite, indexVal, writeRow, writeColumn]
    exact address.symm
  have same := SourcePoint.pc_injective exactPc
  have offset : column = position.2.val + 1 := (congrArg SourcePoint.column same).trans writeColumn
  have sameBlock : block = candidate.row := by
    have regions : row = position.1.val := by
      have atIndex := congrArg (fun (point : SourcePoint f) => point.row.val) same
      simpa only [atSite, indexVal, writeRow] using atIndex
    rw [regions, candidate.rowAt] at atRow
    exact (Option.some.inj atRow).symm
  subst block
  subst column
  change (candidate.row.params.val :: candidate.row.instrs.val.map Gvn.verifierDestinations)[
    position.2.val + 1]? = some definitions at found
  simp only [List.getElem?_cons_succ, List.getElem?_map, candidate.operationAt,
    Option.map_some, candidate.destination] at found
  rw [← Option.some.inj found] at member
  exact List.mem_singleton.mp member

/-- Replaying a moved definition discharges that register's pending write.
Every other difference still has a source path bypassing its definition. -/
theorem PendingWrites.replay {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : Gvn.ReferenceFunctionCode program f base} {position : U32 × U32} {body : PrimBlock}
    (candidate : SelectedPrimitive f base code.entry.params.val code.link position body)
    (rowsFit : f.blocks.val.length < 2 ^ 32)
    {old new : RegFile} {value : FullVal}
    (pending : PendingWrites code (blockPc f base position.1.val + position.2.val) old new)
    (edge : code.cfg.edge (blockPc f base position.1.val + position.2.val)
      (blockPc f base position.1.val + (position.2.val + 1)) [candidate.physical])
    (cached : new candidate.physical = some value) :
    PendingWrites code (blockPc f base position.1.val + (position.2.val + 1))
      (old.write candidate.physical value) new := by
  refine ⟨fun id inTypes unequal => ?_⟩
  have different : candidate.physical ≠ slot code.entry.params.val id := by
    intro same
    apply unequal
    rw [← same, cached]
    simp [RegFile.write]
  rw [RegFile.write, ite_eq_right different] at unequal
  obtain ⟨writer, site, notEntry, path⟩ := pending.bypass id inTypes unequal
  refine ⟨writer, site, notEntry, path.tail ⟨⟨_, edge⟩, ?_⟩⟩
  intro atWriter
  rw [← atWriter] at site
  exact different (candidate.slotAt.trans
    (congrArg (slot code.entry.params.val) (ReferenceWriteSite.instruction_value candidate rowsFit site)).symm)

/-- A retained source transfer keeps previously pending differences whenever
the paired machines install equal values on the written slots. -/
theorem LinkedInsertion.pending_after_retained {p q : ssa.SsaProgram} {fi : Usize}
    {fx fx' : opt.facts.Facts} {round : HoistRound fi p q fx fx'}
    {source target : Program} {external : Exports}
    {linked : LinkedHoistRound round source target external} (insertion : LinkedInsertion linked)
    (checked : ssa.verify.verify_code round.source = ok 0#u8)
    (fits : instructionCount round.source.blocks.val < 2 ^ 32)
    {before after : SourcePoint round.source} {writes : List Nat}
    (edge : linked.original.cfg.edge (before.pc linked.edit.referenceBase)
      (after.pc linked.edit.referenceBase) writes)
    (transfer : SourceTransfer linked.original.entry.params.val before after writes)
    (retained : candidateAt round.candidates.val before.row.val before.column = false)
    {old new old' new' : RegFile}
    (pending : PendingWrites linked.original (before.pc linked.edit.referenceBase) old new)
    (sourceEffect : RegisterEffect old old' writes) (targetEffect : RegisterEffect new new' writes)
    (isolated : ∀ id : ssa.ValId, id.val < round.source.val_types.val.length →
      slot linked.original.entry.params.val id ∉ insertion.bodies.flatMap PrimBlock.replacements →
      new (slot linked.original.entry.params.val id) = old (slot linked.original.entry.params.val id))
    (installed : ∀ physical ∈ writes, new' physical = old' physical) :
    PendingWrites linked.original (after.pc linked.edit.referenceBase) old' new' := by
  refine ⟨fun id inTypes unequal => ?_⟩
  have noWrite : slot linked.original.entry.params.val id ∉ writes :=
    fun written => unequal (installed _ written)
  rw [sourceEffect.unchanged _ noWrite, targetEffect.unchanged _ noWrite] at unequal
  obtain ⟨writer, site, notEntry, path⟩ := pending.bypass id inTypes unequal
  have moved : slot linked.original.entry.params.val id ∈
      insertion.bodies.flatMap PrimBlock.replacements := by
    classical
    by_contra missing
    exact unequal (isolated id inTypes missing)
  obtain ⟨body, member, written⟩ := List.mem_flatMap.mp moved
  obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨position, atPosition, _, _, ⟨chosen⟩⟩ := insertion.origin found
  obtain ⟨point, row, column, writerAt⟩ := chosen.writePoint
  have slotEq : slot linked.original.entry.params.val id = chosen.physical := by
    simpa only [chosen.replaced, List.mem_singleton] using written
  have sameId := Extracted.CoreToFullSsa.slot_injective _
    (slotEq.trans chosen.slotAt)
  have samePc := site.unique (Gvn.verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify checked) fits) (sameId.symm ▸ writerAt)
  refine ⟨writer, site, notEntry, path.tail ⟨⟨_, edge⟩, ?_⟩⟩
  rw [samePc]
  intro atWriter
  exact transfer.avoids_moved_writer retained (List.mem_of_getElem? atPosition) row column
    (SourcePoint.pc_injective atWriter)

/-- Replaying an original moved instruction advances the source along its
real write edge, preserving the already evaluated values and the paired PC. -/
theorem LinkedInsertion.replay_flow {p q : ssa.SsaProgram} {fi : Usize}
    {fx fx' : opt.facts.Facts} {round : HoistRound fi p q fx fx'}
    {source target : Program} {external : Exports}
    {linked : LinkedHoistRound round source target external} (insertion : LinkedInsertion linked)
    (rows : LinkedRetainedRows linked)
    (checked : ssa.verify.verify_code round.source = ok 0#u8)
    (fits : instructionCount round.source.blocks.val < 2 ^ 32)
    (rowsFit : round.source.blocks.val.length < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments round.source = ok graph → graph.slist.val.length < 2 ^ 32)
    {runtime : Runtime World} {current compared : State World}
    (currentModule : current.currentModule = round.source.mod_atom.val)
    (inside : linked.original.cfg.contains current.frame.point.pc)
    (cache : LoopCache insertion runtime current compared.frame.regs)
    (pending : PendingWrites linked.original current.frame.point.pc current.frame.regs compared.frame.regs)
    {position : U32 × U32} {index : Nat} (found : round.candidates.val[index]? = some position)
    (currentPc : current.frame.point.pc =
      blockPc round.source linked.edit.referenceBase position.1.val + position.2.val) :
    ∃ following,
      FullSsa.step runtime source current = .next [] following ∧
      ssaLocalStep runtime source current = .next [] following ∧
      following.frame.point.pc = current.frame.point.pc + 1 ∧
      following.currentModule = current.currentModule ∧ following.process = current.process ∧
      following.stack = current.stack ∧
      PendingWrites linked.original following.frame.point.pc following.frame.regs compared.frame.regs ∧
      LoopCache insertion runtime following compared.frame.regs ∧
      roundLayout linked.edit round.candidates.val current.currentModule following.frame.point.pc =
        roundLayout linked.edit round.candidates.val current.currentModule current.frame.point.pc ∧
      ∃ physical ∈ insertion.bodies.flatMap PrimBlock.replacements, ∃ value,
        following = current.advance.withRegs (current.frame.regs.write physical value) := by
  have inList : index < insertion.bodies.length :=
    insertion.length.symm ▸ (List.getElem?_eq_some_iff.mp found).1
  let body := insertion.bodies[index]
  have bodyAt : insertion.bodies[index]? = some body := List.getElem?_eq_getElem inList
  obtain ⟨actual, origin, withinLoop, located, ⟨chosen⟩⟩ := insertion.origin bodyAt
  have positionEq := Option.some.inj (origin.symm.trans found)
  subst actual
  obtain ⟨initial, first, finish, firstModule, computed, within, initialValues, kept⟩ := cache.recorded
  have atOld : (source.blocks current.currentModule)[current.frame.point.pc]? = some (.prim body) := by
    rw [currentModule, currentPc]
    exact located
  have reads : ∀ arg ∈ body.args, arg.read current.frame.regs = arg.read compared.frame.regs := by
    intro arg member
    rw [currentPc] at pending
    exact (pending.instruction_read checked fits edgesFit chosen.rowAt chosen.operationAt chosen.lowered
      (show arg ∈ Compaction.blockOperands (.prim body) from member)).symm
  obtain ⟨dst, value, writes, cached, replayed⟩ := insertion.replay_candidate_step checked fits rowsFit
    computed within initialValues kept bodyAt found currentModule firstModule currentPc reads
  have sameSlot : dst = chosen.physical := List.cons.inj (writes.symm.trans chosen.replaced) |>.1
  subst dst
  let following := current.advance.withRegs (current.frame.regs.write chosen.physical value)
  have pcNext : following.frame.point.pc = current.frame.point.pc + 1 := rfl
  have slotEdge : linked.original.cfg.edge current.frame.point.pc following.frame.point.pc
      [chosen.physical] := by
    rw [pcNext, currentPc]
    unfold FunctionCfg.edge Gvn.ReferenceFunctionCode.cfg FunctionCfg.ofProgram
    dsimp only
    rw [located]
    simp [primitiveSuccessors, chosen.quiet, chosen.replaced]
  have localStep : ssaLocalStep runtime source current = .next [] following := by
    apply scopedStep_next.mpr
    refine ⟨replayed, ?_, rfl, rfl⟩
    simp [ssaLocalPoint, atOld, ssaLocalBlock, Spec.FullSsa.Block.isLocal]
  let point : SourcePoint round.source :=
    ⟨position.1, chosen.row, chosen.rowAt, position.2.val + 1,
      (List.getElem?_eq_some_iff.mp chosen.operationAt).1⟩
  have address : point.pc linked.edit.referenceBase = following.frame.point.pc := by
    rw [pcNext, currentPc]
    simp only [point, SourcePoint.pc, Nat.add_assoc]
  have transfer : LoopTransfer linked.original runtime round.body current following :=
    ⟨_, point, inside, slotEdge, .step localStep (RegisterEffect.write _ _ _), address, withinLoop⟩
  refine ⟨following, replayed, localStep, pcNext, rfl, rfl, rfl, ?_,
    cache.transfer transfer (fun _ _ => rfl), ?_, ?_⟩
  · rw [pcNext, currentPc] at slotEdge ⊢
    rw [Nat.add_assoc] at slotEdge
    rw [Nat.add_assoc]
    have before : PendingWrites linked.original
        (blockPc round.source linked.edit.referenceBase position.1.val + position.2.val)
        current.frame.regs compared.frame.regs := currentPc ▸ pending
    exact before.replay chosen rowsFit slotEdge cached
  · obtain ⟨resultRow, resultAt, _, _, _⟩ := rows.rows _ _ chosen.rowAt
    have targetRow := (List.getElem?_eq_some_iff.mp resultAt).1
    have originalAt : linked.edit.original.blocks.val[position.1.val]? = some chosen.row := by
      rw [linked.source_eq]
      exact chosen.rowAt
    have targetAt : position.1.val < linked.edit.updated.blocks.val.length := by
      rw [linked.result_eq]
      exact targetRow
    have range := (List.getElem?_eq_some_iff.mp chosen.operationAt).1
    have start := roundLayout.column linked.edit round.candidates.val originalAt targetAt range.le
    have next := roundLayout.column linked.edit round.candidates.val originalAt targetAt
      (col := position.2.val + 1) range
    have moved : candidateAt round.candidates.val position.1.val position.2.val = true :=
      List.any_eq_true.mpr ⟨position, List.mem_of_getElem? found, by simp⟩
    rw [pcNext, currentPc, Nat.add_assoc, currentModule]
    rw [linked.source_eq] at start next
    rw [start, next, retainedColumn_step, moved]
    rfl

  · exact ⟨chosen.physical, List.mem_flatMap.mpr
      ⟨body, List.mem_of_getElem? bodyAt, by simp [chosen.replaced]⟩, value, rfl⟩

end BeamcProofs.Opt.FullPassSound.Licm
