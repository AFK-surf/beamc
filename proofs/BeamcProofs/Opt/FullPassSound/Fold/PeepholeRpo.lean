import BeamcProofs.Opt.FullPassSound.Fold.PeepholeAliasScan
import BeamcProofs.Opt.FullPassSound.Licm.BlockParents
import BeamcProofs.Opt.FullPassSound.Licm.ReferenceWalk

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn Licm
open CoreToFullSsa (blockPc)
open BeamcProofs.Ssa (edgeOf termTargets)

variable {program : Program} {f : ssa.SsaFunction} {base : Nat}

theorem reference_fallthrough (code : ReferenceFunctionCode program f base)
    {row : U32} {block : ssa.SsaBlock} {column : Nat}
    (rowAt : f.blocks.val[row.val]? = some block) (inside : column < block.instrs.val.length) :
    CfgSuccessor code.cfg (blockPc f base row.val + column) (blockPc f base row.val + (column + 1)) := by
  obtain ⟨actual, atPc, translated⟩ := code.instruction_at rowAt (List.getElem?_eq_getElem inside)
  have edges := lowered_instruction_cfg_edges (pc := blockPc f base row.val + column) translated
  refine ⟨(verifierDestinations block.instrs.val[column]).map (CoreToFullSsa.slot code.entry.params.val), ?_⟩
  simp only [FunctionCfg.edge, ReferenceFunctionCode.cfg, FunctionCfg.ofProgram, atPc]
  rw [← Nat.add_assoc]
  cases actual <;> exact edges.1

private theorem reference_block_prefix (code : ReferenceFunctionCode program f base)
    {excluded : Nat} {row : U32} {block : ssa.SsaBlock} {column : Nat}
    (rowAt : f.blocks.val[row.val]? = some block) (inside : column ≤ block.instrs.val.length)
    (avoided : ∀ n, 0 < n → n ≤ column → blockPc f base row.val + n ≠ excluded) :
    PathAvoids (CfgSuccessor code.cfg) excluded (blockPc f base row.val) (blockPc f base row.val + column) := by
  induction column with
  | zero => exact .refl
  | succ n ih =>
    exact (ih (Nat.le_of_succ_le inside) (fun c positive before => avoided c positive (Nat.le_succ_of_le before))).tail
      ⟨reference_fallthrough code rowAt inside, avoided (n + 1) (Nat.succ_pos _) (Nat.le_refl _)⟩

private theorem reference_core_edge (code : ReferenceFunctionCode program f base)
    {excluded : Nat} {row destination : U32} {block : ssa.SsaBlock}
    (rowAt : f.blocks.val[row.val]? = some block) (edge : CoreEdge block destination)
    (notInOrigin : ∀ column, column ≤ block.instrs.val.length → blockPc f base row.val + column ≠ excluded)
    (notDestination : blockPc f base destination.val ≠ excluded) :
    PathAvoids (CfgSuccessor code.cfg) excluded (blockPc f base row.val) (blockPc f base destination.val) := by
  rcases edge with ⟨opcode, member, side⟩ | arm
  · obtain ⟨column, atInstruction⟩ := List.mem_iff_getElem?.mp member
    have bound := (List.getElem?_eq_some_iff.mp atInstruction).1
    obtain ⟨actual, atPc, translated⟩ := code.instruction_at rowAt atInstruction
    have edges := lowered_instruction_cfg_edges (pc := blockPc f base row.val + column) translated
    apply (reference_block_prefix code rowAt bound.le (fun n _ hi => notInOrigin n (hi.trans bound.le))).tail
    refine ⟨⟨[], ?_⟩, notDestination⟩
    simp only [FunctionCfg.edge, ReferenceFunctionCode.cfg, FunctionCfg.ofProgram, atPc]
    cases actual <;> exact edges.2 destination side
  · obtain ⟨actual, atPc, translated⟩ := code.terminator_at rowAt
    obtain ⟨writes, taken⟩ := lowered_terminator_cfg_edge
      (pc := blockPc f base row.val + block.instrs.val.length) translated arm
    apply (reference_block_prefix code rowAt (Nat.le_refl _) (fun n _ hi => notInOrigin n hi)).tail
    refine ⟨⟨writes, ?_⟩, notDestination⟩
    simpa only [FunctionCfg.edge, ReferenceFunctionCode.cfg, FunctionCfg.ofProgram, atPc] using taken

private theorem ordered_indices {α : Type} {left right : α} {nodes : List α}
    (ordered : [left, right].Sublist nodes) :
    ∃ a b : Nat, a < b ∧ nodes[a]? = some left ∧ nodes[b]? = some right := by
  induction nodes with
  | nil => cases ordered
  | cons node rest ih =>
    cases ordered with
    | cons _ skipped =>
      obtain ⟨a, b, before, leftAt, rightAt⟩ := ih skipped
      exact ⟨a + 1, b + 1, Nat.succ_lt_succ before, leftAt, rightAt⟩
    | cons_cons _ tail =>
      have member : right ∈ rest := tail.subset (by simp)
      obtain ⟨b, rightAt⟩ := List.mem_iff_getElem?.mp member
      exact ⟨0, b + 1, Nat.succ_pos _, rfl, rightAt⟩

private theorem reference_rpo_entry_path (code : ReferenceFunctionCode program f base)
    {graph : opt.cfg.Cfg} (built : opt.cfg.build f = ok graph)
    {excluded rank : Nat} {row : U32} {block : ssa.SsaBlock}
    (atRank : graph.rpo.val[rank]? = some row)
    (atRow : f.blocks.val[row.val]? = some block)
    (avoided : ∀ {i r b c}, i ≤ rank → graph.rpo.val[i]? = some r → f.blocks.val[r.val]? = some b →
      c ≤ b.instrs.val.length → (i < rank ∨ c = 0) → blockPc f base r.val + c ≠ excluded) :
    PathAvoids (CfgSuccessor code.cfg) excluded base (blockPc f base row.val) := by
  have recorded := (Gvn.production_cfg_arrays built).1
  obtain ⟨_, actual⟩ := Gvn.production_block_successors recorded
  obtain ⟨_, discovers⟩ := Gvn.production_block_rpo_discovery (production_cfg_rpo built) recorded
  have nodup := Gvn.production_block_rpo_nodup (production_cfg_rpo built)
  induction rank using Nat.strong_induction_on generalizing row block with
  | ind rank ih =>
    by_cases first : row = 0#u32
    · subst row
      exact .refl
    · obtain ⟨pred, ⟨succs, predAt, targetIn⟩, order⟩ := discovers row (List.mem_of_getElem? atRank) first
      obtain ⟨earlier, position, before, prior, here⟩ := ordered_indices order
      have same : position = rank := nodup.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp here).1
        (here.trans atRank.symm)
      subst position
      rw [BeamcProofs.Ssa.deref_val] at predAt
      obtain ⟨prev, prevAt, relation⟩ := actual pred.val succs predAt
      have sourceEdge : CoreEdge prev row := ((relation row).mp targetIn).2
      have pre := ih earlier before prior prevAt (fun lower rowAt blockAt col _ =>
        avoided (lower.trans before.le) rowAt blockAt col (.inl (Nat.lt_of_le_of_lt lower before)))
      have forward := reference_core_edge code prevAt sourceEdge
        (fun _ within => avoided before.le prior prevAt within (.inl before))
        (by simpa only [Nat.add_zero] using avoided (Nat.le_refl _) atRank atRow (Nat.zero_le _) (.inr rfl))
      exact pre.trans forward

/-- Every dominated source definition is available by the visit of its
use in production RPO. Within a row the definition precedes the use. -/
theorem reference_scope_rpo_order (code : ReferenceFunctionCode program f base)
    {graph : opt.cfg.Cfg} (built : opt.cfg.build f = ok graph)
    (rowsFit : f.blocks.val.length < 2 ^ 32)
    {use : SourcePoint f} {rank : Nat} (atRank : graph.rpo.val[rank]? = some use.row)
    {id : ssa.ValId} (within : ReferenceValueInScope code id (use.pc base)) :
    ∃ definition : SourcePoint f, ReferenceWriteSite f base id (definition.pc base) ∧
      (definition.column = 0 ∨
        (∃ earlier, earlier < rank ∧ graph.rpo.val[earlier]? = some definition.row) ∨
        (definition.row = use.row ∧ definition.column ≤ use.column)) := by
  obtain ⟨writer, site, dominated⟩ := within
  obtain ⟨row, column, block, destinations, rowAt, position, mem, address⟩ := site
  have rowBound := (List.getElem?_eq_some_iff.mp rowAt).1
  let blockId : U32 := UScalar.ofNatCore row (by scalar_tac)
  have idAt : blockId.val = row := UScalar.ofNatCore_val_eq ..
  have columnBound : column ≤ block.instrs.val.length := by
    have found := (List.getElem?_eq_some_iff.mp position).1
    change column < (block.params.val :: block.instrs.val.map verifierDestinations).length at found
    simp only [List.length_cons, List.length_map] at found
    exact Nat.le_of_lt_succ found
  let definition : SourcePoint f := ⟨blockId, block, by rwa [idAt], column, columnBound⟩
  have definitionAt : definition.pc base = writer := by
    change blockPc f base blockId.val + column = writer
    rw [idAt, ← address]
  refine ⟨definition, ⟨row, column, block, destinations, rowAt, position, mem, definitionAt.trans address⟩, ?_⟩
  rcases dominated with root | unavoidable
  · left
    let entry : SourcePoint f := ⟨0#u32, code.entry, by change f.blocks.val[0]? = _; simpa only [List.head?_eq_getElem?] using code.entryRead,
      0, Nat.zero_le _⟩
    have same : definition = entry := SourcePoint.pc_injective (definitionAt.trans root)
    exact congrArg SourcePoint.column same
  · by_contra! later
    have absent {index r b c} (read : graph.rpo.val[index]? = some r)
        (atBlock : f.blocks.val[r.val]? = some b) (bound : c ≤ b.instrs.val.length)
        (passed : index < rank ∨ (r = use.row ∧ c ≤ use.column)) :
        blockPc f base r.val + c ≠ writer := by
      intro samePc
      let candidate : SourcePoint f := ⟨r, b, atBlock, c, bound⟩
      have equal : candidate = definition := SourcePoint.pc_injective (samePc.trans definitionAt.symm)
      have rowIs : r = definition.row := congrArg SourcePoint.row equal
      have columnIs : c = definition.column := congrArg SourcePoint.column equal
      rcases passed with earlier | ⟨sameRow, earlierColumn⟩
      · exact later.2.1 index earlier (rowIs ▸ read)
      · exact Nat.not_lt_of_ge (columnIs ▸ earlierColumn) (later.2.2 (rowIs.symm.trans sameRow))
    apply unavoidable
    have leading := reference_rpo_entry_path code built atRank use.atRow (fun lower read atBlock bound earlier => by
      rcases earlier with before | zero
      · exact absent read atBlock bound (.inl before)
      · rcases Nat.eq_or_lt_of_le lower with rfl | before
        · have same := Option.some.inj (read.symm.trans atRank)
          exact absent read atBlock bound (.inr ⟨same, zero.symm ▸ Nat.zero_le _⟩)
        · exact absent read atBlock bound (.inl before))
    exact leading.trans (reference_block_prefix code use.atRow use.inRow
      (fun _ _ earlier => absent atRank use.atRow (earlier.trans use.inRow) (.inr ⟨rfl, earlier⟩)))

theorem PeepholeRowEntry.keeps_remaining_lookup {input output fi initial final}
    {run : PeepholeExecution input output fi initial final} {row : U32}
    {start current : PeepholeRowState} {block : ssa.SsaBlock} {column : Nat}
    (entry : PeepholeRowEntry run row start)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (reached : PeepholeRow input.literals.deref fi block.instrs 0#usize start column current)
    (inside : column ≤ block.instrs.val.length) (id : ssa.ValId)
    (rejectInRow : ∀ {i instr}, column ≤ i → block.instrs.val[i]? = some instr →
      id ∉ verifierDestinations instr)
    (rejectLater : ∀ {rank later i : Nat} {found : U32} {instr : ssa.SsaInstr},
      run.cfg.rpo.val[rank]? = some row → rank < later →
      run.cfg.rpo.val[later]? = some found →
      ∀ {laterBlock : ssa.SsaBlock}, run.original.blocks.val[found.val]? = some laterBlock →
        laterBlock.instrs.val[i]? = some instr → id ∉ verifierDestinations instr) :
    replacementId run.rawSubstitution.slice id = replacementId current.origins.subst.slice id := by
  obtain ⟨index, next, before, after, origins, source, atRpo, nextAt, originalAt, stateAt,
    earlier, changed, following⟩ := entry
  cases Option.some.inj (rowAt.symm.trans originalAt)
  have unique := Gvn.production_block_rpo_nodup (Gvn.production_cfg_rpo run.built)
  have beforeRow := earlier.unvisited_row (row := row) (by
    intro pos _ past found
    have same := unique.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp atRpo).1 (atRpo.trans found.symm)
    omega)
  have completed : PeepholeBlocks input.literals fi run.cfg 0#usize
      ⟨initial, run.original, run.initialState⟩ next.val after := by
    rw [nextAt]
    exact .next earlier atRpo changed
  have remainder : replacementId run.rawSubstitution.slice id = replacementId after.origins.subst.slice id := by
    by_contra different
    obtain ⟨position, laterRow, laterBlock, laterColumn, ins, starts, _, inOrder, atRow, atInstr, defines⟩ :=
      following.alias_origin unique id different
    have sameRow := completed.unvisited_row (row := laterRow) (by
      intro candidate _ visited atCandidate
      have same := unique.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp atCandidate).1
        (atCandidate.trans inOrder.symm)
      omega)
    rw [nextAt] at starts
    exact rejectLater atRpo (by omega) inOrder (sameRow.symm.trans atRow) atInstr defines
  refine remainder.trans ?_
  cases changed with
  | @change old restored processed term found sweep _ _ =>
    rw [BeamcProofs.Ssa.cast_usize] at found
    cases Option.some.inj ((beforeRow.trans rowAt).symm.trans found)
    cases stateAt
    have capacity := block.instrs.slice.property
    let stop : Usize := UScalar.ofNatCore column (by scalar_tac)
    have stopAt : stop.val = column := UScalar.ofNatCore_val_eq ..
    obtain ⟨middle, passed, suffix⟩ := sweep.split_at (atIndex := stop) (by simp) (by rwa [stopAt])
    have same := passed.deterministic reached stopAt
    subst middle
    exact suffix.protect_alias id (fun lower _ lookup => rejectInRow (stopAt ▸ lower) lookup)

/-- Future production visits cannot change the scan-time alias of a
register in scope at the current source instruction. -/
theorem PeepholeRowEntry.lookup_is_final_of_scope {input output fi initial final}
    {run : PeepholeExecution input output fi initial final} {row : U32}
    {start current : PeepholeRowState} {block : ssa.SsaBlock} {column : Nat}
    (entry : PeepholeRowEntry run row start)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (reached : PeepholeRow input.literals.deref fi block.instrs 0#usize start column current)
    (inside : column ≤ block.instrs.val.length)
    (code : ReferenceFunctionCode program run.original base)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (fits : instructionCount run.original.blocks.val < 2 ^ 32)
    (id : ssa.ValId)
    (scope : ReferenceValueInScope code id (blockPc run.original base row.val + column)) :
    replacementId run.rawSubstitution.slice id = replacementId current.origins.subst.slice id := by
  let use : SourcePoint run.original := ⟨row, block, rowAt, column, inside⟩
  have entryInfo := entry
  obtain ⟨index, _, _, _, _, _, atRpo, _, _, _, _, _, _⟩ := entryInfo
  obtain ⟨definition, writer, order⟩ := reference_scope_rpo_order code run.built rowsFit (use := use) atRpo scope
  have unique := verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) fits
  have originOf {r : U32} {b : ssa.SsaBlock} {i : Nat} {instr : ssa.SsaInstr}
      (atRow : run.original.blocks.val[r.val]? = some b) (found : b.instrs.val[i]? = some instr)
      (writes : id ∈ verifierDestinations instr) :
      definition.row = r ∧ definition.column = i + 1 := by
    let new : SourcePoint run.original := ⟨r, b, atRow, i + 1, (List.getElem?_eq_some_iff.mp found).1⟩
    have same : definition.pc base = new.pc base := writer.unique unique
      (ReferenceWriteSite.instruction atRow found writes)
    have identical := SourcePoint.pc_injective same
    exact ⟨congrArg SourcePoint.row identical, congrArg SourcePoint.column identical⟩
  have ranks := Gvn.production_block_rpo_nodup (Gvn.production_cfg_rpo run.built)
  have sameRank {a b : Nat} {r : U32} (first : run.cfg.rpo.val[a]? = some r)
      (second : run.cfg.rpo.val[b]? = some r) : a = b :=
    ranks.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp first).1 (first.trans second.symm)
  apply entry.keeps_remaining_lookup rowAt reached inside id
  · intro i instr lower found defines
    obtain ⟨sameRow, sameColumn⟩ := originOf rowAt found defines
    rcases order with parameter | ⟨earlier, prior, seen⟩ | ⟨_, bounded⟩
    · omega
    · have earlierIsCurrent := sameRank (sameRow ▸ seen) atRpo
      omega
    · change definition.column ≤ column at bounded
      omega
  · intro rank later i other instr sourceRank after visited laterBlock laterAt found defines
    obtain ⟨sameRow, sameColumn⟩ := originOf laterAt found defines
    have rankAt := sameRank sourceRank atRpo
    rcases order with parameter | ⟨earlier, prior, seen⟩ | ⟨currentRow, _⟩
    · omega
    · have earlierIsLater := sameRank (sameRow ▸ seen) visited
      omega
    · change definition.row = row at currentRow
      have laterIsCurrent := sameRank (sameRow ▸ currentRow.symm ▸ sourceRank) visited
      omega

/-- A destination has the identity lookup before its defining scan visit
and keeps the lookup established by that visit through the end of the scan. -/
theorem PeepholeRowEntry.destination_lookups {input output fi initial final}
    {run : PeepholeExecution input output fi initial final} {row : U32} {column : Usize}
    {start current after : PeepholeRowState} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    (entry : PeepholeRowEntry run row start)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (atInstruction : block.instrs.val[column.val]? = some instruction)
    (reached : PeepholeRow input.literals.deref fi block.instrs 0#usize start column.val current)
    (ran : opt.fold.peephole_instr current.fn current.facts fi input.literals.deref instruction
      current.origins current.output = ok (after.fn, after.facts, after.origins, after.output))
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (fits : instructionCount run.original.blocks.val < 2 ^ 32)
    {id : ssa.ValId} (defines : id ∈ verifierDestinations instruction) :
    replacementId current.origins.subst.slice id = id ∧
      replacementId run.rawSubstitution.slice id = replacementId after.origins.subst.slice id := by
  have bound := (List.getElem?_eq_some_iff.mp atInstruction).1
  let definition : SourcePoint run.original := ⟨row, block, rowAt, column.val + 1, bound⟩
  have writer : ReferenceWriteSite run.original 0 id (definition.pc 0) :=
    ReferenceWriteSite.instruction rowAt atInstruction defines
  have sameLocation {r : U32} {b : ssa.SsaBlock} {i : Nat} {ins : ssa.SsaInstr}
      (atRow : run.original.blocks.val[r.val]? = some b) (atIns : b.instrs.val[i]? = some ins)
      (definesId : id ∈ verifierDestinations ins) : r = row ∧ i = column.val := by
    let other : SourcePoint run.original := ⟨r, b, atRow, i + 1, (List.getElem?_eq_some_iff.mp atIns).1⟩
    have exactWriter : ReferenceWriteSite run.original 0 id (other.pc 0) :=
      ReferenceWriteSite.instruction atRow atIns definesId
    have same := SourcePoint.pc_injective (writer.unique (verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) fits) exactWriter)
    exact ⟨(congrArg SourcePoint.row same).symm, Nat.succ.inj (congrArg SourcePoint.column same).symm⟩
  have ranks := Gvn.production_block_rpo_nodup (Gvn.production_cfg_rpo run.built)
  have sameRank {a b : Nat} (first : run.cfg.rpo.val[a]? = some row)
      (second : run.cfg.rpo.val[b]? = some row) : a = b :=
    ranks.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp first).1 (first.trans second.symm)
  have initialLookup : replacementId start.origins.subst.slice id = id := by
    obtain ⟨index, _, before, _, _, _, atRpo, _, _, startAt, earlier, _, _⟩ := entry
    rw [startAt]
    by_contra changed
    have different : replacementId before.origins.subst.slice id ≠
        replacementId run.initialState.subst.slice id :=
      fun unchanged => changed (unchanged.trans (run.initial_alias_lookup id))
    obtain ⟨rank, oldRow, oldBlock, col, ins, _, prior, atRank, oldAt, found, writes⟩ :=
      earlier.alias_origin ranks id different
    have equal := (sameLocation oldAt found writes).1
    have impossible := sameRank (equal ▸ atRank) atRpo
    omega
  have beforeLookup : replacementId current.origins.subst.slice id = replacementId start.origins.subst.slice id := by
    by_contra changed
    obtain ⟨i, ins, _, earlier, found, writes⟩ := reached.alias_origin id changed
    have equal := (sameLocation rowAt found writes).2
    omega
  have finalLookup := entry.keeps_remaining_lookup rowAt (PeepholeRow.next reached atInstruction ran) bound id
    (fun later found writes => by
      have equal := (sameLocation rowAt found writes).2
      omega)
    (by
      intro rank later i r instr atRank larger atLater b laterAt found writes
      have equal := (sameLocation laterAt found writes).1
      have impossible := sameRank atRank (equal ▸ atLater)
      omega)
  exact ⟨beforeLookup.trans initialLookup, finalLookup⟩

/-- A nonempty instruction chunk keeps its original destination slot.
The source verifier rules out an alias write in any other production visit. -/
theorem PeepholeRowEntry.retained_destination_fixed {input output fi initial final}
    {run : PeepholeExecution input output fi initial final} {row : U32} {column : Usize}
    {start current after : PeepholeRowState} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    (entry : PeepholeRowEntry run row start)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (atInstruction : block.instrs.val[column.val]? = some instruction)
    (reached : PeepholeRow input.literals.deref fi block.instrs 0#usize start column.val current)
    (ran : opt.fold.peephole_instr current.fn current.facts fi input.literals.deref instruction
      current.origins current.output = ok (after.fn, after.facts, after.origins, after.output))
    (emitted : current.output ≠ after.output)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (fits : instructionCount run.original.blocks.val < 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32)
    {id : ssa.ValId} (defines : id ∈ verifierDestinations instruction) :
    replacementId run.resolved id = id := by
  have unchanged : after.origins.subst = current.origins.subst := by
    rcases peephole_instruction_substitution ran with same | ⟨_, _, _, _, empty⟩
    · exact same
    · exact (emitted empty.symm).elim
  obtain ⟨old, final⟩ := entry.destination_lookups rowAt atInstruction reached ran verified fits defines
  apply run.resolved_fixed_slot tableFit (run.raw_substitution_within verified fits)
  rwa [final, unchanged]

/-- Every nonidentity raw alias is installed by one actual source visit,
with its exact source opcode and the resulting empty chunk. -/
theorem PeepholeExecution.raw_alias_site {input output fi initial final}
    (run : PeepholeExecution input output fi initial final)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (fits : instructionCount run.original.blocks.val < 2 ^ 32)
    {id representative : ssa.ValId} (stored : replacementId run.rawSubstitution.slice id = representative)
    (different : representative ≠ id) :
    ∃ (row : U32) (block : ssa.SsaBlock) (column : Usize) (instruction : ssa.SsaInstr)
      (start before after : PeepholeRowState),
      run.original.blocks.val[row.val]? = some block ∧ block.instrs.val[column.val]? = some instruction ∧
      id ∈ verifierDestinations instruction ∧ PeepholeRowEntry run row start ∧
      PeepholeRow input.literals.deref fi block.instrs 0#usize start column.val before ∧
      opt.fold.peephole_instr before.fn before.facts fi input.literals.deref instruction before.origins before.output =
        ok (after.fn, after.facts, after.origins, after.output) ∧
      opt.fold.subst_set before.origins.subst id representative = ok after.origins.subst ∧ after.output = before.output := by
  obtain ⟨_, sweep⟩ := peephole_blocks (initial := ⟨initial, run.original, run.initialState⟩) (by simp) run.rows
  have changed : replacementId run.rawSubstitution.slice id ≠ replacementId run.initialState.subst.slice id := by
    rwa [stored, run.initial_alias_lookup]
  obtain ⟨rank, row, block, column, instruction, _, _, atRank, rowAt, atInstruction, defines⟩ :=
    sweep.alias_origin (production_block_rpo_nodup (production_cfg_rpo run.built)) id changed
  obtain ⟨start, _, _, chunks, _, _, _, width, _, entry, visits⟩ :=
    run.row_emission rowAt (List.mem_of_getElem? atRank)
  have inside := (List.getElem?_eq_some_iff.mp atInstruction).1
  have inChunk : column < chunks.length := width.symm ▸ inside
  obtain ⟨actual, before, after, old, reached, ran, _, _⟩ :=
    (visits (List.getElem?_eq_getElem inChunk)).origin
  cases Option.some.inj (old.symm.trans atInstruction)
  have vectorBound := block.instrs.slice.property
  let cursor : Usize := UScalar.ofNatCore column (by scalar_tac)
  have cursorAt : cursor.val = column := UScalar.ofNatCore_val_eq ..
  have cursorCode := cursorAt.symm ▸ atInstruction
  have cursorScan := cursorAt.symm ▸ reached
  obtain ⟨identity, result⟩ := entry.destination_lookups rowAt cursorCode cursorScan ran verified fits defines
  have actualAlias := result.symm.trans stored
  rcases peephole_instruction_substitution ran with unchanged | ⟨dst, value, _, assigned, empty⟩
  · rw [unchanged, identity] at actualAlias
    exact (different actualAlias.symm).elim
  · have assignedHere : id = dst := by
      by_contra notDestination
      exact different (actualAlias.symm.trans (((peephole_alias_write assigned).2 id notDestination).trans identity))
    subst dst
    have valueAt : value = representative := ((peephole_alias_write assigned).1).symm.trans actualAlias
    exact ⟨row, block, cursor, instruction, start, before, after, rowAt, cursorCode, defines, entry,
      cursorScan, ran, valueAt ▸ assigned, empty⟩

/-- New production registers have identity entries after the final
substitution tail is completed. -/
theorem PeepholeExecution.fresh_alias_fixed {input output fi initial final}
    (run : PeepholeExecution input output fi initial final)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (fits : instructionCount run.original.blocks.val < 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32)
    {id : ssa.ValId} (fresh : run.original.val_types.val.length ≤ id.val) :
    replacementId run.resolved id = id := by
  apply run.resolved_fixed_slot tableFit (run.raw_substitution_within verified fits)
  have outside : run.rawSubstitution.val.length ≤ id.val :=
    (run.raw_substitution_length verified fits).symm ▸ fresh
  change run.rawSubstitution.val[id.val]?.getD id = id
  rw [List.getElem?_eq_none_iff.mpr outside]
  rfl

end BeamcProofs.Opt.FullPassSound.Fold
