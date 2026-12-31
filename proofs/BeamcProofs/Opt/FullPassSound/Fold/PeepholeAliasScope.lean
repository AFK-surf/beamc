import BeamcProofs.Opt.FullPassSound.Fold.PeepholeAliasOrigin
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeArithmeticRule
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeAliasDominance

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok cast_usize)
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc)

/-- The verifier's read list follows the actual one-step substitution,
including the operand vectors of Prim and tuple instructions. -/
theorem verifier_reads_substitution {aliases : Slice ssa.ValId} {instruction rewritten : ssa.SsaInstr}
    (remap : opt.ir.instr_subst_uses instruction aliases = ok rewritten) :
    verifierInstructionUses rewritten = (verifierInstructionUses instruction).map (replacementId aliases) := by
  have one := @production_operand_replacement aliases
  have many := @production_operand_list_replacement aliases
  cases instruction
  case' RecvWait timeout _ => cases timeout
  all_goals
    simp only [opt.ir.instr_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok, bind_eq_ok] at remap
    repeat' first
      | obtain ⟨_, changed, remap⟩ := remap
        first
        | replace changed := one changed
        | replace changed := many changed
      | change Std.bind (opt.ir.r_all _ aliases) _ = _ at remap
        rw [bind_eq_ok] at remap
    cases Result.ok_injective remap
    simp_all only [verifierInstructionUses, alloc.vec.Vec.val, List.map_cons, List.map_nil,
      Option.toList]

/-- Substitution changes only uses and therefore preserves the verifier's
list of slots defined by the instruction. -/
theorem verifier_destinations_substitution {aliases : Slice ssa.ValId} {instruction rewritten : ssa.SsaInstr}
    (remap : opt.ir.instr_subst_uses instruction aliases = ok rewritten) :
    verifierDestinations rewritten = verifierDestinations instruction := by
  cases instruction
  case' RecvWait timeout _ => cases timeout
  all_goals
    simp only [opt.ir.instr_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok, bind_eq_ok] at remap
    repeat' first
      | obtain ⟨_, _, remap⟩ := remap
      | change Std.bind (opt.ir.r_all _ aliases) _ = _ at remap
        rw [bind_eq_ok] at remap
    cases Result.ok_injective remap
    rfl

/-- A production verifier operand is in scope at its lowering point. -/
theorem ReferenceFunctionCode.verifier_use_in_scope {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base)
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (codeFit : instructionCount f.blocks.val < 2 ^ 32)
    (segmentsFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    {row : U32} {column : Nat} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    (rowAt : f.blocks.val[row.val]? = some block)
    (columnAt : block.instrs.val[column]? = some instruction)
    {value : ssa.ValId} (used : value ∈ verifierInstructionUses instruction) :
    ReferenceValueInScope code value (blockPc f base row.val + column) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, verifierChecks⟩ :=
    BeamcProofs.Ssa.verify_dom_checks f verified
  have rowInside := (List.getElem?_eq_some_iff.mp rowAt).1
  let rowIndex : Usize := UScalar.cast .Usize row
  have rowIndexAt : rowIndex.val = row.val := cast_usize row
  have rowIndexIn : rowIndex.val < f.blocks.val.length := rowIndexAt.symm ▸ rowInside
  have actualBlock : f.blocks.val[rowIndex.val] = block :=
    (List.getElem?_eq_some_iff.mp (rowIndexAt.symm ▸ rowAt : f.blocks.val[rowIndex.val]? = some block)).2
  have capacity := block.instrs.slice.property
  have columnInside := (List.getElem?_eq_some_iff.mp columnAt).1
  let index : Usize := UScalar.ofNatCore column (by scalar_tac)
  have indexAt : index.val = column := UScalar.ofNatCore_val_eq ..
  have indexIn : index.val < f.blocks.val[rowIndex.val].instrs.val.length := by
    rwa [actualBlock, indexAt]
  obtain ⟨operands, _, _, _, read, _, _, _, _⟩ := (verifierChecks rowIndex rowIndexIn).2 index indexIn
  have actual : f.blocks.val[rowIndex.val].instrs.val[index.val] = instruction := by
    apply Option.some.inj
    simpa only [actualBlock, indexAt, List.getElem?_eq_getElem columnInside] using columnAt
  have present : value ∈ operands.val := verifierInstructionUses_eq (actual ▸ read) ▸ used
  rw [← rowIndexAt, ← indexAt]
  exact code.verified_operand_writer (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) codeFit segmentsFit rowIndex rowIndexIn index indexIn read present

/-- Origins used to remove a round trip or projection carry an operand
from the instruction that recorded the origin. -/
def OriginReadsRegister : opt.fold.Origin → ssa.ValId → Prop
  | .Boxed operand, slot | .Unboxed operand, slot
  | .FloatBoxed operand, slot | .FloatUnboxed operand, slot => slot = operand
  | .Tuple fields, slot => slot ∈ fields.val
  | .Cons head tail, slot => slot = head ∨ slot = tail
  | _, _ => False

private theorem EmittedOrigin.reads_register {lits : Slice ssa.LitNode} {id read : ssa.ValId}
    {origin : opt.fold.Origin} {instruction : ssa.SsaInstr}
    (recorded : EmittedOrigin lits id origin instruction)
    (reads : OriginReadsRegister origin read) : read ∈ verifierInstructionUses instruction := by
  cases recorded <;>
    simp_all only [OriginReadsRegister, verifierInstructionUses, List.mem_cons, List.not_mem_nil, or_false]

private theorem EmittedOrigin.writes_destination {lits : Slice ssa.LitNode} {id : ssa.ValId}
    {origin : opt.fold.Origin} {instruction : ssa.SsaInstr}
    (recorded : EmittedOrigin lits id origin instruction) : id ∈ verifierDestinations instruction := by
  cases recorded <;>
    simp_all only [verifierDestinations, List.mem_cons, List.not_mem_nil, or_false]

private theorem EmittedOrigin.not_conversion {lits : Slice ssa.LitNode} {id read : ssa.ValId}
    {origin : opt.fold.Origin} {instruction : ssa.SsaInstr}
    (recorded : EmittedOrigin lits id origin instruction)
    (reads : OriginReadsRegister origin read) : ¬PeepholeLiteralOrComparison instruction := by
  cases recorded <;> simp_all only [OriginReadsRegister, PeepholeLiteralOrComparison, not_false_eq_true]

/-- An origin's operand is either an actual original SSA use after the
scan-time substitution, or the fresh arithmetic result created just before a box. -/
private theorem PeepholeChunkAt.origin_preimage_with_allocation {input output fi initial final}
    {run : PeepholeExecution input output fi initial final} {row : U32} {column : Nat}
    {start : PeepholeRowState} {block : ssa.SsaBlock} {leading chunk : List ssa.SsaInstr}
    {id read : ssa.ValId} {origin : opt.fold.Origin} {opcode : ssa.SsaInstr}
    (site : PeepholeChunkAt input.literals.deref fi block.instrs 0#usize start column leading chunk)
    (entry : PeepholeRowEntry run row start)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (member : opcode ∈ chunk) (recorded : EmittedOrigin input.literals.deref id origin opcode)
    (reads : OriginReadsRegister origin read) (fits : run.updated.val_types.val.length ≤ 2 ^ 32) :
    ∃ (original : ssa.SsaInstr) (cursor : PeepholeRowState),
      block.instrs.val[column]? = some original ∧
      PeepholeRow input.literals.deref fi block.instrs 0#usize start column cursor ∧
      id ∈ verifierDestinations original ∧
      ((∃ operand, operand ∈ verifierInstructionUses original ∧
        replacementId cursor.origins.subst.deref operand = read) ∨
        (run.original.val_types.val.length ≤ read.val ∧
          ∃ finish, PeepholeRow input.literals.deref fi block.instrs 0#usize start (column + 1) finish ∧
            read.val < finish.fn.val_types.val.length)) := by
  obtain ⟨original, cursor, after, found, visited, ran, previous, output⟩ := site.origin
  have live : chunk ≠ [] := fun absent => List.not_mem_nil (absent ▸ member)
  have notConversion := recorded.not_conversion reads
  have notPrefix {constants : List (ssa.ValId × I64)}
      (inConstants : opcode ∈ constants.map (fun (slot, n) => ssa.SsaInstr.ConstSmall slot n)) : False := by
    obtain ⟨⟨slot, n⟩, _, same⟩ := List.mem_map.mp inConstants
    exact notConversion (same ▸ True.intro : PeepholeLiteralOrComparison opcode)
  rcases peephole_chunk_shape ran (previous.symm ▸ output) live with
    ⟨constants, last, shape, same | converted | ⟨d, a, ex, hsub, rfl⟩ | ⟨d, a, ex, hsub, rfl⟩⟩ |
    ⟨op, dst, lhs, rhs, temporary, remap, last⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hchunk, _⟩
  · rcases List.mem_append.mp (shape ▸ member) with impossible | lastAt
    · exact (notPrefix impossible).elim
    · have equal := List.mem_singleton.mp lastAt
      subst opcode
      have used := recorded.reads_register reads
      rw [verifier_reads_substitution same] at used
      obtain ⟨operand, used, readAt⟩ := List.mem_map.mp used
      exact ⟨original, cursor, found, visited, verifier_destinations_substitution same ▸
        recorded.writes_destination, .inl ⟨operand, used, readAt⟩⟩
  · rcases List.mem_append.mp (shape ▸ member) with impossible | lastAt
    · exact (notPrefix impossible).elim
    · exact (notConversion (List.mem_singleton.mp lastAt ▸ converted)).elim
  · rcases List.mem_append.mp (shape ▸ member) with impossible | lastAt
    · exact (notPrefix impossible).elim
    · cases List.mem_singleton.mp lastAt
      have used := recorded.reads_register reads
      change read ∈ verifierInstructionUses (.Prim d .FloatUnbox a (some ex)) at used
      rw [verifier_reads_substitution hsub] at used
      obtain ⟨operand, used, readAt⟩ := List.mem_map.mp used
      have writes : id ∈ verifierDestinations (.Prim d .FloatUnbox a (some ex)) := recorded.writes_destination
      exact ⟨original, cursor, found, visited, verifier_destinations_substitution hsub ▸ writes,
        .inl ⟨operand, used, readAt⟩⟩
  · rcases List.mem_append.mp (shape ▸ member) with impossible | lastAt
    · exact (notPrefix impossible).elim
    · cases List.mem_singleton.mp lastAt
      cases recorded
  · obtain ⟨left, right, sourceShape⟩ := arithmetic_source_of_substitution remap
    have actual : block.instrs.val[column]? = some (arithmeticInstruction op dst left right) :=
      sourceShape ▸ found
    obtain ⟨_, constants, rawLeft, rawRight, _, _, _, _, _, _, actualVisit, _, _, _, _, fresh,
      _, _, _, ⟨finish, finalVisit, allocated⟩, _, _, _, _, _, _, shape⟩ :=
      site.expanded_arithmetic_details entry rowAt actual last fits
    have initialWidth := (entry.type_prefixes rowAt actualVisit (List.getElem?_eq_some_iff.mp actual).1.le).1.length_le
    rcases List.mem_append.mp (shape ▸ member) with impossible | finalPair
    · exact (notPrefix impossible).elim
    · have atEnd : opcode = arithmeticInstruction op temporary rawLeft rawRight ∨
          opcode = .BoxI64 dst temporary := by simpa using finalPair
      rcases atEnd with operation | box
      · subst opcode
        cases op <;> cases recorded
      · subst opcode
        cases recorded
        have same : read = temporary := reads
        have writes : id ∈ verifierDestinations original := by
          rw [sourceShape]
          cases op <;> exact List.mem_cons_self
        exact ⟨original, cursor, found, visited, writes, .inr
          ⟨same.symm ▸ initialWidth.trans fresh, finish, finalVisit, same.symm ▸ allocated⟩⟩
  · rw [hchunk] at member
    rcases (by simpa using member : opcode = _ ∨ opcode = _) with rfl | rfl
    · cases recorded; cases reads
    · cases recorded

theorem PeepholeChunkAt.origin_preimage {input output fi initial final}
    {run : PeepholeExecution input output fi initial final} {row : U32} {column : Nat}
    {start : PeepholeRowState} {block : ssa.SsaBlock} {leading chunk : List ssa.SsaInstr}
    {id read : ssa.ValId} {origin : opt.fold.Origin} {opcode : ssa.SsaInstr}
    (site : PeepholeChunkAt input.literals.deref fi block.instrs 0#usize start column leading chunk)
    (entry : PeepholeRowEntry run row start)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (member : opcode ∈ chunk) (recorded : EmittedOrigin input.literals.deref id origin opcode)
    (reads : OriginReadsRegister origin read) (fits : run.updated.val_types.val.length ≤ 2 ^ 32) :
    ∃ (original : ssa.SsaInstr) (cursor : PeepholeRowState),
      block.instrs.val[column]? = some original ∧
      PeepholeRow input.literals.deref fi block.instrs 0#usize start column cursor ∧
      id ∈ verifierDestinations original ∧
      ((∃ operand, operand ∈ verifierInstructionUses original ∧
        replacementId cursor.origins.subst.deref operand = read) ∨
        run.original.val_types.val.length ≤ read.val) := by
  obtain ⟨original, cursor, found, visited, defined, used⟩ :=
    site.origin_preimage_with_allocation entry rowAt member recorded reads fits
  exact ⟨original, cursor, found, visited, defined, used.imp_right And.left⟩

/-- The aliasing instruction reads one original verifier operand, then
takes a register from the origin recorded for its representative. -/
theorem PeepholeAliasOriginAt.binding {state : opt.fold.PeepholeState} {dst rep : ssa.ValId}
    {instruction : ssa.SsaInstr} (selected : PeepholeAliasOriginAt state dst rep instruction) :
    ∃ (operand used payload : ssa.ValId) (origin : opt.fold.Origin),
      operand ∈ verifierInstructionUses instruction ∧
      replacementId state.subst.deref operand = used ∧
      opt.fold.origin state.origins.deref used = ok origin ∧ OriginReadsRegister origin payload ∧
      (rep = payload ∨ opt.fold.subst1 state.subst.deref payload = ok rep) := by
  cases selected with
  | @box src used remap origin =>
    exact ⟨src, used, rep, .Unboxed rep, List.mem_cons_self,
      (production_operand_replacement remap).symm, origin, rfl, .inl rfl⟩
  | @unbox src used fail remap origin =>
    exact ⟨src, used, rep, .Boxed rep, List.mem_cons_self,
      (production_operand_replacement remap).symm, origin, rfl, .inl rfl⟩
  | @float conversion dsts args rewritten fail used destination remap single read =>
    have atUse : used ∈ verifierInstructionUses (.Prim dsts conversion.opcode rewritten fail) := by
      simp only [verifierInstructionUses, single, List.mem_cons_self]
    rw [verifier_reads_substitution remap] at atUse
    obtain ⟨operand, member, lookup⟩ := List.mem_map.mp atUse
    refine ⟨operand, used, rep, _, member, lookup, read, ?_, .inl rfl⟩
    cases conversion <;> rfl
  | @projection kind src used field origin remap observed selected lookup =>
    refine ⟨src, used, field, origin, ?_, (production_operand_replacement remap).symm, observed, ?_, .inr lookup⟩
    · cases kind <;> exact List.mem_cons_self
    · cases kind <;> cases origin <;>
        simp_all only [Projection.selected, reduceCtorEq, Option.some.injEq, OriginReadsRegister,
          or_true, true_or]
      exact List.mem_of_getElem? selected

/-- Relate a read in an actual row sweep to the final staged prefix.
The cursor's original column counts instructions that emit zero opcodes. -/
theorem PeepholeRowEntry.output_prefix {input output fi initial final}
    {run : PeepholeExecution input output fi initial final} {row : U32}
    {start current : PeepholeRowState} {block : ssa.SsaBlock} {column : Nat}
    (entry : PeepholeRowEntry run row start)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (reached : PeepholeRow input.literals.deref fi block.instrs 0#usize start column current)
    (inside : column ≤ block.instrs.val.length) :
    ∃ staged, run.scanned.blocks.val[row.val]? = some staged ∧ current.output.val <+: staged.instrs.val := by
  obtain ⟨index, next, before, after, origins, old, atRpo, nextAt, oldAt, stateAt, earlier, changed, later⟩ := entry
  cases Option.some.inj (rowAt.symm.trans oldAt)
  have unique := Gvn.production_block_rpo_nodup (Gvn.production_cfg_rpo run.built)
  have otherRow {j : Nat} (found : run.cfg.rpo.val[j]? = some row) : j = index.val :=
    unique.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp found).1 (found.trans atRpo.symm)
  have originalRow : before.fn.blocks.val[(UScalar.cast .Usize row).val]? = some block := by
    rw [cast_usize, earlier.unvisited_row]
    · exact rowAt
    · intro j _ past found
      have same := otherRow found
      omega
  have stagedAt := later.unvisited_row (row := row) (by
    intro j lower _ found
    have same := otherRow found
    omega)
  cases changed with
  | @change old restored processed term found sweep restoredAt terminated =>
    cases Option.some.inj (originalRow.symm.trans found)
    cases stateAt
    have capacity := block.instrs.slice.property
    let cursor : Usize := UScalar.ofNatCore column (by scalar_tac)
    have cursorAt : cursor.val = column := UScalar.ofNatCore_val_eq ..
    obtain ⟨middle, through, suffix⟩ := sweep.split_at (atIndex := cursor) (by simp) (by rwa [cursorAt])
    cases through.deterministic reached cursorAt
    refine ⟨{ restored with instrs := processed.output, term := term }, ?_, suffix.instruction_frame.instructions⟩
    rw [stagedAt, ← cast_usize row]
    exact vector_get_set (List.getElem?_eq_some_iff.mp restoredAt).1

private theorem replacement_deref (table : alloc.vec.Vec ssa.ValId) (id : ssa.ValId) :
    replacementId table.deref id = replacementId table.slice id := by
  simp only [replacementId, BeamcProofs.Ssa.deref_val]
  rfl

theorem fixed_alias_path {aliases : Slice ssa.ValId} {start finish : ssa.ValId}
    (path : AliasPath aliases start finish) (fixed : replacementId aliases start = start) : finish = start := by
  induction path with
  | refl => rfl
  | extend _ read ih =>
    have exactRead := fixed
    unfold replacementId at exactRead
    rw [ih] at read
    rwa [read, Option.getD_some] at exactRead

private theorem ReferenceFunctionCode.instruction_precedes_use
    {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) {graph : opt.cfg.Cfg}
    (built : opt.cfg.build f = ok graph)
    (rowsFit : f.blocks.val.length < 2 ^ 32)
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    {use : Licm.SourcePoint f} {rank : Nat} (atRank : graph.rpo.val[rank]? = some use.row)
    {id : ssa.ValId} (scope : ReferenceValueInScope code id (use.pc base))
    {row : U32} {column : Nat} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    (rowAt : f.blocks.val[row.val]? = some block)
    (columnAt : block.instrs.val[column]? = some instruction) (writes : id ∈ verifierDestinations instruction) :
    ∃ earlier, graph.rpo.val[earlier]? = some row ∧
      Prod.Lex (· < ·) (· < ·) (earlier, column) (rank, use.column) := by
  obtain ⟨definition, defined, scanned⟩ := reference_scope_rpo_order code built rowsFit atRank scope
  let point : Licm.SourcePoint f := ⟨row, block, rowAt, column + 1, (List.getElem?_eq_some_iff.mp columnAt).1⟩
  have samePc : definition.pc base = point.pc base :=
    defined.unique (verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) fits) (ReferenceWriteSite.instruction rowAt columnAt writes)
  have eqPoint : definition = point := Licm.SourcePoint.pc_injective samePc
  rw [eqPoint] at scanned
  rcases scanned with param | ⟨earlier, prior, atEarlier⟩ | ⟨sameRow, before⟩
  · change column + 1 = 0 at param
    omega
  · exact ⟨earlier, atEarlier, Prod.Lex.left _ _ prior⟩
  · change row = use.row at sameRow
    change column + 1 ≤ use.column at before
    exact ⟨rank, sameRow.symm ▸ atRank, Prod.Lex.right _ before⟩

theorem PeepholeRowEntry.fresh_lookup {input output fi initial final}
    {run : PeepholeExecution input output fi initial final} {row : U32}
    {start current : PeepholeRowState} {block : ssa.SsaBlock} {column : Nat}
    (entry : PeepholeRowEntry run row start)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (reached : PeepholeRow input.literals.deref fi block.instrs 0#usize start column current)
    (inside : column ≤ block.instrs.val.length)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (fits : instructionCount run.original.blocks.val < 2 ^ 32)
    {id : ssa.ValId} (fresh : run.original.val_types.val.length ≤ id.val) :
    replacementId current.origins.subst.deref id = id := by
  have neverWrites {b : ssa.SsaBlock} {instruction : ssa.SsaInstr}
      (member : b ∈ run.original.blocks.val) (atOpcode : instruction ∈ b.instrs.val) :
      id ∉ verifierDestinations instruction := fun defined =>
    Nat.not_lt_of_ge fresh (Licm.verified_destination_bounds verified fits member atOpcode id defined)
  have preserved := entry.keeps_remaining_lookup rowAt reached inside id
    (fun _ atOpcode => neverWrites (List.mem_of_getElem? rowAt) (List.mem_of_getElem? atOpcode))
    (fun _ _ _ _ atBlock atOpcode => neverWrites (List.mem_of_getElem? atBlock) (List.mem_of_getElem? atOpcode))
  have outside : run.rawSubstitution.val.length ≤ id.val :=
    (run.raw_substitution_length verified fits).symm ▸ fresh
  rw [replacement_deref, ← preserved]
  change run.rawSubstitution.val[id.val]?.getD id = id
  rw [List.getElem?_eq_none_iff.mpr outside]
  rfl

private theorem PeepholeBlockChange.deterministic_state {lits fi row start finish other}
    (first : PeepholeBlockChange lits fi row start finish)
    (second : PeepholeBlockChange lits fi row start other) : finish = other := by
  cases first with
  | change atOld sweep atRestored term =>
    cases second with
    | change atOther otherSweep otherRestored otherTerm =>
      cases Option.some.inj (atOld.symm.trans atOther)
      cases sweep.deterministic otherSweep rfl
      cases Option.some.inj (atRestored.symm.trans otherRestored)
      cases Result.ok_injective (term.symm.trans otherTerm)
      rfl

private theorem PeepholeBlocks.deterministic_state {lits fi cfg start initial cursor other a b}
    (first : PeepholeBlocks lits fi cfg start initial cursor a)
    (second : PeepholeBlocks lits fi cfg start initial other b) (sameCursor : cursor = other) : a = b := by
  induction first generalizing other b with
  | start =>
    cases second with
    | start => rfl
    | next visited _ _ =>
      have bound := visited.start_le
      omega
  | @next index row before after visited atRow step ih =>
    cases second with
    | start =>
      have bound := visited.start_le
      omega
    | @next otherIndex otherRow otherBefore otherAfter otherVisited otherAt otherStep =>
      have indexEq : index = otherIndex := UScalar.eq_of_val_eq (by omega)
      subst otherIndex
      cases Option.some.inj (atRow.symm.trans otherAt)
      cases ih otherVisited rfl
      exact step.deterministic_state otherStep

private theorem PeepholeRowEntry.type_prefix_before
    {input output fi initial final} {run : PeepholeExecution input output fi initial final}
    {first later : Licm.SourcePoint run.original} {i j : Nat}
    (firstAt : run.cfg.rpo.val[i]? = some first.row)
    (laterAt : run.cfg.rpo.val[j]? = some later.row)
    (ordered : i < j ∨ (i = j ∧ first.column ≤ later.column))
    {start firstCursor next laterCursor : PeepholeRowState}
    (entry : PeepholeRowEntry run first.row start)
    (laterEntry : PeepholeRowEntry run later.row next)
    (visited : PeepholeRow input.literals.deref fi first.block.instrs 0#usize start first.column firstCursor)
    (laterVisited : PeepholeRow input.literals.deref fi later.block.instrs 0#usize next later.column laterCursor) :
    firstCursor.fn.val_types.val <+: laterCursor.fn.val_types.val := by
  obtain ⟨i₀, i₁, before, after, _, firstBlock, atI, nextI, rowAt, stateAt, earlier, changed, _⟩ := entry
  obtain ⟨j₀, _, laterBefore, _, _, laterBlock, atJ, _, laterRow, nextAt, laterEarlier, _, _⟩ := laterEntry
  have unique := Gvn.production_block_rpo_nodup (Gvn.production_cfg_rpo run.built)
  have thisIndex : i = i₀.val :=
    unique.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp firstAt).1 (firstAt.trans atI.symm)
  have laterIndex : j = j₀.val :=
    unique.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp laterAt).1 (laterAt.trans atJ.symm)
  rcases ordered with lower | ⟨same, within⟩
  · have nextIn : i₁.val ≤ j₀.val := by omega
    obtain ⟨between, through, suffix⟩ := laterEarlier.split_at (atIndex := i₁) (by simp) nextIn
    have agreed := through.deterministic_state (PeepholeBlocks.next earlier atI changed) nextI
    subst between
    have sameBlock := Option.some.inj (rowAt.symm.trans first.atRow)
    have beforeEnd : firstCursor.fn.val_types.val <+: after.fn.val_types.val := by
      cases changed with
      | @change old _ _ _ original complete _ _ =>
        have sameOriginal : old = first.block := by
          have originalRow : before.fn.blocks.val[first.row.val]? = some first.block := by
            rw [earlier.unvisited_row (row := first.row)]
            · exact first.atRow
            · intro k _ prior atK
              have kAt := unique.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp atK).1 (atK.trans atI.symm)
              omega
          have oldAt : before.fn.blocks.val[first.row.val]? = some old := by
            simpa only [cast_usize] using original
          exact Option.some.inj (oldAt.symm.trans originalRow)
        cases sameOriginal
        cases sameBlock
        cases stateAt
        have capacity : first.block.instrs.val.length ≤ Usize.max := first.block.instrs.slice.property
        let cursor : Usize := UScalar.ofNatCore first.column (by
          have bounded := first.inRow
          have fits : first.column ≤ Usize.max := bounded.trans capacity
          simp only [Usize.max, Usize.numBits] at fits
          have positive : 0 < 2 ^ UScalarTy.Usize.numBits := Nat.two_pow_pos _
          omega)
        have cursorAt : cursor.val = first.column := UScalar.ofNatCore_val_eq ..
        obtain ⟨middle, passed, rest⟩ := complete.split_at (atIndex := cursor) (by simp)
          (by rw [cursorAt]; exact first.inRow)
        cases passed.deterministic visited cursorAt
        exact rest.instruction_frame.types
    have laterTypes : laterBefore.fn.val_types.val <+: laterCursor.fn.val_types.val := by
      rw [nextAt] at laterVisited
      exact laterVisited.instruction_frame.types
    exact beforeEnd.trans (suffix.function_frame.2.1.trans laterTypes)
  · have equalIndex : i₀ = j₀ := UScalar.eq_of_val_eq (by omega)
    subst j₀
    have equalRow := Option.some.inj (atI.symm.trans atJ)
    have equalBlock : first.block = later.block := Option.some.inj (first.atRow.symm.trans (equalRow.symm ▸ later.atRow))
    have originalBound := first.inRow
    have kFits : first.column ≤ Usize.max := originalBound.trans first.block.instrs.slice.property
    let cursor : Usize := UScalar.ofNatCore first.column (by
      simp only [Usize.max, Usize.numBits] at kFits
      have positive : 0 < 2 ^ UScalarTy.Usize.numBits := Nat.two_pow_pos _
      omega)
    have cursorAt : cursor.val = first.column := UScalar.ofNatCore_val_eq ..
    have equalState : start = next := by
      have blocks := Option.some.inj (rowAt.symm.trans (equalRow.symm ▸ laterRow))
      rw [stateAt, nextAt, earlier.deterministic_state laterEarlier rfl, equalRow, blocks]
    rw [← equalState, ← equalBlock] at laterVisited
    obtain ⟨middle, passed, rest⟩ := laterVisited.split_at (atIndex := cursor) (by simp)
      (by rw [cursorAt]; exact within)
    cases passed.deterministic visited cursorAt
    exact rest.instruction_frame.types

theorem ReferenceWriteSite.slot_bounded {f : ssa.SsaFunction} {base pc : Nat} {id : ssa.ValId}
    (written : ReferenceWriteSite f base id pc) (verified : ssa.verify.verify_code f = ok 0#u8)
    (codeFit : instructionCount f.blocks.val < 2 ^ 32) : id.val < f.val_types.val.length := by
  obtain ⟨row, position, block, destinations, atBlock, atWrite, mem, _⟩ := written
  cases position with
  | zero =>
    have params : block.params.val = destinations := Option.some.inj atWrite
    obtain ⟨_, _, _, _, _, _, numbered, collected, _⟩ := BeamcProofs.Ssa.verify_dom_checks f verified
    apply (collect_defs_layout (verifier_definition_nodes_fit numbered codeFit) collected).2
    exact List.mem_flatMap.mpr ⟨block, List.mem_of_getElem? atBlock, List.mem_append_left _ (params.symm ▸ mem)⟩
  | succ column =>
    change (block.params.val :: block.instrs.val.map verifierDestinations)[column + 1]? = some destinations at atWrite
    simp only [List.getElem?_cons_succ, List.getElem?_map, Option.map_eq_some_iff] at atWrite
    obtain ⟨opcode, found, rfl⟩ := atWrite
    exact Licm.verified_destination_bounds verified codeFit (List.mem_of_getElem? atBlock) (List.mem_of_getElem? found) id mem

/-- A source use in the production RPO scan names an already normalized
representative. An original representative's source definition is in scope
at that use. Fresh representatives use the separate allocated index range. -/
private theorem LinkedPeephole.raw_representative_with_width {input output fi initial final}
    {run : PeepholeExecution input output fi initial final} {coordinates : PeepholeCoordinates run}
    {source target : Program} {external : Exports}
    (linked : LinkedPeephole run coordinates source target external)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (segmentsFit : ∀ graph, ssa.verify.build_segments run.original = ok graph → graph.slist.val.length < 2 ^ 32)
    (typesFit : run.updated.val_types.val.length ≤ 2 ^ 32)
    {rank : Nat} {use : Licm.SourcePoint run.original} {id : ssa.ValId}
    (atRank : run.cfg.rpo.val[rank]? = some use.row)
    (scope : ReferenceValueInScope linked.original id (use.pc run.replacement.referenceBase)) :
    let rep := replacementId run.rawSubstitution.slice id
    replacementId run.rawSubstitution.slice rep = rep ∧
      (ReferenceValueInScope linked.original rep (use.pc run.replacement.referenceBase) ∨
        run.original.val_types.val.length ≤ rep.val) ∧
    ∀ {start cursor}, PeepholeRowEntry run use.row start →
      PeepholeRow input.literals.deref fi use.block.instrs 0#usize start use.column cursor →
      rep.val < cursor.fn.val_types.val.length := by
  let base := run.replacement.referenceBase
  let raw (value : ssa.ValId) := replacementId run.rawSubstitution.slice value
  let valid (pos : Nat × Nat) := ∀ (use : Licm.SourcePoint run.original) (id : ssa.ValId),
    pos.2 = use.column →
    run.cfg.rpo.val[pos.1]? = some use.row →
    ReferenceValueInScope linked.original id (use.pc base) →
    raw (raw id) = raw id ∧
      (ReferenceValueInScope linked.original (raw id) (use.pc base) ∨
        run.original.val_types.val.length ≤ (raw id).val) ∧
      ∀ {start cursor}, PeepholeRowEntry run use.row start →
        PeepholeRow input.literals.deref fi use.block.instrs 0#usize start use.column cursor →
        (raw id).val < cursor.fn.val_types.val.length
  have all (pos : Nat × Nat) : valid pos := by
    induction pos using (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf.induction with
    | h pos ih =>
      intro use id columnEq atRank scope
      by_cases changed : raw id = id
      · refine ⟨congrArg raw changed, .inl (changed.symm ▸ scope), ?_⟩
        intro _ _ start visited
        obtain ⟨_, writer, _⟩ := scope
        rw [changed]
        exact (ReferenceWriteSite.slot_bounded writer verified codeFit).trans_le
          (start.type_prefixes use.atRow visited use.inRow).1.length_le
      obtain ⟨row, block, column, instruction, start, before, atRow, atInstruction, defines, entry, visited, origin⟩ :=
        run.raw_alias_origin verified codeFit (id := id) (representative := raw id) rfl changed
      have inside := (List.getElem?_eq_some_iff.mp atInstruction).1
      let aliasUse : Licm.SourcePoint run.original := ⟨row, block, atRow, column.val, Nat.le_of_lt inside⟩
      obtain ⟨aliasRank, atAliasRank, precedes⟩ :=
        ReferenceFunctionCode.instruction_precedes_use linked.original run.built rowsFit verified codeFit atRank scope
          atRow atInstruction defines
      have earlier : Prod.Lex (· < ·) (· < ·) (aliasRank, column.val) pos := by
        cases pos with
        | mk rank col =>
          change col = use.column at columnEq
          rw [columnEq]
          exact precedes
      obtain ⟨operand, originalRep, payload, trace, used, lookup, read, register, chosen⟩ := origin.binding
      have operandIn := ReferenceFunctionCode.verifier_use_in_scope linked.original verified codeFit segmentsFit atRow atInstruction used
      rw [replacement_deref] at lookup
      have rawOperand : raw operand = originalRep :=
        (entry.lookup_is_final_of_scope atRow visited inside.le linked.original rowsFit verified codeFit
          operand operandIn).trans lookup
      have liveOrigin : trace ≠ .Unknown := by
        intro none
        subst trace
        exact register
      obtain ⟨staged, atStage, prefixCode⟩ := entry.output_prefix atRow visited inside.le
      have recorded := linked.origin_instruction_of_prefix entry visited atStage prefixCode read liveOrigin
      obtain ⟨producerRow, producerBlock, producerColumn, offset, chunk, emitted, producerStart, atProducerRow,
        atChunk, atOffset, emittedOrigin, producerEntry, producerSite, order⟩ :=
        recorded.source_site (List.mem_of_getElem? atAliasRank)
      obtain ⟨producer, producerCursor, atProducer, visitedProducer, produces, payloadSource⟩ :=
        producerSite.origin_preimage_with_allocation producerEntry atProducerRow (List.mem_of_getElem? atOffset)
          emittedOrigin register typesFit
      have originalRepBound := Licm.verified_destination_bounds verified codeFit
        (List.mem_of_getElem? atProducerRow) (List.mem_of_getElem? atProducer) originalRep produces
      obtain ⟨_, representable, _⟩ := ih (aliasRank, column.val) earlier aliasUse operand rfl atAliasRank operandIn
      obtain repScope | fresh := representable
      swap
      · exact (Nat.not_lt_of_ge (rawOperand ▸ fresh) originalRepBound).elim
      rw [rawOperand] at repScope
      have producerWrite : ReferenceWriteSite run.original base originalRep
          (blockPc run.original base producerRow.val + (producerColumn + 1)) :=
        ReferenceWriteSite.instruction atProducerRow atProducer produces
      have originScope := repScope
      obtain ⟨sameProducer, knownProducer, dominatesProducer⟩ := originScope
      rw [knownProducer.unique (verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) codeFit) producerWrite] at dominatesProducer
      have producerInside := (List.getElem?_eq_some_iff.mp atProducer).1
      let producerUse : Licm.SourcePoint run.original :=
        ⟨producerRow, producerBlock, atProducerRow, producerColumn, producerInside.le⟩
      obtain ⟨producerRank, atProducerRank, beforeAlias⟩ :=
        ReferenceFunctionCode.instruction_precedes_use linked.original run.built rowsFit verified codeFit atAliasRank repScope
          atProducerRow atProducer produces
      have payloadSound :
          raw payload = payload ∧
            (ReferenceValueInScope linked.original payload (aliasUse.pc base) ∨
              run.original.val_types.val.length ≤ payload.val) ∧
            payload.val < before.fn.val_types.val.length := by
        rcases payloadSource with ⟨inputOperand, verifiedUse, asPayload⟩ | ⟨fresh, afterProducer, allocated, within⟩
        · have originalScope := ReferenceFunctionCode.verifier_use_in_scope linked.original verified codeFit segmentsFit
            atProducerRow atProducer verifiedUse
          have producerEarlier : Prod.Lex (· < ·) (· < ·) (producerRank, producerColumn) pos :=
            by
              change Prod.Lex (· < ·) (· < ·) (producerRank, producerColumn) (aliasRank, column.val) at beforeAlias
              simp only [Prod.lex_def] at beforeAlias earlier ⊢
              omega
          rw [replacement_deref] at asPayload
          have payloadAt : raw inputOperand = payload :=
            (producerEntry.lookup_is_final_of_scope atProducerRow visitedProducer producerInside.le
              linked.original rowsFit verified codeFit inputOperand originalScope).trans asPayload
          obtain ⟨fixed, scope, fits⟩ := ih (producerRank, producerColumn) producerEarlier
            producerUse inputOperand rfl atProducerRank originalScope
          have prefixOrder : producerRank < aliasRank ∨
              (producerRank = aliasRank ∧ producerUse.column ≤ aliasUse.column) := by
            rcases Prod.lex_def.mp beforeAlias with earlierRow | ⟨sameRow, earlierColumn⟩
            · exact .inl earlierRow
            · exact .inr ⟨sameRow, earlierColumn.le⟩
          have types := producerEntry.type_prefix_before atProducerRank atAliasRank prefixOrder entry visitedProducer visited
          have payloadWithin := (fits producerEntry visitedProducer).trans_le types.length_le
          rw [payloadAt] at fixed scope payloadWithin
          exact ⟨fixed, scope.imp_left (fun visible => linked.original.scope_through_continuation
            atProducerRow producerInside visible dominatesProducer), payloadWithin⟩
        · let afterUse : Licm.SourcePoint run.original :=
            ⟨producerRow, producerBlock, atProducerRow, producerColumn + 1, producerInside⟩
          have prefixOrder : producerRank < aliasRank ∨
              (producerRank = aliasRank ∧ afterUse.column ≤ aliasUse.column) := by
            rcases Prod.lex_def.mp beforeAlias with earlierRow | ⟨sameRow, earlierColumn⟩
            · exact .inl earlierRow
            · exact .inr ⟨sameRow, earlierColumn⟩
          have types := producerEntry.type_prefix_before atProducerRank atAliasRank prefixOrder entry allocated visited
          have outside : run.rawSubstitution.val.length ≤ payload.val :=
            (run.raw_substitution_length verified codeFit).symm ▸ fresh
          refine ⟨?_, .inr fresh, within.trans_le types.length_le⟩
          change run.rawSubstitution.val[payload.val]?.getD payload = payload
          rw [List.getElem?_eq_none_iff.mpr outside]
          rfl
      have atAlias : replacementId before.origins.subst.deref payload = payload := by
        rcases payloadSound.2.1 with inScope | fresh
        · rw [replacement_deref]
          exact (entry.lookup_is_final_of_scope atRow visited inside.le linked.original rowsFit verified codeFit
            payload inScope).symm.trans payloadSound.1
        · exact entry.fresh_lookup atRow visited inside.le verified codeFit fresh
      have selected : raw id = payload := chosen.elim (fun same => same) (fun ran => fixed_alias_path (peephole_substitution_path ran) atAlias)
      rw [selected]
      refine ⟨payloadSound.1, payloadSound.2.1.imp_left ?_, ?_⟩
      swap
      · intro _ _ useEntry useVisit
        have prefixOrder : aliasRank < pos.1 ∨ (aliasRank = pos.1 ∧ aliasUse.column ≤ use.column) := by
          rcases Prod.lex_def.mp earlier with earlierRow | ⟨sameRow, earlierColumn⟩
          · exact .inl earlierRow
          · change column.val < pos.2 at earlierColumn
            change pos.2 = use.column at columnEq
            exact .inr ⟨sameRow, columnEq ▸ earlierColumn.le⟩
        have types := entry.type_prefix_before atAliasRank atRank prefixOrder useEntry visited useVisit
        exact payloadSound.2.2.trans_le types.length_le
      intro live
      obtain ⟨writer, written, dominates⟩ := scope
      have aliasWrite : ReferenceWriteSite run.original base id (blockPc run.original base row.val + (column.val + 1)) :=
        ReferenceWriteSite.instruction atRow atInstruction defines
      rw [written.unique (verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) codeFit) aliasWrite] at dominates
      exact linked.original.scope_through_continuation atRow inside live dominates
  exact all (rank, use.column) use id rfl atRank scope

theorem LinkedPeephole.raw_representative_at_use {input output fi initial final}
    {run : PeepholeExecution input output fi initial final} {coordinates : PeepholeCoordinates run}
    {source target : Program} {external : Exports}
    (linked : LinkedPeephole run coordinates source target external)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (segmentsFit : ∀ graph, ssa.verify.build_segments run.original = ok graph → graph.slist.val.length < 2 ^ 32)
    (typesFit : run.updated.val_types.val.length ≤ 2 ^ 32)
    {rank : Nat} {use : Licm.SourcePoint run.original} {id : ssa.ValId}
    (atRank : run.cfg.rpo.val[rank]? = some use.row)
    (scope : ReferenceValueInScope linked.original id (use.pc run.replacement.referenceBase)) :
    let rep := replacementId run.rawSubstitution.slice id
    replacementId run.rawSubstitution.slice rep = rep ∧
      (ReferenceValueInScope linked.original rep (use.pc run.replacement.referenceBase) ∨
        run.original.val_types.val.length ≤ rep.val) := by
  obtain ⟨fixed, available, _⟩ :=
    linked.raw_representative_with_width verified codeFit rowsFit segmentsFit typesFit atRank scope
  exact ⟨fixed, available⟩

/-- A payload read from an earlier recorded origin is within the function's
slot table at the current scan cursor. A later allocation leaves it untouched. -/
theorem LinkedPeephole.OriginInstruction.payload_within_cursor {input output fi initial final}
    {run : PeepholeExecution input output fi initial final} {coordinates : PeepholeCoordinates run}
    {source target : Program} {external : Exports}
    {linked : LinkedPeephole run coordinates source target external}
    {use : Licm.SourcePoint run.original} {cursor start : PeepholeRowState}
    {id payload : ssa.ValId} {origin : opt.fold.Origin} {rank : Nat}
    (recorded : linked.OriginInstruction use.row cursor.output.val.length id origin)
    (reads : OriginReadsRegister origin payload)
    (entry : PeepholeRowEntry run use.row start)
    (visited : PeepholeRow input.literals.deref fi use.block.instrs 0#usize start use.column cursor)
    (atRank : run.cfg.rpo.val[rank]? = some use.row)
    (scope : ReferenceValueInScope linked.original id (use.pc run.replacement.referenceBase))
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments run.original = ok graph → graph.slist.val.length < 2 ^ 32)
    (typesFit : run.updated.val_types.val.length ≤ 2 ^ 32) :
    payload.val < cursor.fn.val_types.val.length := by
  obtain ⟨row, block, column, _, _, _, producerStart, rowAt, _, atOffset, described,
    producerEntry, site, _⟩ := recorded.source_site (List.mem_of_getElem? atRank)
  obtain ⟨instruction, before, atInstruction, scanned, defines, payloadSource⟩ :=
    site.origin_preimage_with_allocation producerEntry rowAt (List.mem_of_getElem? atOffset) described reads typesFit
  let producer : Licm.SourcePoint run.original :=
    ⟨row, block, rowAt, column, (List.getElem?_eq_some_iff.mp atInstruction).1.le⟩
  obtain ⟨producerRank, atProducerRank, earlier⟩ :=
    ReferenceFunctionCode.instruction_precedes_use linked.original run.built rowsFit verified codeFit
      atRank scope rowAt atInstruction defines
  rcases payloadSource with ⟨operand, inputRead, asPayload⟩ | ⟨_, _, allocated, within⟩
  · have operandScope := ReferenceFunctionCode.verifier_use_in_scope linked.original verified codeFit edgesFit
      rowAt atInstruction inputRead
    have represented := producerEntry.lookup_is_final_of_scope rowAt scanned producer.inRow
      linked.original rowsFit verified codeFit operand operandScope
    have chosen := represented.trans (by simpa only [replacement_deref] using asPayload)
    have rawWidth := (linked.raw_representative_with_width verified codeFit rowsFit edgesFit typesFit
      (use := producer) atProducerRank operandScope).2.2 producerEntry scanned
    change (replacementId run.rawSubstitution.slice operand).val < before.fn.val_types.val.length at rawWidth
    rw [chosen] at rawWidth
    have order : producerRank < rank ∨ (producerRank = rank ∧ producer.column ≤ use.column) := by
      rcases Prod.lex_def.mp earlier with precedingRow | ⟨sameRow, earlierColumn⟩
      · exact .inl precedingRow
      · exact .inr ⟨sameRow, earlierColumn.le⟩
    exact rawWidth.trans_le
      (producerEntry.type_prefix_before atProducerRank atRank order entry scanned visited).length_le
  · let after : Licm.SourcePoint run.original :=
      ⟨row, block, rowAt, column + 1, (List.getElem?_eq_some_iff.mp atInstruction).1⟩
    have order : producerRank < rank ∨ (producerRank = rank ∧ after.column ≤ use.column) := by
      rcases Prod.lex_def.mp earlier with precedingRow | ⟨sameRow, earlierColumn⟩
      · exact .inl precedingRow
      · exact .inr ⟨sameRow, earlierColumn⟩
    exact within.trans_le
      (producerEntry.type_prefix_before atProducerRank atRank order entry allocated visited).length_le

private theorem LinkedPeephole.raw_alias_at_write {input output fi initial final}
    {run : PeepholeExecution input output fi initial final} {coordinates : PeepholeCoordinates run}
    {source target : Program} {external : Exports}
    (linked : LinkedPeephole run coordinates source target external)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (segmentsFit : ∀ graph, ssa.verify.build_segments run.original = ok graph → graph.slist.val.length < 2 ^ 32)
    (typesFit : run.updated.val_types.val.length ≤ 2 ^ 32)
    {id representative : ssa.ValId} (lookup : replacementId run.rawSubstitution.slice id = representative)
    (changed : representative ≠ id) :
    replacementId run.rawSubstitution.slice representative = representative ∧
    ∃ pc, ReferenceWriteSite run.original run.replacement.referenceBase id pc ∧
      (ReferenceValueInScope linked.original representative pc ∨
        run.original.val_types.val.length ≤ representative.val) := by
  obtain ⟨row, block, column, opcode, initial, _, rowAt, atOpcode, defines, entry, _⟩ :=
    run.raw_alias_origin verified codeFit lookup changed
  obtain ⟨rank, _, _, _, _, _, atRank, _⟩ := entry
  let written : Licm.SourcePoint run.original :=
    ⟨row, block, rowAt, column.val + 1, (List.getElem?_eq_some_iff.mp atOpcode).1⟩
  have destination : ReferenceWriteSite run.original run.replacement.referenceBase id
      (written.pc run.replacement.referenceBase) := ReferenceWriteSite.instruction rowAt atOpcode defines
  obtain ⟨fixed, inScope⟩ := linked.raw_representative_at_use verified codeFit rowsFit segmentsFit typesFit
    (use := written) atRank ⟨_, destination, dominates_self⟩
  change replacementId run.rawSubstitution.slice (replacementId run.rawSubstitution.slice id) =
    replacementId run.rawSubstitution.slice id at fixed
  change ReferenceValueInScope linked.original (replacementId run.rawSubstitution.slice id)
      (written.pc run.replacement.referenceBase) ∨
    run.original.val_types.val.length ≤ (replacementId run.rawSubstitution.slice id).val at inScope
  rw [lookup] at fixed inScope
  exact ⟨fixed, _, destination, inScope⟩

/-- The actual production scan writes only aliases whose representatives
are already fixed, so final resolution needs no additional chain. -/
theorem LinkedPeephole.fixed_aliases {input output fi initial final}
    {run : PeepholeExecution input output fi initial final} {coordinates : PeepholeCoordinates run}
    {source target : Program} {external : Exports}
    (linked : LinkedPeephole run coordinates source target external)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (segmentsFit : ∀ graph, ssa.verify.build_segments run.original = ok graph → graph.slist.val.length < 2 ^ 32)
    (typesFit : run.updated.val_types.val.length ≤ 2 ^ 32) :
    ∀ (index : Nat) (rep : ssa.ValId), run.rawSubstitution.val[index]? = some rep →
      replacementId run.rawSubstitution.slice rep = rep := by
  intro index rep found
  have inside := (List.getElem?_eq_some_iff.mp found).1
  rw [run.raw_substitution_length verified codeFit] at inside
  have originalBefore := run.function_frame.2.1.length_le
  let value : U32 := UScalar.ofNatCore index (by scalar_tac)
  have valueAt : value.val = index := UScalar.ofNatCore_val_eq ..
  have read : replacementId run.rawSubstitution.slice value = rep := by
    change run.rawSubstitution.val[value.val]?.getD value = rep
    rw [valueAt, found]
    rfl
  by_cases same : rep = value
  · simpa only [same] using read
  · exact (linked.raw_alias_at_write verified codeFit rowsFit segmentsFit typesFit read same).1

/-- Every scoped representative fits in the table before the current
production instruction allocates its temporaries. -/
theorem LinkedPeephole.representative_width {input output fi initial final}
    {run : PeepholeExecution input output fi initial final} {coordinates : PeepholeCoordinates run}
    {source target : Program} {external : Exports}
    (linked : LinkedPeephole run coordinates source target external)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (segmentsFit : ∀ graph, ssa.verify.build_segments run.original = ok graph → graph.slist.val.length < 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32)
    {use : Licm.SourcePoint run.original} {start cursor : PeepholeRowState}
    (entry : PeepholeRowEntry run use.row start)
    (visited : PeepholeRow input.literals.deref fi use.block.instrs 0#usize start use.column cursor)
    {id : ssa.ValId} (available : ReferenceValueInScope linked.original id (use.pc run.replacement.referenceBase)) :
    (replacementId run.resolved id).val < cursor.fn.val_types.val.length := by
  have typesFit : run.updated.val_types.val.length ≤ 2 ^ 32 := by
    obtain ⟨_, fields, _⟩ := Gvn.production_substitution_frame run.applied
    rwa [congrArg ssa.SsaFunction.val_types fields]
  have witness := entry
  obtain ⟨index, _, _, _, _, _, atRank, _⟩ := witness
  obtain ⟨_, _, fits⟩ := linked.raw_representative_with_width verified codeFit rowsFit segmentsFit typesFit atRank available
  have within := run.raw_substitution_within verified codeFit
  rw [run.resolved_of_fixed_aliases tableFit within (linked.fixed_aliases verified codeFit rowsFit segmentsFit typesFit),
    run.completed_replacement tableFit within id]
  exact fits entry visited

theorem LinkedPeephole.alias_definitions_dominate {input output fi initial final}
    {run : PeepholeExecution input output fi initial final} {coordinates : PeepholeCoordinates run}
    {source target : Program} {external : Exports}
    (linked : LinkedPeephole run coordinates source target external)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (segmentsFit : ∀ graph, ssa.verify.build_segments run.original = ok graph → graph.slist.val.length < 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32) :
    AliasDefinitionsDominate linked.original (replacementId run.resolved) := by
  have typesFit : run.updated.val_types.val.length ≤ 2 ^ 32 := by
    obtain ⟨_, fields, _⟩ := Gvn.production_substitution_frame run.applied
    rwa [congrArg ssa.SsaFunction.val_types fields]
  have within := run.raw_substitution_within verified codeFit
  have fixed := linked.fixed_aliases verified codeFit rowsFit segmentsFit typesFit
  have same : ∀ value, replacementId run.resolved value = replacementId run.rawSubstitution.slice value := by
    intro value
    rw [run.resolved_of_fixed_aliases tableFit within fixed]
    exact run.completed_replacement tableFit within value
  intro value destination representativeDestination different written representativeWritten
  rw [same] at different representativeWritten
  obtain ⟨_, found, sourceWrite, repInScope | fresh⟩ :=
    linked.raw_alias_at_write verified codeFit rowsFit segmentsFit typesFit rfl (Ne.symm different)
  · have exactDestination := sourceWrite.unique (verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) codeFit) written
    obtain ⟨repWrite, wrote, precedes⟩ := repInScope
    have sameRepresentative := wrote.unique (verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) codeFit) representativeWritten
    rwa [← sameRepresentative, ← exactDestination]
  · exact (Nat.not_lt_of_ge fresh (ReferenceWriteSite.slot_bounded representativeWritten verified codeFit)).elim

end BeamcProofs.Opt.FullPassSound.Fold
