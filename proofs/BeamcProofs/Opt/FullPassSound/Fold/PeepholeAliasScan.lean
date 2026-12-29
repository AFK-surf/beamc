import BeamcProofs.Opt.FullPassSound.Dce.OmittedExecution
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeAliasWrite
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeRowEmission
import BeamcProofs.Opt.FullPassSound.Licm.ReferenceWalk
import BeamcProofs.Opt.FullPassSound.Licm.LoweringInputs

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize push_ok)
open Gvn (ReferenceWriteSite replacementId verifierDestinations)

attribute [local irreducible] Result.ok

open Lean Meta Elab Tactic in
local elab "result_head " equation:ident " = " head:ident : tactic => withMainContext do
  let proof ← getFVarId equation
  let viewed ← proof.getType
  let wanted ← resolveGlobalConstNoOverload head
  let some expression := viewed.getAppArgs[1]? | throwError "Expected a result equation"
  if expression.getAppFn.isConstOf wanted then return
  unless wanted == ``Result.ok do
    throwError "Unexpected result expression"
  let reduced ← whnf expression
  unless reduced.getAppFn.isConstOf wanted do
    throwError "Unexpected result expression"
  let explicit ← mkEq reduced viewed.getAppArgs[2]!
  replaceMainGoal [← (← getMainGoal).replaceLocalDeclDefEq proof explicit]

open Lean Meta Elab Tactic in
local elab "product_result " result:ident : tactic => withMainContext do
  unless (← whnf (← (← getFVarId result).getType)).isAppOf ``Prod do
    throwError "Expected a product result"

-- The head checks used as tactic guards can leave the goal unchanged.
set_option linter.unusedTactic false in
set_option maxHeartbeats 1200000 in
/-- The scan changes at most one substitution entry. Its key is a destination
of the current instruction, and that instruction emits no target code. -/
theorem peephole_instruction_substitution {f g : ssa.SsaFunction} {facts learned : opt.facts.Facts}
    {fi : Usize} {lit : Slice ssa.LitNode} {ins : ssa.SsaInstr}
    {origins recorded : opt.fold.PeepholeState} {before after : alloc.vec.Vec ssa.SsaInstr}
    (ran : opt.fold.peephole_instr f facts fi lit ins origins before = ok (g, learned, recorded, after)) :
    recorded.subst = origins.subst ∨ ∃ dst replacement,
      dst ∈ verifierDestinations ins ∧
      opt.fold.subst_set origins.subst dst replacement = ok recorded.subst ∧ after = before := by
  unfold opt.fold.peephole_instr at ran
  rw [bind_eq_ok] at ran
  obtain ⟨rewritten, substituted, ran⟩ := ran
  rw [bind_eq_ok] at ran
  obtain ⟨⟨middle, midFacts, opcode, midCode, aliases, midOrigins, keep⟩, prepared, ran⟩ := ran
  have classified : aliases = origins.subst ∨ ∃ dst replacement,
      dst ∈ Gvn.verifierDestinations rewritten ∧
      opt.fold.subst_set origins.subst dst replacement = ok aliases ∧ keep = false ∧ midCode = before := by
    clear ran substituted
    cases rewritten
    case' Prim _ op _ exit =>
      cases op
      case' Cmp comparison => cases comparison <;> cases exit
      case' FloatBox => cases exit
    all_goals
      repeat' first
        | exact Or.inl rfl
        | (result_head prepared = Result.ok
           solve | simp only [Result.ok.injEq, Prod.mk.injEq, Bool.true_eq_false, Bool.false_eq_true,
             and_false] at prepared)
        | (result_head prepared = Result.ok
           cases Result.ok_injective prepared
           exact Or.inl rfl)
        | (result_head prepared = Result.ok
           cases Result.ok_injective prepared
           apply Or.inr
           refine ⟨_, _, ?_, ‹opt.fold.subst_set _ _ _ = _›, rfl, rfl⟩
           first
           | exact List.mem_cons_self
           | simp only [Gvn.verifierDestinations]
             apply List.mem_of_getElem?
             exact vector_index.mp (by assumption))
        | (have earlier := read
           result_head prepared = Result.ok
           have inserted := Result.ok_injective prepared
           clear prepared read
           cases inserted
           have prepared := earlier
           clear earlier)
        | dsimp only at prepared
        | (change Std.bind _ _ = _ at prepared
           rw [bind_eq_ok] at prepared
           obtain ⟨value, read, prepared⟩ := prepared
           first
           | (result_head read = Result.ok; cases Result.ok_injective read; clear read)
           | (result_head read = opt.fold.subst_set; skip)
           | (result_head read = alloc.vec.Vec.index; skip)
           | (result_head read = opt.fold.set_origin; clear read)
           | (product_result value
              rcases value with ⟨a, b, c, d, e, f, g⟩
              result_head prepared = Result.ok
              have result := Result.ok_injective prepared
              clear prepared
              cases result
              have prepared := read
              clear read)
           | (cases value <;> clear read))
        | split at prepared
    case UnboxI64.Boxed.true.refl.false.true =>
      rename_i intermediate
      result_head intermediate = Result.ok
      have oldAlias := (Prod.mk.inj (Result.ok_injective prepared)).1
      have finalAlias := congrArg (fun result : ssa.SsaInstr × alloc.vec.Vec ssa.ValId ×
        alloc.vec.Vec opt.fold.Origin × Bool => result.2.1) (Result.ok_injective intermediate)
      exact Or.inl (finalAlias.symm.trans oldAlias.symm)
    all_goals
      have h := Result.ok_injective (by assumption : _ = ok (opcode, aliases, midOrigins, false))
      simp at h
  rcases classified with unchanged | ⟨dst, replacement, defines, changed, erased, rfl⟩
  · cases keep
    · cases Result.ok_injective ran
      exact .inl unchanged
    · change Std.bind (alloc.vec.Vec.push midCode opcode) _ = _ at ran
      rw [bind_eq_ok] at ran
      obtain ⟨_, _, ran⟩ := ran
      cases Result.ok_injective ran
      exact .inl unchanged
  · subst keep
    cases Result.ok_injective ran
    obtain ⟨outputs, collects⟩ := Dce.production_definitions_exist rewritten
    have oldCollects := (Gvn.production_operand_substitution_frame substituted).2.1.symm.trans collects
    rw [← Dce.production_destinations collects, Dce.production_destinations oldCollects] at defines
    exact .inr ⟨_, _, defines, changed, rfl⟩

/-- The cursor and starting state determine a unique production row state. -/
theorem PeepholeRow.deterministic {literals fi original start initial cursor other a b}
    (left : PeepholeRow literals fi original start initial cursor a)
    (right : PeepholeRow literals fi original start initial other b) (sameCursor : cursor = other) : a = b := by
  induction left generalizing other b with
  | start =>
    cases right with
    | start => rfl
    | next prior _ _ =>
      have bound := prior.start_le
      omega
  | @next i before after instruction prior read ran ih =>
    cases right with
    | start =>
      have bound := prior.start_le
      omega
    | @next j otherState result candidate rightPrior rightRead rightRan =>
      have same : j = i := UScalar.eq_of_val_eq (by omega)
      subst j
      cases ih rightPrior rfl
      cases Option.some.inj (read.symm.trans rightRead)
      cases after
      cases b
      cases Result.ok_injective (ran.symm.trans rightRan)
      rfl

/-- Each actual instruction visit can change only a destination of that
instruction. A protected lookup stays fixed through the entire row. -/
theorem PeepholeRow.protect_alias {literals fi original start initial cursor final}
    (sweep : PeepholeRow literals fi original start initial cursor final) (id : ssa.ValId)
    (untouched : ∀ {column instruction}, start.val ≤ column → column < cursor →
      original.val[column]? = some instruction → id ∉ verifierDestinations instruction) :
    replacementId final.origins.subst.slice id = replacementId initial.origins.subst.slice id := by
  induction sweep with
  | start => rfl
  | @next column before after instruction earlier found step ih =>
    have previous := ih (fun bound within read => untouched bound (within.trans (Nat.lt_succ_self _)) read)
    rcases peephole_instruction_substitution step with unchanged | ⟨dst, rep, defined, assigned, _⟩
    · rw [unchanged, previous]
    · have different : id ≠ dst := fun eq => untouched earlier.start_le (Nat.lt_succ_self _) found (eq.symm ▸ defined)
      exact ((peephole_alias_write assigned).2 id different).trans previous

theorem PeepholeRow.alias_origin {literals fi original start initial cursor final}
    (sweep : PeepholeRow literals fi original start initial cursor final) (id : ssa.ValId)
    (changed : replacementId final.origins.subst.slice id ≠ replacementId initial.origins.subst.slice id) :
    ∃ column instruction, start.val ≤ column ∧ column < cursor ∧
      original.val[column]? = some instruction ∧ id ∈ verifierDestinations instruction := by
  classical
  by_contra missing
  apply changed (sweep.protect_alias id ?_)
  intro column instruction later earlier found defines
  exact missing ⟨column, instruction, later, earlier, found, defines⟩

/-- Since the production traversal visits each original row at most once,
it leaves the alias of every value outside the instruction destinations fixed. -/
theorem PeepholeBlocks.protect_alias {lits fi cfg start initial cursor final}
    (sweep : PeepholeBlocks lits fi cfg start initial cursor final) (unique : cfg.rpo.val.Nodup)
    (id : ssa.ValId) (untouched : ∀ {block instruction}, block ∈ initial.fn.blocks.val →
      instruction ∈ block.instrs.val → id ∉ verifierDestinations instruction) :
    replacementId final.origins.subst.slice id = replacementId initial.origins.subst.slice id := by
  induction sweep with
  | start => rfl
  | @next position row before after earlier atRow changed ih =>
    have beforeVisit : before.fn.blocks.val[row.val]? = initial.fn.blocks.val[row.val]? :=
      earlier.unvisited_row (by
        intro index _ prior found
        have equal := unique.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp found).1 (found.trans atRow.symm)
        omega)
    cases changed with
    | change fetched scan _ _ =>
      have originalRow := beforeVisit.symm.trans (by simpa only [cast_usize] using fetched)
      have stayed := scan.protect_alias id (fun _ _ found =>
        untouched (List.mem_of_getElem? originalRow) (List.mem_of_getElem? found))
      exact stayed.trans ih

/-- A changed alias comes from an instruction at an already visited
reverse-postorder position in the input of this traversal. -/
theorem PeepholeBlocks.alias_origin {lits fi cfg start initial cursor final}
    (sweep : PeepholeBlocks lits fi cfg start initial cursor final) (unique : cfg.rpo.val.Nodup)
    (id : ssa.ValId)
    (changed : replacementId final.origins.subst.slice id ≠ replacementId initial.origins.subst.slice id) :
    ∃ (index : Nat) (row : U32) (block : ssa.SsaBlock) (column : Nat) (instruction : ssa.SsaInstr),
      start.val ≤ index ∧ index < cursor ∧ cfg.rpo.val[index]? = some row ∧
        initial.fn.blocks.val[row.val]? = some block ∧ block.instrs.val[column]? = some instruction ∧
        id ∈ verifierDestinations instruction := by
  induction sweep with
  | start => exact (changed rfl).elim
  | @next position row before after earlier atRow visit ih =>
    by_cases previous : replacementId before.origins.subst.slice id = replacementId initial.origins.subst.slice id
    swap
    · obtain ⟨i, b, block, j, instruction, startAt, past, loc, blockAt, codeAt, defines⟩ := ih previous
      exact ⟨i, b, block, j, instruction, startAt, past.trans (Nat.lt_succ_self _), loc, blockAt, codeAt, defines⟩
    have beforeVisit : before.fn.blocks.val[row.val]? = initial.fn.blocks.val[row.val]? :=
      earlier.unvisited_row (by
        intro index _ prior found
        have equal := unique.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp found).1 (found.trans atRow.symm)
        omega)
    have startAt := earlier.start_le
    cases visit with
    | change fetched scan _ _ =>
      have originalRow := beforeVisit.symm.trans (by simpa only [cast_usize] using fetched)
      obtain ⟨j, instruction, _, _, codeAt, defines⟩ := scan.alias_origin id (fun equal => changed (equal.trans previous))
      exact ⟨position.val, row, _, j, instruction, startAt, Nat.lt_succ_self _, atRow, originalRow, codeAt, defines⟩

/-- A finished row cannot have its alias overwritten by the remaining
production traversal. Such a write would define the same source slot twice. -/
theorem PeepholeBlocks.keep_earlier_alias {lits fi cfg start initial final cursor}
    {index : Usize} {mid : PeepholeBlockState}
    (passed : PeepholeBlocks lits fi cfg start initial index.val mid)
    (remaining : PeepholeBlocks lits fi cfg index mid cursor final)
    (unique : cfg.rpo.val.Nodup) (verified : ssa.verify.verify_code initial.fn = ok 0#u8)
    (fits : Gvn.instructionCount initial.fn.blocks.val < 2 ^ 32) (id : ssa.ValId)
    (learned : replacementId mid.origins.subst.slice id ≠ replacementId initial.origins.subst.slice id) :
    replacementId final.origins.subst.slice id = replacementId mid.origins.subst.slice id := by
  classical
  by_contra conflict
  obtain ⟨earlier, first, firstBlock, firstColumn, firstInstruction, _, before, firstVisit,
    firstAt, firstCode, firstDefinition⟩ := passed.alias_origin unique id learned
  obtain ⟨later, second, secondBlock, secondColumn, secondInstruction, after, _, secondVisit,
    secondAt, secondCode, secondDefinition⟩ := remaining.alias_origin unique id conflict
  have intact : mid.fn.blocks.val[second.val]? = initial.fn.blocks.val[second.val]? :=
    passed.unvisited_row (by
      intro candidate _ visited earlierVisit
      have equal := unique.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp earlierVisit).1
        (earlierVisit.trans secondVisit.symm)
      omega)
  have secondOriginal := intact.symm.trans secondAt
  have firstWrite := ReferenceWriteSite.instruction (base := 0) firstAt firstCode firstDefinition
  have secondWrite := ReferenceWriteSite.instruction (base := 0) secondOriginal secondCode secondDefinition
  have samePc := firstWrite.unique (Gvn.verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) fits) secondWrite
  let firstPoint : Licm.SourcePoint initial.fn := ⟨first, firstBlock, firstAt, firstColumn + 1,
    (List.getElem?_eq_some_iff.mp firstCode).1⟩
  let secondPoint : Licm.SourcePoint initial.fn := ⟨second, secondBlock, secondOriginal, secondColumn + 1,
    (List.getElem?_eq_some_iff.mp secondCode).1⟩
  have coincide : firstPoint.pc 0 = secondPoint.pc 0 := samePc
  have sameRow : first = second := congrArg Licm.SourcePoint.row (Licm.SourcePoint.pc_injective coincide)
  rw [sameRow] at firstVisit
  have sameVisit := unique.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp firstVisit).1 (firstVisit.trans secondVisit.symm)
  omega

theorem PeepholeExecution.initial_alias_lookup {input output fi initial final}
    (run : PeepholeExecution input output fi initial final) (id : ssa.ValId) :
    replacementId run.initialState.subst.slice id = id := by
  unfold replacementId
  change run.initialState.subst.val[id.val]?.getD id = id
  cases read : run.initialState.subst.val[id.val]? with
  | none => rfl
  | some found => exact Gvn.production_initial_alias_lookup run.identity read

theorem PeepholeExecution.unchanged_alias_lookup {input output fi initial final}
    (run : PeepholeExecution input output fi initial final) (id : ssa.ValId)
    (untouched : ∀ {block instruction}, block ∈ run.original.blocks.val →
      instruction ∈ block.instrs.val → id ∉ verifierDestinations instruction) :
    replacementId run.rawSubstitution.slice id = id := by
  obtain ⟨_, visits⟩ := peephole_blocks
    (initial := ⟨initial, run.original, run.initialState⟩) (by simp) run.rows
  rw [visits.protect_alias (Gvn.production_block_rpo_nodup (Gvn.production_cfg_rpo run.built)) id untouched]
  exact run.initial_alias_lookup id

theorem PeepholeBlockStage.keeps_alias {input output fi initial final}
    {run : PeepholeExecution input output fi initial final} {state : PeepholeBlockState}
    (actual : PeepholeBlockStage run state) (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (fits : Gvn.instructionCount run.original.blocks.val < 2 ^ 32) {id representative : ssa.ValId}
    (found : state.origins.subst.val[id.val]? = some representative) (different : id ≠ representative) :
    run.rawSubstitution.val[id.val]? = some representative := by
  obtain ⟨cursor, _, visited, remaining⟩ := actual
  have previous : replacementId state.origins.subst.slice id = representative := by
    change state.origins.subst.val[id.val]?.getD id = representative
    rw [found]
    rfl
  have learned : replacementId state.origins.subst.slice id ≠ replacementId run.initialState.subst.slice id := by
    rw [previous, run.initial_alias_lookup]
    exact Ne.symm different
  have preserved := visited.keep_earlier_alias remaining
    (Gvn.production_block_rpo_nodup (Gvn.production_cfg_rpo run.built)) verified fits id learned
  change run.rawSubstitution.val[id.val]?.getD id = _ at preserved
  rw [previous] at preserved
  cases read : run.rawSubstitution.val[id.val]? with
  | none => exact (different (by simpa only [read, Option.getD_none] using preserved)).elim
  | some final => exact congrArg some (by simpa only [read, Option.getD_some] using preserved)

/-- Types added by a reached instruction prefix keep their indices
and types through the rest of the production scan and substitution. -/
theorem PeepholeRowEntry.type_prefixes {input output fi initial final}
    {run : PeepholeExecution input output fi initial final} {row : U32}
    {start current : PeepholeRowState} {sourceBlock : ssa.SsaBlock} {column : Nat}
    (entry : PeepholeRowEntry run row start)
    (atRow : run.original.blocks.val[row.val]? = some sourceBlock)
    (reached : PeepholeRow input.literals.deref fi sourceBlock.instrs 0#usize start column current)
    (inside : column ≤ sourceBlock.instrs.val.length) :
    run.original.val_types.val <+: current.fn.val_types.val ∧
      current.fn.val_types.val <+: run.updated.val_types.val := by
  obtain ⟨index, next, before, after, origins, block, atRpo, _, originalAt, stateAt,
    earlier, changed, later⟩ := entry
  cases Option.some.inj (atRow.symm.trans originalAt)
  have priorTypes := earlier.function_frame.2.1
  have sourceTypes : run.original.val_types.val <+: start.fn.val_types.val := by
    rw [stateAt]
    exact priorTypes
  refine ⟨sourceTypes.trans reached.instruction_frame.types, ?_⟩
  have unique := Gvn.production_block_rpo_nodup (Gvn.production_cfg_rpo run.built)
  have originalRow : before.fn.blocks.val[(UScalar.cast .Usize row).val]? = some sourceBlock := by
    rw [cast_usize, earlier.unvisited_row]
    · exact atRow
    · intro position _ past found
      have equal := unique.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp atRpo).1
        (atRpo.trans found.symm)
      omega
  obtain ⟨_, fields, _⟩ := Gvn.production_substitution_frame run.applied
  have finalTypes := congrArg ssa.SsaFunction.val_types fields
  rw [finalTypes]
  have following := later.function_frame.2.1
  refine List.IsPrefix.trans ?_ following
  cases changed with
  | @change old restored processed term found sweep _ _ =>
    cases Option.some.inj (originalRow.symm.trans found)
    cases stateAt
    have capacity : sourceBlock.instrs.val.length ≤ Usize.max := sourceBlock.instrs.slice.property
    let cursor : Usize := UScalar.ofNatCore column (by scalar_tac)
    have cursorAt : cursor.val = column := UScalar.ofNatCore_val_eq ..
    obtain ⟨middle, through, suffix⟩ := sweep.split_at (atIndex := cursor) (by simp)
      (by rwa [cursorAt])
    have same := through.deterministic reached cursorAt
    subst middle
    exact suffix.instruction_frame.types

/-- A new slot allocated by a reached instruction keeps its production
type through the remaining scan and final substitution. Its ID is outside
the original source value table. -/
theorem PeepholeRowEntry.allocated_type {input output fi initial final}
    {run : PeepholeExecution input output fi initial final} {row : U32}
    {start current : PeepholeRowState} {sourceBlock : ssa.SsaBlock} {column : Nat}
    {prior : ssa.SsaFunction} {facts : opt.facts.Facts}
    {ty : ssa.ValType} {fact : witness.ValFact} {id : ssa.ValId}
    (entry : PeepholeRowEntry run row start)
    (atRow : run.original.blocks.val[row.val]? = some sourceBlock)
    (reached : PeepholeRow input.literals.deref fi sourceBlock.instrs 0#usize start column current)
    (inside : column ≤ sourceBlock.instrs.val.length)
    (priorTypes : run.original.val_types.val <+: prior.val_types.val)
    (allocated : opt.rewrite.new_val prior facts fi ty fact = ok (id, current.fn, current.facts))
    (fits : run.updated.val_types.val.length ≤ 2 ^ 32) :
    run.updated.val_types.val[id.val]? = some ty ∧ run.original.val_types.val.length ≤ id.val := by
  obtain ⟨selected, added, _, _⟩ := new_value_shape allocated
  obtain ⟨_, remaining⟩ := entry.type_prefixes atRow reached inside
  have count := remaining.length_le
  rw [added, List.length_append, List.length_singleton] at count
  have index : id.val = prior.val_types.val.length := by
    rw [selected]
    exact InterfProofs.cast_u32 prior.val_types.len (by
      change prior.val_types.val.length ≤ U32.max
      scalar_tac)
  refine ⟨?_, index.symm ▸ priorTypes.length_le⟩
  obtain ⟨suffix, outputTypes⟩ := remaining
  rw [index, ← outputTypes, added, List.append_assoc,
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- A reaching snapshot keeps an alias whose defining instruction has
already run. A later visit cannot redefine the same original slot. -/
theorem PeepholeRowEntry.keeps_instruction_alias {input output fi initial final}
    {run : PeepholeExecution input output fi initial final} {row : U32}
    {start current : PeepholeRowState} {sourceBlock : ssa.SsaBlock}
    {column position : Nat} {instruction : ssa.SsaInstr} {dst representative : ssa.ValId}
    (entry : PeepholeRowEntry run row start)
    (atRow : run.original.blocks.val[row.val]? = some sourceBlock)
    (atInstruction : sourceBlock.instrs.val[column]? = some instruction)
    (reached : PeepholeRow input.literals.deref fi sourceBlock.instrs 0#usize start position current)
    (passed : column < position) (positionAt : position ≤ sourceBlock.instrs.val.length)
    (written : dst ∈ verifierDestinations instruction)
    (aliasAt : current.origins.subst.val[dst.val]? = some representative)
    (different : dst ≠ representative)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (fits : Gvn.instructionCount run.original.blocks.val < 2 ^ 32) :
    run.rawSubstitution.val[dst.val]? = some representative := by
  obtain ⟨index, next, before, after, origins, block, atRpo, nextAt, originalAt, stateAt,
    earlier, changed, later⟩ := entry
  cases Option.some.inj (atRow.symm.trans originalAt)
  have unique := Gvn.production_block_rpo_nodup (Gvn.production_cfg_rpo run.built)
  have originalRow : before.fn.blocks.val[(UScalar.cast .Usize row).val]? = some sourceBlock := by
    rw [cast_usize, earlier.unvisited_row]
    · exact atRow
    · intro position _ past found
      have equal := unique.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp atRpo).1
        (atRpo.trans found.symm)
      omega
  have stage : PeepholeBlockStage run after := by
    refine ⟨next, origins, ?_, later⟩
    rw [nextAt]
    exact .next earlier atRpo changed
  apply stage.keeps_alias verified fits (id := dst) (representative := representative) _ different
  cases changed with
  | @change old restored processed term found sweep _ _ =>
    cases Option.some.inj (originalRow.symm.trans found)
    cases stateAt
    have capacity : sourceBlock.instrs.val.length ≤ Usize.max := sourceBlock.instrs.slice.property
    let cursor : Usize := UScalar.ofNatCore position (by scalar_tac)
    have cursorAt : cursor.val = position := UScalar.ofNatCore_val_eq ..
    obtain ⟨middle, through, suffix⟩ := sweep.split_at (atIndex := cursor) (by simp)
      (by rw [cursorAt]; omega)
    have same : middle = current := through.deterministic reached cursorAt
    subst middle
    have uniqueDestinations := Gvn.verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) fits
    have preserves := suffix.protect_alias dst (by
      intro position _ laterAt _ otherAt registered
      have originalWrite := ReferenceWriteSite.instruction (base := 0) atRow atInstruction written
      have otherWrite := ReferenceWriteSite.instruction (base := 0) atRow otherAt registered
      have samePosition := originalWrite.unique uniqueDestinations otherWrite
      rw [cursorAt] at laterAt
      omega)
    change processed.origins.subst.val[dst.val]?.getD dst =
      current.origins.subst.val[dst.val]?.getD dst at preserves
    rw [aliasAt, Option.getD_some] at preserves
    change processed.origins.subst.val[dst.val]? = some representative
    cases finalAt : processed.origins.subst.val[dst.val]? with
    | none => exact (different (by simpa only [finalAt, Option.getD_none] using preserves)).elim
    | some actual => exact congrArg some (by simpa only [finalAt, Option.getD_some] using preserves)

private theorem PeepholeBlocks.append {lits fi cfg start initial middle stage cursor final}
    (earlier : PeepholeBlocks lits fi cfg start initial stage.val middle)
    (later : PeepholeBlocks lits fi cfg stage middle cursor final) :
    PeepholeBlocks lits fi cfg start initial cursor final := by
  induction later with
  | start => exact earlier
  | next _ currentAt visit ih => exact .next ih currentAt visit

/-- Intermediate lookups from a real row prefix persist to the raw final
table. The defining instruction is either from this row or was already
recorded at its entry. -/
theorem PeepholeRowEntry.keeps_alias {input output fi initial final}
    {run : PeepholeExecution input output fi initial final} {row : U32}
    {start current : PeepholeRowState} {block : ssa.SsaBlock}
    {position : Nat} {id representative : ssa.ValId}
    (entry : PeepholeRowEntry run row start)
    (atRow : run.original.blocks.val[row.val]? = some block)
    (reached : PeepholeRow input.literals.deref fi block.instrs 0#usize start position current)
    (positionAt : position ≤ block.instrs.val.length)
    (aliasAt : current.origins.subst.val[id.val]? = some representative)
    (different : id ≠ representative)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (fits : Gvn.instructionCount run.original.blocks.val < 2 ^ 32) :
    run.rawSubstitution.val[id.val]? = some representative := by
  by_cases same : start.origins.subst.val[id.val]? = some representative
  · obtain ⟨index, next, before, after, origins, _, atRpo, nextAt, _, stateAt, earlier, changed, later⟩ := entry
    have fromBefore : PeepholeBlocks input.literals fi run.cfg index before next.val after := by
      rw [nextAt]
      exact .next .start atRpo changed
    have stage : PeepholeBlockStage run before :=
      ⟨index, origins, earlier, fromBefore.append later⟩
    rw [stateAt] at same
    exact stage.keeps_alias verified fits same different
  · have newAlias : replacementId current.origins.subst.slice id ≠ replacementId start.origins.subst.slice id := by
      unfold replacementId
      change current.origins.subst.val[id.val]?.getD id ≠ start.origins.subst.val[id.val]?.getD id
      rw [aliasAt, Option.getD_some]
      cases found : start.origins.subst.val[id.val]? with
      | none => exact Ne.symm different
      | some other => exact fun eq => same (found.trans (congrArg some eq.symm))
    obtain ⟨_, instruction, _, passed, atInstruction, defines⟩ := reached.alias_origin id newAlias
    exact entry.keeps_instruction_alias atRow atInstruction reached passed positionAt defines aliasAt different verified fits

private theorem parameter_not_instruction_destination {f : ssa.SsaFunction}
    {row other : Nat} {entry block : ssa.SsaBlock} {id : ssa.ValId} {instruction : ssa.SsaInstr}
    (accepted : ssa.verify.verify_code f = ok 0#u8)
    (fits : Gvn.instructionCount f.blocks.val < 2 ^ 32)
    (entryRead : f.blocks.val[row]? = some entry) (member : id ∈ entry.params.val)
    (blockRead : f.blocks.val[other]? = some block) (instructionIn : instruction ∈ block.instrs.val) :
    id ∉ verifierDestinations instruction := by
  intro written
  have unique := List.nodup_flatMap.mp (Gvn.verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify accepted) fits)
  have defined : id ∈ block.instrs.val.flatMap verifierDestinations :=
    List.mem_flatMap.mpr ⟨instruction, instructionIn, written⟩
  obtain ⟨rowInside, rowAt⟩ := List.getElem?_eq_some_iff.mp entryRead
  obtain ⟨otherInside, otherAt⟩ := List.getElem?_eq_some_iff.mp blockRead
  have separated := List.pairwise_iff_getElem.mp unique.2
  rcases Nat.lt_trichotomy row other with earlier | rfl | later
  · exact separated row other rowInside otherInside earlier
      (rowAt.symm ▸ List.mem_append_left _ member) (otherAt.symm ▸ List.mem_append_right _ defined)
  · cases Option.some.inj (entryRead.symm.trans blockRead)
    have inside := unique.1 entry (List.mem_of_getElem? entryRead)
    exact List.disjoint_left.mp (List.Nodup.disjoint inside) member defined
  · exact separated other row otherInside rowInside later
      (otherAt.symm ▸ List.mem_append_right _ defined) (rowAt.symm ▸ List.mem_append_left _ member)

/-- A block parameter is never the destination of a production alias
assignment. This is true for entry parameters and loop-carried values. -/
theorem PeepholeExecution.parameter_alias_fixed {input output fi initial final}
    (run : PeepholeExecution input output fi initial final) {row : Nat} {block : ssa.SsaBlock}
    (blockAt : run.original.blocks.val[row]? = some block)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : Gvn.instructionCount run.original.blocks.val < 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32)
    (within : run.rawSubstitution.val.length ≤ run.scanned.val_types.val.length) :
    ∀ id ∈ block.params.val, replacementId run.resolved id = id := by
  intro id belongs
  refine run.resolved_fixed_slot tableFit within (run.unchanged_alias_lookup id ?_)
  intro candidate opcode inBlock inCode
  obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp inBlock
  exact parameter_not_instruction_destination verified codeFit blockAt belongs found inCode

/-- The production scan and resolver leave the selected activation's
parameter slots fixed. The verifier excludes a second definition of one. -/
theorem PeepholeExecution.entry_alias_fixed {input output fi initial final}
    (run : PeepholeExecution input output fi initial final) {entry : ssa.SsaBlock}
    (entryRead : run.original.blocks.val.head? = some entry)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : Gvn.instructionCount run.original.blocks.val < 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32)
    (within : run.rawSubstitution.val.length ≤ run.scanned.val_types.val.length) :
    ∀ id ∈ entry.params.val, replacementId run.resolved id = id :=
  run.parameter_alias_fixed (by simpa only [List.head?_eq_getElem?] using entryRead)
    verified codeFit tableFit within

private theorem identity_substitution_length {count : Usize} {aliases : alloc.vec.Vec ssa.ValId}
    (created : opt.rewrite.identity_subst count = ok aliases) :
    aliases.val.length = count.val := by
  unfold opt.rewrite.identity_subst opt.rewrite.identity_subst_loop at created
  refine Extracted.loop_partial _
    (fun (values, index) => values.val.length = index.val ∧ index.val ≤ count.val)
    (fun values => values.val.length = count.val)
    ?_ _ ⟨rfl, Nat.zero_le _⟩ _ created
  rintro ⟨values, index⟩ ⟨length, inside⟩
  constructor
  · intro result finished
    simp only [opt.rewrite.identity_subst_loop.body, lift, bind_ok] at finished
    split at finished
    · simp [bind_eq_ok] at finished
    · rename_i past
      cases ControlFlow.done.inj (Result.ok_injective finished)
      change ¬ index.val < count.val at past
      omega
  · rintro ⟨next, later⟩ step
    simp only [opt.rewrite.identity_subst_loop.body, lift, bind_ok] at step
    split at step
    · rename_i continues
      simp only [bind_eq_ok] at step
      obtain ⟨pushed, appended, advanced, counted, step⟩ := step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      change pushed.val.length = advanced.val ∧ advanced.val ≤ count.val
      rw [push_ok _ _ _ appended, List.length_append, List.length_singleton, length, add1_ok _ _ counted]
      exact ⟨rfl, Nat.succ_le_of_lt continues⟩
    · simp at step

private theorem PeepholeRow.alias_length {lits fi original start initial cursor final}
    (sweep : PeepholeRow lits fi original start initial cursor final)
    (destinations : ∀ instruction ∈ original.val, ∀ dst ∈ verifierDestinations instruction,
      dst.val < initial.origins.subst.val.length) :
    final.origins.subst.val.length = initial.origins.subst.val.length := by
  induction sweep with
  | start => rfl
  | next _ found ran ih =>
    rcases peephole_instruction_substitution ran with unchanged | ⟨dst, _, defines, wrote, _⟩
    · rw [unchanged, ih]
    · have inside := destinations _ (List.mem_of_getElem? found) dst defines
      have updated := peephole_set_old_alias (ih.symm ▸ inside) wrote
      rw [updated, alloc.vec.Vec.set_val_eq, List.length_set, ih]

private theorem PeepholeBlocks.alias_length {lits fi cfg start initial cursor final}
    (scan : PeepholeBlocks lits fi cfg start initial cursor final) (unique : cfg.rpo.val.Nodup)
    (destinations : ∀ block ∈ initial.fn.blocks.val, ∀ instruction ∈ block.instrs.val,
      ∀ dst ∈ verifierDestinations instruction, dst.val < initial.origins.subst.val.length) :
    final.origins.subst.val.length = initial.origins.subst.val.length := by
  induction scan with
  | start => rfl
  | @next position row before after earlier atRow changed ih =>
    have intact := earlier.unvisited_row (row := row) (by
      intro index _ prior found
      have equal := unique.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp found).1
        (found.trans atRow.symm)
      omega)
    cases changed with
    | change fetched sweep _ _ =>
      have old := intact.symm.trans (by simpa only [cast_usize] using fetched)
      exact (sweep.alias_length (fun instruction member dst defined =>
        ih.symm ▸ destinations _ (List.mem_of_getElem? old) instruction member dst defined)).trans ih

/-- Peephole never grows the initial alias vector when SSA verification
bounds all original destinations. Synthetic slots are filled at the end. -/
theorem PeepholeExecution.raw_substitution_length {input output fi initial final}
    (run : PeepholeExecution input output fi initial final)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (fits : Gvn.instructionCount run.original.blocks.val < 2 ^ 32) :
    run.rawSubstitution.val.length = run.original.val_types.val.length := by
  obtain ⟨origins, scan⟩ := peephole_blocks (initial := ⟨initial, run.original, run.initialState⟩)
    (by simp) run.rows
  have width : run.initialState.subst.val.length = run.original.val_types.val.length :=
    identity_substitution_length run.identity
  have nodup := Gvn.production_block_rpo_nodup (Gvn.production_cfg_rpo run.built)
  exact (scan.alias_length nodup (fun block member instruction located dst defined =>
    width.symm ▸ Licm.verified_destination_bounds verified fits member located dst defined)).trans width

/-- The completed production scan allocates enough type slots for the
substitution table it passes to the final resolver. -/
theorem PeepholeExecution.raw_substitution_within {input output fi initial final}
    (run : PeepholeExecution input output fi initial final)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (fits : Gvn.instructionCount run.original.blocks.val < 2 ^ 32) :
    run.rawSubstitution.val.length ≤ run.scanned.val_types.val.length := by
  obtain ⟨_, scan⟩ := peephole_blocks (initial := ⟨initial, run.original, run.initialState⟩)
    (by simp) run.rows
  rw [run.raw_substitution_length verified fits]
  exact scan.function_frame.2.1.length_le

end BeamcProofs.Opt.FullPassSound.Fold
