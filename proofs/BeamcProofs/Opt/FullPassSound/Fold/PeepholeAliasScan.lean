import BeamcProofs.Opt.FullPassSound.Dce.OmittedExecution
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeAliasWrite
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeRowEmission
import BeamcProofs.Opt.FullPassSound.Licm.ReferenceWalk

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok cast_usize)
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
  have samePc := firstWrite.unique (Gvn.verified_unique_destinations verified fits) secondWrite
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

private theorem entry_parameter_not_instruction_destination {f : ssa.SsaFunction}
    {entry block : ssa.SsaBlock} {id : ssa.ValId} {instruction : ssa.SsaInstr}
    (accepted : ssa.verify.verify_code f = ok 0#u8)
    (fits : Gvn.instructionCount f.blocks.val < 2 ^ 32)
    (entryRead : f.blocks.val.head? = some entry) (member : id ∈ entry.params.val)
    (blockIn : block ∈ f.blocks.val) (instructionIn : instruction ∈ block.instrs.val) :
    id ∉ verifierDestinations instruction := by
  intro written
  cases rows : f.blocks.val with
  | nil => simp [rows] at entryRead
  | cons first later =>
    have equals : first = entry := by simpa [rows] using entryRead
    subst first
    have unique := Gvn.verified_unique_destinations accepted fits
    rw [rows, List.flatMap_cons, Gvn.verifierBlockDefinitions, List.append_assoc] at unique
    apply List.disjoint_left.mp unique.disjoint member
    rw [rows, List.mem_cons] at blockIn
    rcases blockIn with rfl | laterBlock
    · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨instruction, instructionIn, written⟩)
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨block, laterBlock,
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨instruction, instructionIn, written⟩)⟩)

/-- The production scan and resolver leave the selected activation's
parameter slots fixed. The verifier excludes a second definition of one. -/
theorem PeepholeExecution.entry_alias_fixed {input output fi initial final}
    (run : PeepholeExecution input output fi initial final) {entry : ssa.SsaBlock}
    (entryRead : run.original.blocks.val.head? = some entry)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : Gvn.instructionCount run.original.blocks.val < 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32)
    (within : run.rawSubstitution.val.length ≤ run.scanned.val_types.val.length) :
    ∀ id ∈ entry.params.val, replacementId run.resolved id = id := by
  intro id belongs
  refine run.resolved_fixed_slot tableFit within (run.unchanged_alias_lookup id ?_)
  exact fun inBlock inInstruction =>
    entry_parameter_not_instruction_destination verified codeFit entryRead belongs inBlock inInstruction

end BeamcProofs.Opt.FullPassSound.Fold
