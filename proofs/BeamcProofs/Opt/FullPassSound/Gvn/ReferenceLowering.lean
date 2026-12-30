import BeamcProofs.Opt.Preserve.Facts
import BeamcProofs.Opt.FullPassSound.Gvn.ReferenceCode

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Extracted
open Extracted.CoreToFullSsa (blockPc)

private theorem mapM_success_of_members {α β : Type} {items : List α} {translate : α → Option β}
    (success : ∀ item ∈ items, ∃ code, translate item = some code) :
    ∃ codes, items.mapM translate = some codes := by
  induction items with
  | nil => exact ⟨[], rfl⟩
  | cons item rest ih =>
    obtain ⟨code, translated⟩ := success item (List.mem_cons_self ..)
    obtain ⟨codes, tail⟩ := ih (fun member inside => success member (List.mem_cons_of_mem _ inside))
    refine ⟨code :: codes, ?_⟩
    simp [List.mapM_cons, translated, tail]

theorem reference_function_success {f : ssa.SsaFunction} {base : Nat}
    {link : CoreToFullSsa.Link} {entry : ssa.SsaBlock}
    (entryAt : f.blocks.val.head? = some entry)
    (instructions : ∀ row ∈ f.blocks.val, ∀ i ∈ row.instrs.val,
      ∃ lowered, CoreToFullSsa.instr f base entry.params.val i link = some lowered)
    (terminators : ∀ row ∈ f.blocks.val,
      ∃ lowered, CoreToFullSsa.term f base entry.params.val (fun _ => none) row.term link = some lowered) :
    ∃ body, CoreToFullSsa.function f base (fun _ => none) link = some body := by
  obtain ⟨rows, compiled⟩ := mapM_success_of_members
    (items := f.blocks.val) (translate := fun row => CoreToFullSsa.block f base entry.params.val
      (fun _ => none) row link) (by
    intro row inside
    obtain ⟨body, lowered⟩ := mapM_success_of_members (instructions row inside)
    obtain ⟨term, finished⟩ := terminators row inside
    exact ⟨body ++ [.control term], by simp [CoreToFullSsa.block, lowered, finished]⟩)
  exact ⟨rows.flatten.toArray, by simp [CoreToFullSsa.function, entryAt, compiled]⟩

private theorem GvnExecution.selected_instruction_lowering {input optimized : ssa.SsaProgram}
    {fi : Usize} {removed : U32} (run : GvnExecution input optimized fi removed)
    {source : Program} (code : ReferenceFunctionCode source run.original run.referenceBase)
    {runtime : Runtime World}
    (originalLink : code.link = CoreToFullSsa.programLink (funIndex := none) input)
    (scannedSound : ScannedOperands code runtime run.scanned)
    (resolvedSound : ScopedAliases code runtime run.resolved)
    {row column : Nat} {final : ssa.SsaBlock} {edited : ssa.SsaInstr}
    (rowAt : run.updated.blocks.val[row]? = some final)
    (instrAt : final.instrs.val[column]? = some edited) :
    ∃ lowered, CoreToFullSsa.instr run.updated run.referenceBase code.entry.params.val edited
      (CoreToFullSsa.programLink (funIndex := none) optimized) = some lowered := by
  have rowInside : row < run.original.blocks.val.length :=
    run.block_count ▸ (List.getElem?_eq_some_iff.mp rowAt).1
  obtain ⟨scanned, compacted, mid, final', scanAt, _, _, compact, midAt, rewrite, finalAt, _, _, finstrs, _⟩ :=
    run.final_block (List.getElem?_eq_getElem rowInside)
  cases Option.some.inj (finalAt.symm.trans rowAt)
  rw [finstrs] at instrAt
  have colInside : column < compacted.instrs.val.length :=
    rewrite.code.1 ▸ (List.getElem?_eq_some_iff.mp instrAt).1
  obtain ⟨changed, updatedAt, edit⟩ := rewrite.code.2 column _ (List.getElem?_eq_getElem colInside)
  cases Option.some.inj (updatedAt.symm.trans instrAt)
  have compactAt := List.getElem?_eq_getElem colInside
  nth_rw 1 [compact.instructions] at compactAt
  obtain ⟨index, _, _, scanInstr⟩ :=
    Compaction.compact_preimage _ _ _ compactAt
  obtain ⟨oldBlock, oldInstr, oldAt, oldInstrAt, wasRewritten⟩ :=
    scannedSound.lookup scanAt scanInstr
  obtain ⟨old, _, oldLowering⟩ := code.instruction_at oldAt oldInstrAt
  have moved : ReferenceRelocation run.pcLayout run.original run.updated run.referenceBase run.referenceBase
      (CoreToFullSsa.programLink (funIndex := none) input) (CoreToFullSsa.programLink (funIndex := none) optimized) :=
    (ProductionFunctionLayout.selected (run := run)).reference_relocation
  rw [moved.instruction, ← originalLink,
    lower_instruction_substitution edit (fun change => (resolvedSound.rewrite_operand change).1)]
  rcases wasRewritten with same | ⟨earlier, valid, changedByScan⟩
  · rw [same, oldLowering]
    exact ⟨_, rfl⟩
  · rw [lower_instruction_substitution changedByScan (fun change => (valid.rewrite_operand change).1),
      oldLowering]
    exact ⟨_, rfl⟩

theorem GvnExecution.selected_function_lowering {input optimized : ssa.SsaProgram}
    {fi : Usize} {removed : U32} (run : GvnExecution input optimized fi removed)
    {source : Program} (code : ReferenceFunctionCode source run.original run.referenceBase)
    {runtime : Runtime World}
    (originalResolve : code.resolve = fun _ => none)
    (originalLink : code.link = CoreToFullSsa.programLink (funIndex := none) input)
    (scannedSound : ScannedOperands code runtime run.scanned)
    (resolvedSound : ScopedAliases code runtime run.resolved) :
    ∃ body, CoreToFullSsa.function run.updated run.referenceBase (fun _ => none)
      (CoreToFullSsa.programLink (funIndex := none) optimized) = some body := by
  have first := code.entryRead
  rw [List.head?_eq_getElem?] at first
  have inside : 0 < run.updated.blocks.val.length :=
    run.block_count.symm ▸ (List.getElem?_eq_some_iff.mp first).1
  have newEntry := List.getElem?_eq_getElem inside
  have params := run.final_block_params 0
  rw [first, newEntry, Option.map_some, Option.map_some] at params
  have sameParams := Option.some.inj params
  have newFirst : run.updated.blocks.val.head? = some run.updated.blocks.val[0] := by
    rw [List.head?_eq_getElem?]
    exact newEntry
  apply reference_function_success newFirst
  · intro row rowMember instruction present
    obtain ⟨rowIndex, rowAt⟩ := List.getElem?_of_mem rowMember
    obtain ⟨column, instrAt⟩ := List.getElem?_of_mem present
    rw [sameParams]
    exact run.selected_instruction_lowering code originalLink scannedSound resolvedSound rowAt instrAt
  · intro row rowMember
    obtain ⟨index, rowAt⟩ := List.getElem?_of_mem rowMember
    have oldInside : index < run.original.blocks.val.length :=
      run.block_count ▸ (List.getElem?_eq_some_iff.mp rowAt).1
    have oldAt := List.getElem?_eq_getElem oldInside
    obtain ⟨mid, final, midAt, finalAt, rewrite, domChgAll⟩ := run.final_terminator_dom oldAt
    cases Option.some.inj (finalAt.symm.trans rowAt)
    let bUsize : Usize := UScalar.ofNatCore index
      (Nat.lt_of_lt_of_le oldInside (by
        have hprop := run.original.blocks.property
        have hmax : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
          rcases System.Platform.numBits_eq with h | h <;>
            simp [Usize.max, Usize.numBits, UScalar.max, UScalarTy.Usize_numBits_eq, h]
        exact Nat.le_of_lt (Nat.lt_of_le_of_lt hprop hmax)))
    have hbUsize : bUsize.val = index := UScalar.ofNatCore_val_eq ..
    have domChg := domChgAll bUsize hbUsize
    obtain ⟨original, _, originally⟩ := code.terminator_at oldAt
    rw [originalResolve, originalLink] at originally
    have moved : ReferenceRelocation run.pcLayout run.original run.updated run.referenceBase run.referenceBase
        (CoreToFullSsa.programLink (funIndex := none) input) (CoreToFullSsa.programLink (funIndex := none) optimized) :=
      (ProductionFunctionLayout.selected (run := run)).reference_relocation
    have changed := lower_terminator_substitution (f := run.original) (base := run.referenceBase)
      (entry := code.entry.params.val) (localEntry := fun _ => none)
      (link := CoreToFullSsa.programLink (funIndex := none) input) rewrite
    rw [originally, Option.map_some] at changed
    rw [sameParams]
    have lowered := moved.terminator code.entry.params.val row.term
    generalize hrt : row.term = rt at domChg lowered ⊢
    cases domChg with
    | unchanged =>
      rw [changed] at lowered
      generalize h : CoreToFullSsa.term run.updated run.referenceBase code.entry.params.val (fun _ => none)
          mid.term (CoreToFullSsa.programLink (funIndex := none) optimized) = result at lowered ⊢
      cases result with
      | none => simp at lowered
      | some term => exact ⟨term, rfl⟩
    | @folded g preds cond thenBb elseBb thenArgs elseArgs kp karm truth _ _ _ _ _ oldTermEq =>
      rw [oldTermEq] at changed
      have origBranch : ∃ yesEdge noEdge,
          CoreToFullSsa.edge run.original run.referenceBase code.entry.params.val thenBb thenArgs.val = some yesEdge ∧
          CoreToFullSsa.edge run.original run.referenceBase code.entry.params.val elseBb elseArgs.val = some noEdge := by
        simp only [CoreToFullSsa.term] at changed
        cases hy : CoreToFullSsa.edge run.original run.referenceBase code.entry.params.val thenBb thenArgs.val with
        | none => simp [hy] at changed
        | some yesEdge =>
          cases hn : CoreToFullSsa.edge run.original run.referenceBase code.entry.params.val elseBb elseArgs.val with
          | none => simp [hy, hn] at changed
          | some noEdge => exact ⟨yesEdge, noEdge, rfl, rfl⟩
      obtain ⟨yesEdge, noEdge, hy, hn⟩ := origBranch
      have origJump : ∃ jTerm, CoreToFullSsa.term run.original run.referenceBase code.entry.params.val (fun _ => none)
          (if truth then .Jump thenBb thenArgs else .Jump elseBb elseArgs)
          (CoreToFullSsa.programLink (funIndex := none) input) = some jTerm := by
        cases truth
        · exact ⟨.condBr (.constant (.bool true)) noEdge noEdge, by simp [CoreToFullSsa.term, hn]⟩
        · exact ⟨.condBr (.constant (.bool true)) yesEdge yesEdge, by simp [CoreToFullSsa.term, hy]⟩
      obtain ⟨jTerm, hjTerm⟩ := origJump
      rw [hjTerm] at lowered
      generalize h : CoreToFullSsa.term run.updated run.referenceBase code.entry.params.val (fun _ => none)
          (if truth then .Jump thenBb thenArgs else .Jump elseBb elseArgs)
          (CoreToFullSsa.programLink (funIndex := none) optimized) = result at lowered ⊢
      cases result with
      | none => simp at lowered
      | some term => exact ⟨term, rfl⟩

private theorem relocated_function_lowering {source : Program} {f : ssa.SsaFunction}
    {base relocated : Nat} {link newLink : CoreToFullSsa.Link} {layout : PcLayout}
    (code : ReferenceFunctionCode source f base)
    (resolved : code.resolve = fun _ => none) (linked : code.link = link)
    (moved : ReferenceRelocation layout f f base relocated link newLink) :
    ∃ result, CoreToFullSsa.function f relocated (fun _ => none) newLink = some result := by
  apply reference_function_success code.entryRead
  · intro row rowMember instruction inside
    obtain ⟨_, rowAt⟩ := List.getElem?_of_mem rowMember
    obtain ⟨_, instructionAt⟩ := List.getElem?_of_mem inside
    obtain ⟨lowered, _, original⟩ := code.instruction_at rowAt instructionAt
    rw [linked] at original
    rw [moved.instruction, original]
    exact ⟨_, rfl⟩
  · intro row rowMember
    obtain ⟨_, rowAt⟩ := List.getElem?_of_mem rowMember
    obtain ⟨terminator, _, original⟩ := code.terminator_at rowAt
    rw [resolved, linked] at original
    have relation := moved.terminator code.entry.params.val row.term
    rw [original] at relation
    cases result : CoreToFullSsa.term f relocated code.entry.params.val (fun _ => none) row.term newLink with
    | none => rw [result] at relation; cases relation
    | some translated => exact ⟨translated, rfl⟩

local elab "loweringHelper%" helper:ident : term => do
  let moduleName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))

private abbrev layoutImpl := loweringHelper% moduleLayout
private abbrev placeImpl := loweringHelper% placeFunctions
private abbrev moduleImpl := loweringHelper% moduleCode
private abbrev findEntryImpl := loweringHelper% findEntry

private theorem placed_function_in_module {core : ssa.SsaProgram} {moduleId : Nat}
    {point : ssa.SsaFunction × Nat} (located : point ∈ layoutImpl core moduleId) :
    point.1 ∈ core.functions.val ∧ point.1.mod_atom.val = moduleId := by
  let functions := core.functions.val.filter fun f => f.mod_atom.val == moduleId
  have fromList {fs : List ssa.SsaFunction} {pc : Nat} (present : point ∈ placeImpl fs pc) :
      point.1 ∈ fs := by
    induction fs generalizing pc with
    | nil => cases present
    | cons f rest ih =>
      change point ∈ (f, pc) :: placeImpl rest _ at present
      rcases List.mem_cons.mp present with same | later
      · rw [same]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih later)
  obtain ⟨member, named⟩ := List.mem_filter.mp (fromList (fs := functions) located)
  exact ⟨member, beq_iff_eq.mp named⟩

private theorem exists_source_of_target {α β : Type} {relation : α → β → Prop}
    {sources : List α} {targets : List β} (paired : List.Forall₂ relation sources targets)
    {target : β} (present : target ∈ targets) :
    ∃ source ∈ sources, relation source target := by
  induction paired with
  | nil => cases present
  | @cons a b rest after related paired ih =>
    rcases List.mem_cons.mp present with same | later
    · exact ⟨a, List.mem_cons_self, same ▸ related⟩
    · obtain ⟨source, member, rel⟩ := ih later
      exact ⟨source, List.mem_cons_of_mem _ member, rel⟩

private theorem paired_function_lowering {input optimized : ssa.SsaProgram}
    {fi : Usize} (edit : FunctionReplacement input optimized fi) {layout : PcLayout}
    (entries : edit.RelocatesEntries layout)
    (locations : ∀ {f : ssa.SsaFunction} {base relocated}, FunctionPlacement edit (f, base) (f, relocated) →
      ∀ row, row < f.blocks.val.length →
        blockPc f relocated row = layout f.mod_atom.val (blockPc f base row))
    {source : Program} {selection : ssa.SsaFunction × Nat} {moduleId : Nat}
    {external : Exports} (before : CoreToFullSsa.program (funIndex := none) input external = some source)
    (found : selection ∈ layoutImpl optimized moduleId)
    (signatures : funSignatures (CoreToFullSsa.programLink (funIndex := none) optimized).funs =
      funSignatures (CoreToFullSsa.programLink (funIndex := none) input).funs)
    (selected : ∃ body, CoreToFullSsa.function edit.updated edit.referenceBase (fun _ => none)
      (CoreToFullSsa.programLink (funIndex := none) optimized) = some body) :
    ∃ body, CoreToFullSsa.function selection.1 selection.2 (fun _ => none)
      (CoreToFullSsa.programLink (funIndex := none) optimized) = some body := by
  obtain ⟨original, originalAt, paired⟩ := exists_source_of_target (edit.located_functions moduleId) found
  obtain ⟨member, same⟩ := placed_function_in_module originalAt
  have located : original ∈ layoutImpl input original.1.mod_atom.val := by rwa [same]
  obtain ⟨code, resolver, link⟩ := linked_reference_function_at before member located
  have lower {f : ssa.SsaFunction} {base relocated : Nat}
      (same : FunctionPlacement edit (f, base) (f, relocated))
      (code : ReferenceFunctionCode source f base)
      (resolver : code.resolve = fun _ => none)
      (link : code.link = CoreToFullSsa.programLink (funIndex := none) input) :
      ∃ result, CoreToFullSsa.function f relocated (fun _ => none)
        (CoreToFullSsa.programLink (funIndex := none) optimized) = some result :=
    relocated_function_lowering code resolver link
      ⟨rfl, rfl, fun _ => rfl, locations same, edit.linked_callee entries,
        edit.linked_export_ids, signatures, edit.linked_literals, rfl⟩
  cases paired with
  | otherModule other => exact lower (.otherModule other) code resolver link
  | before prior => exact lower (.before prior) code resolver link
  | after inModule later => exact lower (.after inModule later) code resolver link
  | selected => exact selected

/-- Assemble the entire reference program after one selected function has been
lowered. The unchanged functions are relinked with the same layout proof. -/
theorem reference_program_after_replacement {input optimized : ssa.SsaProgram} {fi : Usize}
    (edit : FunctionReplacement input optimized fi) {layout : PcLayout}
    (entries : edit.RelocatesEntries layout)
    (locations : ∀ {f : ssa.SsaFunction} {base relocated}, FunctionPlacement edit (f, base) (f, relocated) →
      ∀ row, row < f.blocks.val.length →
        blockPc f relocated row = layout f.mod_atom.val (blockPc f base row)) {source : Program} {external : Exports}
    (before : CoreToFullSsa.program (funIndex := none) input external = some source)
    (closures : (CoreToFullSsa.programLink (funIndex := none) optimized).funs =
      layout.closures (CoreToFullSsa.programLink (funIndex := none) input).funs)
    (selected : ∃ body, CoreToFullSsa.function edit.updated edit.referenceBase (fun _ => none)
      (CoreToFullSsa.programLink (funIndex := none) optimized) = some body) :
    ∃ target, CoreToFullSsa.program (funIndex := none) optimized (layout.exports external) = some target := by
  have signatures : funSignatures (CoreToFullSsa.programLink (funIndex := none) optimized).funs =
      funSignatures (CoreToFullSsa.programLink (funIndex := none) input).funs := by
    rw [closures]
    exact layout.closure_signatures _
  let modules := (optimized.functions.val.map (·.mod_atom.val)).eraseDups
  let optimizedLink := CoreToFullSsa.programLink (funIndex := none) optimized
  obtain ⟨rows, compiled⟩ := mapM_success_of_members
    (items := modules) (translate := moduleImpl optimized optimizedLink) (by
    intro moduleId _
    let translate := fun (point : ssa.SsaFunction × Nat) =>
      CoreToFullSsa.function point.1 point.2 (fun _ => none) optimizedLink
    obtain ⟨functions, lowered⟩ :=
      mapM_success_of_members (items := layoutImpl optimized moduleId)
        (translate := translate) (fun _ found => paired_function_lowering edit entries locations before found signatures selected)
    refine ⟨(moduleId, functions.foldl (· ++ ·) #[]), ?_⟩
    change (do let code ← (layoutImpl optimized moduleId).mapM translate
               some (moduleId, code.foldl (· ++ ·) #[])) = _
    rw [lowered]
    rfl)
  change ∃ target : Program, (do
    let code ← modules.mapM (moduleImpl optimized optimizedLink)
    some {
      blocks := fun modAtom => (code.lookup modAtom).getD #[]
      atomTable := optimized.atom_table.val
      funs := optimizedLink.funs
      exports := fun modAtom fnAtom arity =>
        match optimizedLink.exportId modAtom fnAtom arity with
        | some id => ((findEntryImpl (layoutImpl optimized modAtom) id).map Export.function).getD .undefined
        | none => layout.exports external modAtom fnAtom arity
    }) = some target
  rw [compiled]
  exact ⟨_, rfl⟩

theorem reference_program_after_edit {input optimized : ssa.SsaProgram} {fi : Usize}
    (edit : FunctionEdit input optimized fi) {source : Program} {external : Exports}
    (before : CoreToFullSsa.program (funIndex := none) input external = some source)
    (closures : (CoreToFullSsa.programLink (funIndex := none) optimized).funs =
      edit.pcLayout.closures (CoreToFullSsa.programLink (funIndex := none) input).funs)
    (selected : ∃ body, CoreToFullSsa.function edit.updated edit.referenceBase (fun _ => none)
      (CoreToFullSsa.programLink (funIndex := none) optimized) = some body) :
    ∃ target, CoreToFullSsa.program (funIndex := none) optimized (edit.pcLayout.exports external) = some target :=
  reference_program_after_replacement edit.replacement
    (fun _ _ paired => FunctionPlacement.entry (run := edit) paired)
    (fun paired => FunctionPlacement.block_location (run := edit) paired) before closures selected

/-- Successful lowering of the actual source implies successful lowering of
the entire production GVN result on the certified representation domain. -/
theorem GvnExecution.reference_lowering {input optimized : ssa.SsaProgram}
    {fi : Usize} {removed : U32} (run : GvnExecution input optimized fi removed)
    {source : Program} {external : Exports} {runtime : Runtime World}
    (before : CoreToFullSsa.program (funIndex := none) input external = some source)
    (checked : BeamcProofs.Opt.Preserve.VerifiedFacts run.original)
    (fits : instructionCount run.original.blocks.val < 2 ^ 32)
    (gvnEdgesFit : SegmentEdgesFit run.original run.segments)
    (verifierEdgesFit : ∀ graph, ssa.verify.build_segments run.original = ok graph →
      graph.slist.val.length < 2 ^ 32) :
    ∃ target, CoreToFullSsa.program (funIndex := none) optimized (run.pcLayout.exports external) = some target := by
  obtain ⟨original, resolve, link⟩ := linked_reference_function_at before
    (List.mem_of_getElem? run.sourceAt) run.selected_locations.1
  obtain ⟨resolved, _, scanned⟩ := run.scan_certified (runtime := runtime) original
    checked fits gvnEdgesFit verifierEdgesFit
  have selected := run.selected_function_lowering original resolve link scanned resolved
  exact reference_program_after_edit run.functionEdit before run.linked_closures selected

end BeamcProofs.Opt.FullPassSound.Gvn
