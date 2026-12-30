import BeamcProofs.Opt.FullPassSound.Gvn.FunctionLayout
import BeamcProofs.Opt.FullPassSound.Gvn.LoweringSubstitution
import BeamcProofs.Opt.FullPassSound.Shared.ReferenceTables
import BeamcProofs.Opt.FullPassSound.Shared.RowCompaction

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Extracted.CoreToFullSsa (blockPc)

local elab "linkHelper%" helper:ident : term => do
  let moduleName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))

private abbrev placeFunctions := linkHelper% placeFunctions
private abbrev moduleLayout := linkHelper% moduleLayout
private abbrev findEntry := linkHelper% findEntry

private theorem placeFunctions_origin {functions : List ssa.SsaFunction} {start : Nat}
    {point : ssa.SsaFunction × Nat} (member : point ∈ placeFunctions functions start) :
    point.1 ∈ functions := by
  induction functions generalizing start with
  | nil => simp [show placeFunctions [] start = [] from rfl] at member
  | cons f rest ih =>
    change point ∈ (f, start) :: placeFunctions rest (blockPc f start f.blocks.val.length) at member
    rcases List.mem_cons.mp member with same | later
    · rw [same]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih later)

abbrev GvnExecution.referenceBase {input optimized : ssa.SsaProgram} {fi : Usize}
    {removed : U32} (run : GvnExecution input optimized fi removed) : Nat :=
  run.functionEdit.referenceBase

abbrev ProductionFunctionLayout {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed) :=
  FunctionPlacement run.functionEdit.replacement

theorem ProductionFunctionLayout.selected {input optimized : ssa.SsaProgram} {fi : Usize}
    {removed : U32} {run : GvnExecution input optimized fi removed} :
    ProductionFunctionLayout run (run.original, run.referenceBase) (run.updated, run.referenceBase) :=
  FunctionPlacement.selected

def GvnExecution.pcLayout {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed) : PcLayout :=
  fun modAtom => Compaction.position (run.keepPc run.referenceBase modAtom)

theorem GvnExecution.located_functions {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed) (modAtom : Nat) :
    List.Forall₂ (ProductionFunctionLayout run) (moduleLayout input modAtom) (moduleLayout optimized modAtom) :=
  run.functionEdit.located_functions modAtom

theorem GvnExecution.linked_entry {input optimized : ssa.SsaProgram}
    {fi : Usize} {removed : U32} (run : GvnExecution input optimized fi removed)
    (modAtom : Nat) (id : ssa.FuncId) :
    findEntry (moduleLayout optimized modAtom) id =
      (findEntry (moduleLayout input modAtom) id).map
        (Compaction.position (run.keepPc run.referenceBase modAtom)) :=
  run.functionEdit.linked_entry modAtom id

theorem GvnExecution.linked_callee {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed) (idFn : ssa.FuncId) :
    LinkedCallee run.pcLayout ((Extracted.CoreToFullSsa.programLink (funIndex := none) input).callee idFn)
      ((Extracted.CoreToFullSsa.programLink (funIndex := none) optimized).callee idFn) :=
  run.functionEdit.linked_callee idFn

theorem GvnExecution.linked_export_ids {input optimized : ssa.SsaProgram}
    {fi : Usize} {removed : U32} (run : GvnExecution input optimized fi removed) :
    (Extracted.CoreToFullSsa.programLink (funIndex := none) optimized).exportId =
      (Extracted.CoreToFullSsa.programLink (funIndex := none) input).exportId :=
  run.functionEdit.linked_export_ids

theorem GvnExecution.linked_literals {input optimized : ssa.SsaProgram}
    {fi : Usize} {removed : U32} (run : GvnExecution input optimized fi removed) :
    (Extracted.CoreToFullSsa.programLink (funIndex := none) optimized).literal =
      (Extracted.CoreToFullSsa.programLink (funIndex := none) input).literal :=
  run.functionEdit.linked_literals

theorem GvnExecution.selected_locations {input optimized : ssa.SsaProgram}
    {fi : Usize} {removed : U32} (run : GvnExecution input optimized fi removed) :
    (run.original, run.referenceBase) ∈ moduleLayout input run.original.mod_atom.val ∧
    (run.updated, run.referenceBase) ∈ moduleLayout optimized run.updated.mod_atom.val :=
  run.functionEdit.selected_locations

private abbrev captureCounts := referenceCaptureCounts

private theorem GvnExecution.marked_no_capture {input optimized : ssa.SsaProgram}
    {fi : Usize} {removed : U32} (run : GvnExecution input optimized fi removed)
    {row index : Nat} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    (atBlock : run.scanned.val[row]? = some block) (atInstruction : block.instrs.val[index]? = some instruction)
    (omitted : retainedAt run.marks.val[row]? index = false) : closureCapture instruction = none := by
  have marked : Marked run.marks row index := retainedAt_false_iff.mp omitted
  obtain ⟨snapshot, oldBlock, oldInstr, entry, _, blockIndex, instrIndex, shape, _, _, _,
    oldAt, oldFound, keyed, _⟩ := run.mark_origin marked
  obtain ⟨foundBlock, copied, copiedRow, copiedAt, _, _, sameKey⟩ :=
    scanShape_instruction (shape.trans run.scan_and_compaction.1.symm) oldAt oldFound
  have sameBlock := Option.some.inj (copiedRow.symm.trans atBlock)
  subst foundBlock
  have sameInstr := Option.some.inj (copiedAt.symm.trans atInstruction)
  subst copied
  rw [(production_key_components keyed).1] at sameKey
  cases instruction <;> try rfl
  case MakeFun => simp [keyOperands] at sameKey

private theorem rewritten_capture_map {aliases : Slice ssa.ValId}
    {source target : alloc.vec.Vec ssa.SsaInstr}
    (rewrite : RewrittenInstructions aliases source target) :
    target.val.map closureCapture = source.val.map closureCapture := by
  apply List.ext_getElem?
  intro index
  simp only [List.getElem?_map]
  cases before : source.val[index]? with
  | none =>
    have outside := List.getElem?_eq_none_iff.mp before
    rw [show target.val[index]? = none from List.getElem?_eq_none_iff.mpr (rewrite.1 ▸ outside)]
  | some original =>
    obtain ⟨updated, found, rewritten⟩ := rewrite.2 index original before
    rw [found, Option.map_some, Option.map_some, closureCapture_substitution rewritten]

private theorem GvnExecution.row_captures {input optimized : ssa.SsaProgram}
    {fi : Usize} {removed : U32} (run : GvnExecution input optimized fi removed)
    {row : Nat} {block : ssa.SsaBlock} (source : run.original.blocks.val[row]? = some block) :
    ∃ final, run.updated.blocks.val[row]? = some final ∧
      final.instrs.val.filterMap closureCapture = block.instrs.val.filterMap closureCapture := by
  obtain ⟨scanned, compacted, mid, final, scannedAt, shape, _, compact, _, rewrite, finalAt, _, _, finstrs, _⟩ :=
    run.final_block source
  have finalCaptures := congrArg (List.filterMap id) (rewritten_capture_map rewrite.code)
  have originalCaptures := congrArg (List.filterMap id) (scanShape_closure_captures shape scannedAt source)
  simp only [List.filterMap_map, Function.comp_def, id_eq] at finalCaptures originalCaptures
  refine ⟨final, finalAt, ?_⟩
  rw [finstrs]
  refine finalCaptures.trans ?_
  rw [compact.instructions, RowCompaction.compact_filterMap _ _ _ (fun col op read omitted =>
    run.marked_no_capture scannedAt read omitted)]
  exact originalCaptures

private theorem flatMap_eq_map_flatten {α β : Type} (items : List α) (f : α → List β) :
    items.flatMap f = (items.map f).flatten := by
  induction items with
  | nil => rfl
  | cons first rest ih => simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, ih]

private def functionCaptures (f : ssa.SsaFunction) : List (Nat × Nat) :=
  f.blocks.val.flatMap fun block => block.instrs.val.filterMap closureCapture

private theorem GvnExecution.function_captures {input optimized : ssa.SsaProgram}
    {fi : Usize} {removed : U32} (run : GvnExecution input optimized fi removed) :
    functionCaptures run.updated = functionCaptures run.original := by
  have rows : (run.updated.blocks.val.map fun block => block.instrs.val.filterMap closureCapture) =
      (run.original.blocks.val.map fun block => block.instrs.val.filterMap closureCapture) := by
    apply List.ext_getElem?
    intro index
    simp only [List.getElem?_map]
    cases source : run.original.blocks.val[index]? with
    | none =>
      have outside := List.getElem?_eq_none_iff.mp source
      rw [show run.updated.blocks.val[index]? = none from
        List.getElem?_eq_none_iff.mpr (run.block_count ▸ outside)]
    | some block =>
      obtain ⟨final, found, agrees⟩ := run.row_captures source
      rw [found, Option.map_some, Option.map_some, agrees]
  simpa only [functionCaptures, flatMap_eq_map_flatten] using congrArg List.flatten rows

/-- Deleting keyed computations or retargeting capture operands never changes
the capture arity and identity records used by the actual linker. -/
theorem GvnExecution.linked_capture_counts {input optimized : ssa.SsaProgram}
    {fi : Usize} {removed : U32} (run : GvnExecution input optimized fi removed) :
    captureCounts optimized = captureCounts input := by
  obtain ⟨sourceList, targetList⟩ := run.functionEdit.replacement.source_target_function_lists
  change optimized.functions.val.flatMap functionCaptures = input.functions.val.flatMap functionCaptures
  conv_lhs => rw [targetList]
  conv_rhs => rw [sourceList]
  simp only [List.flatMap_append, List.flatMap_cons]
  change _ ++ (functionCaptures run.updated ++ _) = _ ++ (functionCaptures run.original ++ _)
  rw [run.function_captures]


/-- The actual closure table recovers the same local closure identities and
ABI signatures, with every address mapped by the module-local compaction. -/
theorem GvnExecution.linked_closures {input optimized : ssa.SsaProgram}
    {fi : Usize} {removed : U32} (run : GvnExecution input optimized fi removed) :
    (Extracted.CoreToFullSsa.programLink (funIndex := none) optimized).funs =
      run.pcLayout.closures (Extracted.CoreToFullSsa.programLink (funIndex := none) input).funs := by
  apply reference_closures_of_preserved_counts run.pcLayout
    (fun _ _ found => run.functionEdit.paired_functions found)
    (fun _ absent => run.functionEdit.no_function_lookup absent) (run.linked_entry)
  intro index _ _ _ _
  change List.lookup index (captureCounts optimized) = List.lookup index (captureCounts input)
  rw [run.linked_capture_counts]

theorem GvnExecution.reference_tables {input optimized : ssa.SsaProgram}
    {fi : Usize} {removed : U32} (run : GvnExecution input optimized fi removed)
    {external : Exports} {source target : Program}
    (before : Extracted.CoreToFullSsa.program (funIndex := none) input external = some source)
    (after : Extracted.CoreToFullSsa.program (funIndex := none) optimized (run.pcLayout.exports external) = some target) :
    target.exports = run.pcLayout.exports source.exports ∧
      target.funs = run.pcLayout.closures source.funs ∧ target.atomTable = source.atomTable :=
  run.functionEdit.reference_tables run.linked_closures before after

/-- Each actual paired function satisfies the address and representation
requirements consumed by reference lowering. -/
theorem ProductionFunctionLayout.reference_relocation {input optimized : ssa.SsaProgram}
    {fi : Usize} {removed : U32} {run : GvnExecution input optimized fi removed}
    {source target : ssa.SsaFunction × Nat} (paired : ProductionFunctionLayout run source target) :
    ReferenceRelocation run.pcLayout source.1 target.1 source.2 target.2
      (Extracted.CoreToFullSsa.programLink (funIndex := none) input) (Extracted.CoreToFullSsa.programLink (funIndex := none) optimized) := by
  refine ⟨(FunctionPlacement.header paired).modAtom, ?_, ?_, ?_, run.linked_callee, run.linked_export_ids, ?_, run.linked_literals, by first | rfl | (exact moved.funIndex) | (exact relocation.funIndex)⟩
  · cases paired
    all_goals try rfl
    change run.updated.val_types = run.original.val_types
    rw [run.updated_fields]
  · intro row
    cases paired
    all_goals try rfl
    exact run.final_block_params row
  · exact FunctionPlacement.block_location paired
  · rw [run.linked_closures]
    exact run.pcLayout.closure_signatures _

/-- External links may expose builtins and undefined functions. Any supplied
code pointer must be a genuine function entry in the same program. -/
def ReferenceExternalEntries (core : ssa.SsaProgram) (external : Exports) : Prop :=
  ∀ m n arity pc, external m n arity = .function pc → ∃ f, (f, pc) ∈ moduleLayout core m

/-- The actual export table enters a real function, whether the export came
from the CoreSSA table or an admitted external resolver. -/
theorem linked_reference_export_location {core : ssa.SsaProgram} {external : Exports}
    {program : Program} {m n arity pc : Nat}
    (built : Extracted.CoreToFullSsa.program (funIndex := none) core external = some program)
    (validExternal : ReferenceExternalEntries core external)
    (lookup : program.exports m n arity = .function pc) :
    ∃ f, (f, pc) ∈ moduleLayout core m := by
  rw [reference_export_table built] at lookup
  cases result : (Extracted.CoreToFullSsa.programLink (funIndex := none) core).exportId m n arity with
  | none => exact validExternal _ _ _ _ (by simpa only [result] using lookup)
  | some id =>
    simp only [result] at lookup
    cases address : findEntry (moduleLayout core m) id with
    | none => simp [address] at lookup
    | some found =>
      have same : found = pc := Export.function.inj (by simpa [address] using lookup)
      subst found
      exact find_entry_location address

/-- A legal reference entry is the start of a function in the actual linked module. -/
def ReferenceEntry (core : ssa.SsaProgram) (point : Point) : Prop :=
  ∃ f, (f, point.pc) ∈ moduleLayout core point.modAtom

private theorem placement_origin {core : ssa.SsaProgram} {point : Point} {f : ssa.SsaFunction}
    (located : (f, point.pc) ∈ moduleLayout core point.modAtom) :
    f ∈ core.functions.val ∧ f.mod_atom.val = point.modAtom :=
  let member := placeFunctions_origin located
  let inModule := List.mem_filter.mp member
  ⟨inModule.1, beq_iff_eq.mp inModule.2⟩

private theorem paired_member {α β : Type} {r : α → β → Prop}
    {xs : List α} {ys : List β} {x : α}
    (paired : List.Forall₂ r xs ys) (found : x ∈ xs) :
    ∃ y ∈ ys, r x y := by
  induction paired with
  | nil => cases found
  | cons first rest ih =>
    rcases List.mem_cons.mp found with rfl | later
    · exact ⟨_, List.mem_cons_self, first⟩
    · obtain ⟨y, member, next⟩ := ih later
      exact ⟨y, List.mem_cons_of_mem _ member, next⟩

theorem reference_external_relocation {input optimized : ssa.SsaProgram} {fi : Usize}
    (edit : FunctionReplacement input optimized fi) {layout : PcLayout}
    (relocates : edit.RelocatesEntries layout) {external : Exports}
    (valid : ReferenceExternalEntries input external) :
    ReferenceExternalEntries optimized (layout.exports external) := by
  intro m n arity pc found
  unfold PcLayout.exports at found
  cases lookup : external m n arity with
  | builtin | undefined => rw [lookup] at found; cases found
  | function oldPc =>
    have arrives : layout m oldPc = pc := by
      rw [lookup] at found
      exact Export.function.inj found
    obtain ⟨f, atSource⟩ := valid m n arity oldPc lookup
    obtain ⟨⟨g, base⟩, atTarget, placement⟩ := paired_member (edit.located_functions m) atSource
    have moduleAt := (placement_origin (core := input) (point := ⟨m, oldPc⟩) atSource).2
    have targetPc : base = pc := by
      have moved := relocates _ _ placement
      simpa only [moduleAt, arrives] using moved
    subst base
    exact ⟨g, atTarget⟩

/-- The two actual reference arrays come with paired code slices for any
legitimate source entry, including when several functions share a module. -/
theorem reference_entry_pair_of_replacement {input optimized : ssa.SsaProgram} {fi : Usize}
    (edit : FunctionReplacement input optimized fi)
    {external external' : Exports} {source target : Program} {point : Point}
    (before : Extracted.CoreToFullSsa.program (funIndex := none) input external = some source)
    (after : Extracted.CoreToFullSsa.program (funIndex := none) optimized external' = some target)
    (entry : ReferenceEntry input point) :
    ∃ (f g : ssa.SsaFunction) (base : Nat) (old : ReferenceFunctionCode source f point.pc) (new : ReferenceFunctionCode target g base),
      f.mod_atom.val = point.modAtom ∧
      FunctionPlacement edit (f, point.pc) (g, base) ∧
      old.resolve = (fun _ => none) ∧ old.link = Extracted.CoreToFullSsa.programLink (funIndex := none) input ∧
      new.resolve = (fun _ => none) ∧ new.link = Extracted.CoreToFullSsa.programLink (funIndex := none) optimized := by
  obtain ⟨f, located⟩ := entry
  obtain ⟨member, modAtom⟩ := placement_origin located
  obtain ⟨⟨g, base⟩, found, related⟩ :=
    paired_member (edit.located_functions point.modAtom) located
  let relocated : Point := ⟨point.modAtom, base⟩
  have targetLocated : (g, relocated.pc) ∈ moduleLayout optimized relocated.modAtom := found
  obtain ⟨member', modAtom'⟩ := placement_origin targetLocated
  obtain ⟨old, oldResolve, oldLink⟩ := linked_reference_function_at before member (modAtom.symm ▸ located)
  obtain ⟨new, newResolve, newLink⟩ := linked_reference_function_at after member' (modAtom'.symm ▸ found)
  exact ⟨f, g, base, old, new, modAtom, related, oldResolve, oldLink, newResolve, newLink⟩

theorem reference_entry_pair_of_edit {input optimized : ssa.SsaProgram} {fi : Usize}
    (edit : FunctionEdit input optimized fi)
    {external external' : Exports} {source target : Program} {point : Point}
    (before : Extracted.CoreToFullSsa.program (funIndex := none) input external = some source)
    (after : Extracted.CoreToFullSsa.program (funIndex := none) optimized external' = some target)
    (entry : ReferenceEntry input point) :
    ∃ (f g : ssa.SsaFunction) (base : Nat) (old : ReferenceFunctionCode source f point.pc) (new : ReferenceFunctionCode target g base),
      f.mod_atom.val = point.modAtom ∧
      FunctionPlacement edit.replacement (f, point.pc) (g, base) ∧
      old.resolve = (fun _ => none) ∧ old.link = Extracted.CoreToFullSsa.programLink (funIndex := none) input ∧
      new.resolve = (fun _ => none) ∧ new.link = Extracted.CoreToFullSsa.programLink (funIndex := none) optimized :=
  reference_entry_pair_of_replacement edit.replacement before after entry

/-- The two actual reference arrays come with paired code slices for any
legitimate source entry, including when several functions share a module. -/
theorem GvnExecution.reference_entry_pair {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed)
    {external external' : Exports} {source target : Program} {point : Point}
    (before : Extracted.CoreToFullSsa.program (funIndex := none) input external = some source)
    (after : Extracted.CoreToFullSsa.program (funIndex := none) optimized external' = some target)
    (entry : ReferenceEntry input point) :
    ∃ (f g : ssa.SsaFunction) (base : Nat) (old : ReferenceFunctionCode source f point.pc) (new : ReferenceFunctionCode target g base),
      f.mod_atom.val = point.modAtom ∧
      ProductionFunctionLayout run (f, point.pc) (g, base) ∧
      old.resolve = (fun _ => none) ∧ old.link = Extracted.CoreToFullSsa.programLink (funIndex := none) input ∧
      new.resolve = (fun _ => none) ∧ new.link = Extracted.CoreToFullSsa.programLink (funIndex := none) optimized :=
  reference_entry_pair_of_edit run.functionEdit before after entry

theorem linked_reference_function_entry {core : ssa.SsaProgram} {external : Exports} {program : Program}
    (linked : Extracted.CoreToFullSsa.program (funIndex := none) core external = some program)
    (externalEntries : ReferenceExternalEntries core external)
    {m n arity pc : Nat} (lookup : program.exports m n arity = .function pc) :
    ReferenceEntry core ⟨m, pc⟩ :=
  linked_reference_export_location linked externalEntries lookup

theorem linked_reference_closure_entry {core : ssa.SsaProgram} {external : Exports} {program : Program}
    (linked : Extracted.CoreToFullSsa.program (funIndex := none) core external = some program)
    {m id : Nat} {handle : LocalFunEntry} (lookup : program.funs m id = some handle) :
    ReferenceEntry core ⟨m, handle.pc⟩ := by
  rw [(Extracted.CoreToFullSsa.program_tables linked).2] at lookup
  exact linked_reference_closure_location lookup

theorem ProductionFunctionLayout.unchanged_position {input optimized : ssa.SsaProgram}
    {fi : Usize} {removed : U32} {run : GvnExecution input optimized fi removed}
    {f g : ssa.SsaFunction} {base relocated pc : Nat}
    (paired : ProductionFunctionLayout run (f, base) (g, relocated))
    (different : f.mod_atom.val ≠ run.original.mod_atom.val ∨ base ≠ run.referenceBase)
    (below : base ≤ pc) (inside : pc < blockPc f base f.blocks.val.length) :
    g = f ∧ run.keepPc run.referenceBase f.mod_atom.val pc = true ∧
      run.pcLayout f.mod_atom.val pc = relocated + (pc - base) :=
  FunctionPlacement.unchanged_position paired different below inside

theorem ReferenceFunctionCode.end_pc {program : Program} {f : ssa.SsaFunction}
    {base : Nat} (code : ReferenceFunctionCode program f base) :
    blockPc f base f.blocks.val.length = base + code.compiled.size := by
  have fold (blocks : List ssa.SsaBlock) (base : Nat) :
      blocks.foldl (fun pc b => pc + b.instrs.val.length + 1) base =
        base + (instructionCount blocks + blocks.length) := by
    induction blocks generalizing base with
    | nil => rfl
    | cons block rest ih =>
      simp only [List.foldl_cons, ih, instructionCount, List.map_cons, List.sum_cons, List.length_cons]
      omega
  unfold blockPc
  rw [List.take_length, fold]
  rw [lowered_function_size code.entryRead code.lowered]

theorem function_placement_selected_of_entry {input optimized : ssa.SsaProgram}
    {fi : Usize} {edit : FunctionEdit input optimized fi}
    {source : Program} {f g : ssa.SsaFunction} {base relocated : Nat}
    (paired : FunctionPlacement edit.replacement (f, base) (g, relocated))
    (old : ReferenceFunctionCode source f base)
    (withCode : ReferenceFunctionCode source edit.original edit.referenceBase)
    (sameMod : f.mod_atom.val = edit.original.mod_atom.val) (sameBase : base = edit.referenceBase) :
    (f, base) = (edit.original, edit.referenceBase) ∧ (g, relocated) = (edit.updated, edit.referenceBase) := by
  have positive {program : Program} {function : ssa.SsaFunction} {start : Nat}
      (code : ReferenceFunctionCode program function start) :
      start < blockPc function start function.blocks.val.length := by
    rw [code.end_pc]
    exact code.closed.1
  cases paired with
  | selected => exact ⟨rfl, rfl⟩
  | otherModule different => exact False.elim (different sameMod)
  | before prior =>
    change blockPc f base f.blocks.val.length ≤ edit.referenceBase at prior
    exact False.elim ((Nat.not_lt_of_ge (sameBase ▸ prior)) (positive old))
  | after _ later =>
    change blockPc edit.original edit.referenceBase edit.original.blocks.val.length ≤ base at later
    exact False.elim ((Nat.not_lt_of_ge (sameBase ▸ later)) (positive withCode))

theorem ProductionFunctionLayout.selected_of_entry {input optimized : ssa.SsaProgram}
    {fi : Usize} {removed : U32} {run : GvnExecution input optimized fi removed}
    {source : Program} {f g : ssa.SsaFunction} {base relocated : Nat}
    (paired : ProductionFunctionLayout run (f, base) (g, relocated))
    (old : ReferenceFunctionCode source f base)
    (withCode : ReferenceFunctionCode source run.original run.referenceBase)
    (sameMod : f.mod_atom.val = run.original.mod_atom.val) (sameBase : base = run.referenceBase) :
    (f, base) = (run.original, run.referenceBase) ∧ (g, relocated) = (run.updated, run.referenceBase) :=
  function_placement_selected_of_entry paired old withCode sameMod sameBase

end BeamcProofs.Opt.FullPassSound.Gvn
