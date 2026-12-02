import BeamcProofs.Opt.FullPassSound.Gvn.FunctionLayout
import BeamcProofs.Opt.FullPassSound.Gvn.LoweringSubstitution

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
private abbrev calleeImpl := linkHelper% callee

private def functionsEnd (functions : List ssa.SsaFunction) (start : Nat) : Nat :=
  functions.foldl (fun pc f => blockPc f pc f.blocks.val.length) start

private theorem functionsEnd_ge (functions : List ssa.SsaFunction) (start : Nat) :
    start ≤ functionsEnd functions start := by
  induction functions generalizing start with
  | nil => exact Nat.le_refl _
  | cons f rest ih =>
    change start ≤ functionsEnd rest (blockPc f start f.blocks.val.length)
    rw [reference_blockPc_add_base]
    exact (Nat.le_add_right _ _).trans (ih _)

private theorem placeFunctions_append (first second : List ssa.SsaFunction) (start : Nat) :
    placeFunctions (first ++ second) start =
      placeFunctions first start ++ placeFunctions second (functionsEnd first start) := by
  induction first generalizing start with
  | nil => rfl
  | cons f rest ih =>
    change (f, start) :: placeFunctions (rest ++ second) (blockPc f start f.blocks.val.length) =
      (f, start) :: (placeFunctions rest (blockPc f start f.blocks.val.length) ++
        placeFunctions second (functionsEnd rest (blockPc f start f.blocks.val.length)))
    rw [ih]

private theorem split_replace {α : Type} {items : List α} {index : Nat} {source : α}
    (found : items[index]? = some source) (target : α) :
    items = items.take index ++ source :: items.drop (index + 1) ∧
      items.set index target = items.take index ++ target :: items.drop (index + 1) := by
  induction items generalizing index with
  | nil => simp at found
  | cons head tail ih =>
    cases index with
    | zero =>
      have same : head = source := Option.some.inj found
      subst head
      exact ⟨rfl, rfl⟩
    | succ index =>
      have got : tail[index]? = some source := found
      obtain ⟨before, after⟩ := ih got
      simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      exact ⟨congrArg (head :: ·) before, congrArg (head :: ·) after⟩

/-- The base of the edited function is the length of the same-module
prefix used by the production reference linker. -/
def GvnExecution.referenceBase {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed) : Nat :=
  functionsEnd ((input.functions.val.take fi.val).filter
    fun f => f.mod_atom.val == run.original.mod_atom.val) 0

/-- One unchanged function stays in its own module with the same code and
a constant shift of its PC interval. The selected function uses its actual
compacted function and its original module base. -/
inductive ProductionFunctionLayout {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed) :
    (ssa.SsaFunction × Nat) → (ssa.SsaFunction × Nat) → Prop where
  | otherModule {f : ssa.SsaFunction} {base : Nat}
      (other : f.mod_atom.val ≠ run.original.mod_atom.val) :
      ProductionFunctionLayout run (f, base) (f, base)
  | before {f : ssa.SsaFunction} {base : Nat}
      (prior : blockPc f base f.blocks.val.length ≤ run.referenceBase) :
      ProductionFunctionLayout run (f, base) (f, base)
  | after {f : ssa.SsaFunction} {base : Nat}
      (sameModule : f.mod_atom.val = run.original.mod_atom.val)
      (later : blockPc run.original run.referenceBase run.original.blocks.val.length ≤ base) :
      ProductionFunctionLayout run (f, base)
        (f, blockPc run.updated run.referenceBase run.updated.blocks.val.length +
          (base - blockPc run.original run.referenceBase run.original.blocks.val.length))
  | selected : ProductionFunctionLayout run (run.original, run.referenceBase) (run.updated, run.referenceBase)

private theorem located_before {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed)
    (functions : List ssa.SsaFunction) (start : Nat)
    (bound : functionsEnd functions start ≤ run.referenceBase) :
    List.Forall₂ (ProductionFunctionLayout run) (placeFunctions functions start) (placeFunctions functions start) := by
  induction functions generalizing start with
  | nil => exact .nil
  | cons f tail ih =>
    change functionsEnd tail (blockPc f start f.blocks.val.length) ≤ run.referenceBase at bound
    exact .cons (.before ((functionsEnd_ge tail _).trans bound)) (ih _ bound)

private theorem located_after {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed)
    (functions : List ssa.SsaFunction) (offset : Nat)
    (inModule : ∀ f ∈ functions, f.mod_atom.val = run.original.mod_atom.val) :
    let before := blockPc run.original run.referenceBase run.original.blocks.val.length
    let after := blockPc run.updated run.referenceBase run.updated.blocks.val.length
    List.Forall₂ (ProductionFunctionLayout run) (placeFunctions functions (before + offset))
      (placeFunctions functions (after + offset)) := by
  dsimp only
  induction functions generalizing offset with
  | nil => exact .nil
  | cons f rest ih =>
    let before := blockPc run.original run.referenceBase run.original.blocks.val.length
    let after := blockPc run.updated run.referenceBase run.updated.blocks.val.length
    change List.Forall₂ (ProductionFunctionLayout run)
      ((f, before + offset) :: placeFunctions rest (blockPc f (before + offset) f.blocks.val.length))
      ((f, after + offset) :: placeFunctions rest (blockPc f (after + offset) f.blocks.val.length))
    apply List.Forall₂.cons
    · have current := ProductionFunctionLayout.after (run := run) (f := f) (base := before + offset)
          (inModule f List.mem_cons_self) (Nat.le_add_right _ _)
      simpa only [before, after, Nat.add_sub_cancel_left] using current
    · rw [reference_blockPc_add_base f (before + offset), reference_blockPc_add_base f (after + offset),
        Nat.add_assoc, Nat.add_assoc]
      exact ih _ (fun g present => inModule g (List.mem_cons_of_mem _ present))

private theorem located_other {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed) (functions : List ssa.SsaFunction) (start : Nat)
    (other : ∀ f ∈ functions, f.mod_atom.val ≠ run.original.mod_atom.val) :
    List.Forall₂ (ProductionFunctionLayout run) (placeFunctions functions start) (placeFunctions functions start) := by
  induction functions generalizing start with
  | nil => exact .nil
  | cons f rest ih =>
    exact .cons (.otherModule (other f List.mem_cons_self))
      (ih _ (fun g present => other g (List.mem_cons_of_mem _ present)))

private theorem forall₂_append {α β : Type} {rel : α → β → Prop}
    {first rest : List α} {newFirst newRest : List β}
    (paired : List.Forall₂ rel first newFirst) (after : List.Forall₂ rel rest newRest) :
    List.Forall₂ rel (first ++ rest) (newFirst ++ newRest) := by
  induction paired with
  | nil => exact after
  | cons matched _ ih => exact .cons matched ih

private theorem source_target_function_lists {input optimized : ssa.SsaProgram}
    {fi : Usize} {removed : U32} (run : GvnExecution input optimized fi removed) :
    input.functions.val = input.functions.val.take fi.val ++ run.original :: input.functions.val.drop (fi.val + 1) ∧
    optimized.functions.val = input.functions.val.take fi.val ++ run.updated :: input.functions.val.drop (fi.val + 1) := by
  obtain ⟨before, after⟩ := split_replace run.sourceAt run.updated
  refine ⟨before, ?_⟩
  simpa only [run.output, alloc.vec.Vec.set_val_eq] using after

/-- Apply the production linker to the actual updated function arena. Module
order is preserved and each code interval is paired with its original. -/
theorem GvnExecution.located_functions {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed) (modAtom : Nat) :
    List.Forall₂ (ProductionFunctionLayout run) (moduleLayout input modAtom) (moduleLayout optimized modAtom) := by
  let pred := fun (f : ssa.SsaFunction) => f.mod_atom.val == modAtom
  obtain ⟨source, target⟩ := source_target_function_lists run
  let first := (input.functions.val.take fi.val).filter pred
  let last := (input.functions.val.drop (fi.val + 1)).filter pred
  have moduleEq : run.updated.mod_atom = run.original.mod_atom := by rw [run.updated_fields]
  change List.Forall₂ (ProductionFunctionLayout run) (placeFunctions (input.functions.val.filter pred) 0)
    (placeFunctions (optimized.functions.val.filter pred) 0)
  conv_lhs => rw [source, List.filter_append]
  conv_rhs => rw [target, List.filter_append]
  by_cases equal : modAtom = run.original.mod_atom.val
  · subst modAtom
    have sourceRow : (run.original :: input.functions.val.drop (fi.val + 1)).filter pred = run.original :: last := by
      simp [pred, last]
    have targetRow : (run.updated :: input.functions.val.drop (fi.val + 1)).filter pred = run.updated :: last := by
      simp [pred, last, moduleEq]
    rw [sourceRow, targetRow, placeFunctions_append, placeFunctions_append]
    change List.Forall₂ (ProductionFunctionLayout run)
      (placeFunctions first 0 ++ (run.original, run.referenceBase) ::
        placeFunctions last (blockPc run.original run.referenceBase run.original.blocks.val.length))
      (placeFunctions first 0 ++ (run.updated, run.referenceBase) ::
        placeFunctions last (blockPc run.updated run.referenceBase run.updated.blocks.val.length))
    apply forall₂_append (located_before run first 0 le_rfl)
    apply List.Forall₂.cons .selected
    simpa only [Nat.add_zero] using located_after run last 0
      (fun _ present => beq_iff_eq.mp (List.mem_filter.mp present).2)
  · have sourceRow : (run.original :: input.functions.val.drop (fi.val + 1)).filter pred = last := by
      simp [pred, last, Ne.symm equal]
    have targetRow : (run.updated :: input.functions.val.drop (fi.val + 1)).filter pred = last := by
      simp [pred, last, moduleEq, Ne.symm equal]
    rw [sourceRow, targetRow]
    apply located_other
    intro f member
    have present : f ∈ first ∨ f ∈ last := List.mem_append.mp member
    have yes : pred f = true := present.elim (fun h => (List.mem_filter.mp h).2)
      (fun h => (List.mem_filter.mp h).2)
    exact fun eq => equal ((beq_iff_eq.mp yes).symm.trans eq)


/-- The fields read by the direct-call resolver agree at corresponding
function slots. -/
structure SameFunctionHeader (source target : ssa.SsaFunction) : Prop where
  id : target.id = source.id
  modAtom : target.mod_atom = source.mod_atom
  funAtom : target.fun_atom = source.fun_atom
  conv : target.conv = source.conv
  params : target.param_types = source.param_types
  results : target.ret_types = source.ret_types

private theorem SameFunctionHeader.refl (f : ssa.SsaFunction) : SameFunctionHeader f f :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem GvnExecution.same_updated_header {input optimized : ssa.SsaProgram}
    {fi : Usize} {removed : U32} (run : GvnExecution input optimized fi removed) :
    SameFunctionHeader run.original run.updated := by
  rw [run.updated_fields]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ProductionFunctionLayout.header {input optimized : ssa.SsaProgram}
    {fi : Usize} {removed : U32} {run : GvnExecution input optimized fi removed}
    {source target : ssa.SsaFunction × Nat} (paired : ProductionFunctionLayout run source target) :
    SameFunctionHeader source.1 target.1 := by
  cases paired with
  | selected => exact run.same_updated_header
  | otherModule => exact .refl _
  | before => exact .refl _
  | after => exact .refl _

theorem ProductionFunctionLayout.entry {input optimized : ssa.SsaProgram}
    {fi : Usize} {removed : U32} {run : GvnExecution input optimized fi removed}
    {source target : ssa.SsaFunction × Nat} (paired : ProductionFunctionLayout run source target) :
    target.2 = Compaction.position (run.keepPc run.referenceBase source.1.mod_atom.val) source.2 := by
  cases paired with
  | selected => exact (run.position_before _ _ _ le_rfl).symm
  | otherModule other => exact (run.position_other_module _ _ _ other).symm
  | @before f base prior =>
    have lower : base ≤ blockPc f base f.blocks.val.length := by
      rw [reference_blockPc_add_base]
      exact Nat.le_add_right _ _
    exact (run.position_before _ _ _ (lower.trans prior)).symm
  | @after f base sameModule later =>
    simpa only [sameModule] using (run.position_after _ _ later).symm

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

private theorem entry_search {input optimized : ssa.SsaProgram}
    {fi : Usize} {removed : U32} {run : GvnExecution input optimized fi removed}
    {before after : List (ssa.SsaFunction × Nat)}
    (paired : List.Forall₂ (ProductionFunctionLayout run) before after)
    (modAtom : Nat) (inModule : ∀ location ∈ before, location.1.mod_atom.val = modAtom) (id : ssa.FuncId) :
    findEntry after id = (findEntry before id).map (Compaction.position (run.keepPc run.referenceBase modAtom)) := by
  induction paired with
  | nil => rfl
  | @cons first second rest revised related tail ih =>
    obtain ⟨source, beforePc⟩ := first
    obtain ⟨target, afterPc⟩ := second
    let lookup : ssa.SsaFunction × Nat → Option Nat := fun (f, pc) =>
      if f.id.val = id.val then some pc else none
    change List.findSome? lookup ((target, afterPc) :: revised) =
      (List.findSome? lookup ((source, beforePc) :: rest)).map _
    have same : target.id = source.id := related.header.id
    have tailMatch := ih (fun place member => inModule place (List.mem_cons_of_mem _ member))
    by_cases named : source.id.val = id.val
    · have targetName : target.id.val = id.val := by rw [same, named]
      simp only [List.findSome?_cons, lookup, named, targetName, ite_true, Option.map_some]
      have point := related.entry
      rw [show source.mod_atom.val = modAtom from inModule _ List.mem_cons_self] at point
      exact congrArg some point
    · have targetName : ¬target.id.val = id.val := by rw [same]; exact named
      simp only [List.findSome?_cons, lookup, named, targetName, ite_false]
      exact tailMatch

/-- The real linker looks up the same function IDs after compaction and
relocates the address of each successful lookup. -/
theorem GvnExecution.linked_entry {input optimized : ssa.SsaProgram}
    {fi : Usize} {removed : U32} (run : GvnExecution input optimized fi removed)
    (modAtom : Nat) (id : ssa.FuncId) :
    findEntry (moduleLayout optimized modAtom) id =
      (findEntry (moduleLayout input modAtom) id).map
        (Compaction.position (run.keepPc run.referenceBase modAtom)) := by
  apply entry_search (run.located_functions modAtom) modAtom ?_ id
  intro place member
  change place ∈ placeFunctions (input.functions.val.filter (fun f => f.mod_atom.val == modAtom)) 0 at member
  exact beq_iff_eq.mp (List.mem_filter.mp (placeFunctions_origin member)).2


/-- The module-local relocation computed from the actual bitmap and linker
prefix of the optimized function. -/
def GvnExecution.pcLayout {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed) : PcLayout :=
  fun modAtom => Compaction.position (run.keepPc run.referenceBase modAtom)

private theorem paired_functions {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed) {index : Nat} {source : ssa.SsaFunction}
    (found : input.functions.val[index]? = some source) :
    ∃ target, optimized.functions.val[index]? = some target ∧ SameFunctionHeader source target := by
  by_cases selected : index = fi.val
  · subst index
    have same := Option.some.inj (found.symm.trans run.sourceAt)
    subst source
    refine ⟨run.updated, ?_, run.same_updated_header⟩
    simp only [run.output, alloc.vec.Vec.set_val_eq,
      List.getElem?_set_self (List.getElem?_eq_some_iff.mp run.sourceAt).1]
  · refine ⟨source, ?_, .refl _⟩
    simpa only [run.output, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm selected)] using found

private theorem no_function_lookup {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed) {index : Nat}
    (absent : input.functions.val[index]? = none) :
    optimized.functions.val[index]? = none := by
  have beyond := List.getElem?_eq_none_iff.mp absent
  apply List.getElem?_eq_none_iff.mpr
  simpa only [run.output, alloc.vec.Vec.set_val_eq, List.length_set] using beyond

/-- Relink a CoreSSA function ID to the same ABI and its actual relocated
entry address. Missing and invalid identities still fail to resolve. -/
theorem GvnExecution.linked_callee {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed) (idFn : ssa.FuncId) :
    LinkedCallee run.pcLayout ((Extracted.CoreToFullSsa.programLink input).callee idFn)
      ((Extracted.CoreToFullSsa.programLink optimized).callee idFn) := by
  change LinkedCallee run.pcLayout (calleeImpl input idFn) (calleeImpl optimized idFn)
  let resolve (p : ssa.SsaProgram) (f : ssa.SsaFunction) : Option (ssa.SsaFunction × Nat) := do
    if f.id.val ≠ idFn.val then none else
    let pc ← findEntry (moduleLayout p f.mod_atom.val) idFn
    return (f, pc)
  change LinkedCallee run.pcLayout
    (do let f ← input.functions.val[idFn.val]?; resolve input f)
    (do let f ← optimized.functions.val[idFn.val]?; resolve optimized f)
  cases before : input.functions.val[idFn.val]? with
  | none =>
    rw [no_function_lookup run before]
    exact .absent
  | some source =>
    obtain ⟨target, after, header⟩ := paired_functions run before
    rw [after]
    change LinkedCallee run.pcLayout (resolve input source) (resolve optimized target)
    unfold resolve
    rw [header.id, header.modAtom]
    split
    · exact .absent
    · rw [run.linked_entry source.mod_atom.val idFn]
      cases findEntry (moduleLayout input source.mod_atom.val) idFn with
      | none => exact .absent
      | some pc => exact .present header.modAtom header.funAtom header.conv header.params header.results rfl


private abbrev captureCounts := linkHelper% captureCounts

private theorem compact_filterMap {α β : Type} (f : α → Option β) (code : List α)
    (keep : Nat → Bool)
    (ignored : ∀ index item, code[index]? = some item → keep index = false → f item = none) :
    (Compaction.compact keep code).filterMap f = code.filterMap f := by
  induction code generalizing keep with
  | nil => rfl
  | cons head rest ih =>
    have tail := ih (fun index => keep (index + 1))
      (fun index item found omitted => ignored (index + 1) item found omitted)
    cases here : keep 0 with
    | false =>
      have gone := ignored 0 head rfl here
      simp only [Compaction.compact, here, Bool.false_eq_true, ite_false, tail,
        List.filterMap_cons, gone]
    | true =>
      simp only [Compaction.compact, here, ite_true, List.filterMap_cons, tail]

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
  obtain ⟨scanned, compacted, final, scannedAt, shape, _, compact, finalAt, rewrite, _, _⟩ :=
    run.final_block source
  have finalCaptures := congrArg (List.filterMap id) (rewritten_capture_map rewrite.code)
  have originalCaptures := congrArg (List.filterMap id) (scanShape_closure_captures shape scannedAt source)
  simp only [List.filterMap_map, Function.comp_def, id_eq] at finalCaptures originalCaptures
  refine ⟨final, finalAt, finalCaptures.trans ?_⟩
  rw [compact.instructions, compact_filterMap _ _ _ (fun col op read omitted =>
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
  obtain ⟨sourceList, targetList⟩ := source_target_function_lists run
  change optimized.functions.val.flatMap functionCaptures = input.functions.val.flatMap functionCaptures
  conv_lhs => rw [targetList]
  conv_rhs => rw [sourceList]
  simp only [List.flatMap_append, List.flatMap_cons, run.function_captures]


private theorem bind_some_option (x : α) (next : α → Option β) :
    (do let y ← some x; next y : Option β) = next x := rfl


/-- The actual closure table recovers the same local closure identities and
ABI signatures, with every address mapped by the module-local compaction. -/
theorem GvnExecution.linked_closures {input optimized : ssa.SsaProgram}
    {fi : Usize} {removed : U32} (run : GvnExecution input optimized fi removed) :
    (Extracted.CoreToFullSsa.programLink optimized).funs =
      run.pcLayout.closures (Extracted.CoreToFullSsa.programLink input).funs := by
  funext modAtom index
  let resolve (p : ssa.SsaProgram) (captures : List (Nat × Nat)) (f : ssa.SsaFunction) :
      Option LocalFunEntry := do
    if f.id.val ≠ index ∨ f.mod_atom.val ≠ modAtom then none else
    let n ← captures.lookup index
    if n > f.param_types.val.length then none else
    match f.conv with
    | .UnboxedWorker => none
    | .Boxed => do
      let pc ← findEntry (moduleLayout p modAtom) f.id
      return ⟨pc, ⟨f.param_types.val.length - n, n⟩⟩
  change (do let f ← optimized.functions.val[index]?; resolve optimized (captureCounts optimized) f) =
    (do let f ← input.functions.val[index]?; resolve input (captureCounts input) f : Option LocalFunEntry).map _
  rw [run.linked_capture_counts]
  cases read : input.functions.val[index]? with
  | none => rw [no_function_lookup run read]; rfl
  | some source =>
    obtain ⟨target, edited, header⟩ := paired_functions run read
    rw [edited]
    change resolve optimized (captureCounts input) target =
      (resolve input (captureCounts input) source).map _
    unfold resolve
    rw [header.id, header.modAtom, header.params, header.conv]
    split
    · rfl
    · cases (captureCounts input).lookup index with
      | none => rfl
      | some count =>
        simp only [bind_some_option]
        split
        · rfl
        · cases source.conv
          · rw [run.linked_entry modAtom source.id]
            cases findEntry (moduleLayout input modAtom) source.id <;> rfl
          · rfl

theorem GvnExecution.linked_export_ids {input optimized : ssa.SsaProgram}
    {fi : Usize} {removed : U32} (run : GvnExecution input optimized fi removed) :
    (Extracted.CoreToFullSsa.programLink optimized).exportId =
      (Extracted.CoreToFullSsa.programLink input).exportId := by
  rw [run.output]
  rfl

theorem GvnExecution.linked_literals {input optimized : ssa.SsaProgram}
    {fi : Usize} {removed : U32} (run : GvnExecution input optimized fi removed) :
    (Extracted.CoreToFullSsa.programLink optimized).literal =
      (Extracted.CoreToFullSsa.programLink input).literal := by
  rw [run.output]
  rfl


private abbrev moduleCode := linkHelper% moduleCode

private theorem reference_export_table {core : ssa.SsaProgram} {external : Exports} {program : Program}
    (built : Extracted.CoreToFullSsa.program core external = some program) :
    program.exports = fun modAtom funAtom arity =>
      match (Extracted.CoreToFullSsa.programLink core).exportId modAtom funAtom arity with
      | some idFn => ((findEntry (moduleLayout core modAtom) idFn).map Export.function).getD .undefined
      | none => external modAtom funAtom arity := by
  let modules := (core.functions.val.map (·.mod_atom.val)).eraseDups
  let link := Extracted.CoreToFullSsa.programLink core
  change (do
    let rows ← modules.mapM (moduleCode core link)
    some {
      blocks := fun modAtom => (rows.lookup modAtom).getD #[]
      atomTable := core.atom_table.val
      funs := link.funs
      exports := fun modAtom funAtom arity =>
        match link.exportId modAtom funAtom arity with
        | some idFn => ((findEntry (moduleLayout core modAtom) idFn).map Export.function).getD .undefined
        | none => external modAtom funAtom arity }) = some program at built
  cases compiled : modules.mapM (moduleCode core link) with
  | none => rw [compiled] at built; cases built
  | some rows =>
    rw [compiled] at built
    cases Option.some.inj built
    rfl

/-- The exported, local closure and atom tables of the reference programs
preserve their identities and metadata and relocate their code pointers. -/
theorem GvnExecution.reference_tables {input optimized : ssa.SsaProgram}
    {fi : Usize} {removed : U32} (run : GvnExecution input optimized fi removed)
    {external : Exports} {source target : Program}
    (before : Extracted.CoreToFullSsa.program input external = some source)
    (after : Extracted.CoreToFullSsa.program optimized (run.pcLayout.exports external) = some target) :
    target.exports = run.pcLayout.exports source.exports ∧
      target.funs = run.pcLayout.closures source.funs ∧ target.atomTable = source.atomTable := by
  have oldTables := Extracted.CoreToFullSsa.program_tables before
  have newTables := Extracted.CoreToFullSsa.program_tables after
  refine ⟨?_, newTables.2.trans (run.linked_closures.trans (congrArg _ oldTables.2.symm)),
    newTables.1.trans ?_⟩
  · rw [reference_export_table after, reference_export_table before]
    funext modAtom funAtom arity
    rw [run.linked_export_ids]
    unfold PcLayout.exports
    cases found : (Extracted.CoreToFullSsa.programLink input).exportId modAtom funAtom arity with
    | none => simp [found]
    | some idFn =>
      simp only [run.linked_entry, found]
      cases findEntry (moduleLayout input modAtom) idFn <;> rfl
  · rw [oldTables.1, run.output]


private theorem block_pc_ge_base (f : ssa.SsaFunction) (base row : Nat) :
    base ≤ blockPc f base row := by
  rw [reference_blockPc_add_base]
  exact Nat.le_add_right _ _

private theorem block_pc_le_end (f : ssa.SsaFunction) (base row : Nat) :
    blockPc f base row ≤ blockPc f base f.blocks.val.length := by
  unfold blockPc
  rw [List.take_length]
  have lower (blocks : List ssa.SsaBlock) (start : Nat) :
      start ≤ blocks.foldl (fun pc b => pc + b.instrs.val.length + 1) start := by
    induction blocks generalizing start with
    | nil => exact le_rfl
    | cons block rest ih =>
      simp only [List.foldl_cons]
      have next : start ≤ start + block.instrs.val.length + 1 := by omega
      exact next.trans (ih _)
  conv_rhs => rw [← List.take_append_drop row f.blocks.val, List.foldl_append]
  exact lower _ _

/-- Each actual paired function satisfies the address and representation
requirements consumed by reference lowering. -/
theorem ProductionFunctionLayout.reference_relocation {input optimized : ssa.SsaProgram}
    {fi : Usize} {removed : U32} {run : GvnExecution input optimized fi removed}
    {source target : ssa.SsaFunction × Nat} (paired : ProductionFunctionLayout run source target) :
    ReferenceRelocation run.pcLayout source.1 target.1 source.2 target.2
      (Extracted.CoreToFullSsa.programLink input) (Extracted.CoreToFullSsa.programLink optimized) := by
  refine ⟨paired.header.modAtom, ?_, ?_, ?_, run.linked_callee, run.linked_export_ids, ?_, run.linked_literals⟩
  · cases paired
    all_goals try rfl
    rw [run.updated_fields]
  · intro row
    cases paired
    all_goals try rfl
    exact run.final_block_params row
  · intro row within
    cases paired with
    | otherModule other =>
      exact (run.position_other_module _ _ _ other).symm
    | @before f base prior =>
      exact (run.position_before _ _ _ ((block_pc_le_end f base row).trans prior)).symm
    | @after f base sameModule later =>
      change blockPc f (_ + _) row = Compaction.position (run.keepPc run.referenceBase f.mod_atom.val)
        (blockPc f base row)
      rw [sameModule, run.position_after _ _ (later.trans (block_pc_ge_base f base row)),
        reference_blockPc_add_base f (_ + _), reference_blockPc_add_base f base row]
      omega
    | selected => exact (run.position_block_entry _ _ within.le).symm
  · rw [run.linked_closures]
    exact run.pcLayout.closure_signatures _

/-- The exact selected code rows occur at the recorded base in both actual
module layouts. -/
theorem GvnExecution.selected_locations {input optimized : ssa.SsaProgram}
    {fi : Usize} {removed : U32} (run : GvnExecution input optimized fi removed) :
    (run.original, run.referenceBase) ∈ moduleLayout input run.original.mod_atom.val ∧
    (run.updated, run.referenceBase) ∈ moduleLayout optimized run.updated.mod_atom.val := by
  let pred := fun (f : ssa.SsaFunction) => f.mod_atom.val == run.original.mod_atom.val
  obtain ⟨source, target⟩ := source_target_function_lists run
  have moduleEq : run.updated.mod_atom = run.original.mod_atom := by rw [run.updated_fields]
  constructor
  · change (run.original, run.referenceBase) ∈ placeFunctions (input.functions.val.filter pred) 0
    rw [source, List.filter_append, placeFunctions_append]
    apply List.mem_append.mpr
    right
    have kept : pred run.original = true := beq_self_eq_true _
    rw [List.filter_cons, kept, ite_eq_left rfl]
    exact List.mem_cons_self
  · rw [moduleEq]
    change (run.updated, run.referenceBase) ∈ placeFunctions (optimized.functions.val.filter pred) 0
    rw [target, List.filter_append, placeFunctions_append]
    apply List.mem_append.mpr
    right
    have kept : pred run.updated = true := by simp [pred, moduleEq]
    rw [List.filter_cons, kept, ite_eq_left rfl]
    exact List.mem_cons_self

/-- External links may expose builtins and undefined functions. Any supplied
code pointer must be a genuine function entry in the same program. -/
def ReferenceExternalEntries (core : ssa.SsaProgram) (external : Exports) : Prop :=
  ∀ m n arity pc, external m n arity = .function pc → ∃ f, (f, pc) ∈ moduleLayout core m

/-- The actual export table enters a real function, whether the export came
from the CoreSSA table or an admitted external resolver. -/
theorem linked_reference_export_location {core : ssa.SsaProgram} {external : Exports}
    {program : Program} {m n arity pc : Nat}
    (built : Extracted.CoreToFullSsa.program core external = some program)
    (validExternal : ReferenceExternalEntries core external)
    (lookup : program.exports m n arity = .function pc) :
    ∃ f, (f, pc) ∈ moduleLayout core m := by
  rw [reference_export_table built] at lookup
  cases result : (Extracted.CoreToFullSsa.programLink core).exportId m n arity with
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

/-- The two actual reference arrays come with paired code slices for any
legitimate source entry, including when several functions share a module. -/
theorem GvnExecution.reference_entry_pair {input optimized : ssa.SsaProgram} {fi : Usize} {removed : U32}
    (run : GvnExecution input optimized fi removed)
    {external external' : Exports} {source target : Program} {point : Point}
    (before : Extracted.CoreToFullSsa.program input external = some source)
    (after : Extracted.CoreToFullSsa.program optimized external' = some target)
    (entry : ReferenceEntry input point) :
    ∃ (f g : ssa.SsaFunction) (base : Nat) (old : ReferenceFunctionCode source f point.pc) (new : ReferenceFunctionCode target g base),
      f.mod_atom.val = point.modAtom ∧
      ProductionFunctionLayout run (f, point.pc) (g, base) ∧
      old.resolve = (fun _ => none) ∧ old.link = Extracted.CoreToFullSsa.programLink input ∧
      new.resolve = (fun _ => none) ∧ new.link = Extracted.CoreToFullSsa.programLink optimized := by
  obtain ⟨f, located⟩ := entry
  obtain ⟨member, modAtom⟩ := placement_origin located
  obtain ⟨⟨g, base⟩, found, related⟩ :=
    paired_member (run.located_functions point.modAtom) located
  let relocated : Point := ⟨point.modAtom, base⟩
  have targetLocated : (g, relocated.pc) ∈ moduleLayout optimized relocated.modAtom := found
  obtain ⟨member', modAtom'⟩ := placement_origin targetLocated
  obtain ⟨old, oldResolve, oldLink⟩ := linked_reference_function_at before member (modAtom.symm ▸ located)
  obtain ⟨new, newResolve, newLink⟩ := linked_reference_function_at after member' (modAtom'.symm ▸ found)
  exact ⟨f, g, base, old, new, modAtom, related, oldResolve, oldLink, newResolve, newLink⟩

theorem linked_reference_function_entry {core : ssa.SsaProgram} {external : Exports} {program : Program}
    (linked : Extracted.CoreToFullSsa.program core external = some program)
    (externalEntries : ReferenceExternalEntries core external)
    {m n arity pc : Nat} (lookup : program.exports m n arity = .function pc) :
    ReferenceEntry core ⟨m, pc⟩ :=
  linked_reference_export_location linked externalEntries lookup

theorem linked_reference_closure_entry {core : ssa.SsaProgram} {external : Exports} {program : Program}
    (linked : Extracted.CoreToFullSsa.program core external = some program)
    {m id : Nat} {handle : LocalFunEntry} (lookup : program.funs m id = some handle) :
    ReferenceEntry core ⟨m, handle.pc⟩ := by
  rw [(Extracted.CoreToFullSsa.program_tables linked).2] at lookup
  exact linked_reference_closure_location lookup

/-- Outside the edited function, the PC map is a translation on the
entire code interval of each unchanged function. -/
theorem ProductionFunctionLayout.unchanged_position {input optimized : ssa.SsaProgram}
    {fi : Usize} {removed : U32} {run : GvnExecution input optimized fi removed}
    {f g : ssa.SsaFunction} {base relocated pc : Nat}
    (paired : ProductionFunctionLayout run (f, base) (g, relocated))
    (different : f.mod_atom.val ≠ run.original.mod_atom.val ∨ base ≠ run.referenceBase)
    (below : base ≤ pc) (inside : pc < blockPc f base f.blocks.val.length) :
    g = f ∧ run.keepPc run.referenceBase f.mod_atom.val pc = true ∧
      run.pcLayout f.mod_atom.val pc = relocated + (pc - base) := by
  cases paired with
  | selected => exact False.elim (different.elim (fun h => h rfl) (fun h => h rfl))
  | otherModule other =>
    refine ⟨rfl, run.keepPc_other_module _ _ _ other, ?_⟩
    change Compaction.position (run.keepPc run.referenceBase f.mod_atom.val) pc = base + (pc - base)
    rw [run.position_other_module _ _ _ other]
    omega
  | before prior =>
    refine ⟨rfl, run.keepPc_before _ _ _ (inside.trans_le prior), ?_⟩
    change Compaction.position (run.keepPc run.referenceBase f.mod_atom.val) pc = base + (pc - base)
    rw [run.position_before _ _ _ (inside.le.trans prior)]
    omega
  | after inModule later =>
    have atEnd : blockPc run.original run.referenceBase run.original.blocks.val.length ≤ pc :=
      later.trans below
    have keep := run.keepPc_after run.referenceBase run.original.mod_atom.val pc atEnd
    refine ⟨rfl, ?_, ?_⟩
    · rw [inModule]
      exact keep
    · change Compaction.position (run.keepPc run.referenceBase f.mod_atom.val) pc = _
      rw [inModule, run.position_after _ _ atEnd]
      omega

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

theorem ProductionFunctionLayout.selected_of_entry {input optimized : ssa.SsaProgram}
    {fi : Usize} {removed : U32} {run : GvnExecution input optimized fi removed}
    {source : Program} {f g : ssa.SsaFunction} {base relocated : Nat}
    (paired : ProductionFunctionLayout run (f, base) (g, relocated))
    (old : ReferenceFunctionCode source f base)
    (withCode : ReferenceFunctionCode source run.original run.referenceBase)
    (sameMod : f.mod_atom.val = run.original.mod_atom.val) (sameBase : base = run.referenceBase) :
    (f, base) = (run.original, run.referenceBase) ∧ (g, relocated) = (run.updated, run.referenceBase) := by
  have positive {program : Program} {function : ssa.SsaFunction} {start : Nat}
      (code : ReferenceFunctionCode program function start) :
      start < blockPc function start function.blocks.val.length := by
    rw [code.end_pc]
    exact code.closed.1
  cases paired with
  | selected => exact ⟨rfl, rfl⟩
  | otherModule different => exact False.elim (different sameMod)
  | before prior => have := positive old; omega
  | after _ later => have := positive withCode; omega

end BeamcProofs.Opt.FullPassSound.Gvn
