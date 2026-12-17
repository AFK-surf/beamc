import BeamcProofs.Opt.Extracted.CoreToFullSsaModuleLayout
import BeamcProofs.Opt.FullPassSound.Shared.ReferenceTables
import BeamcProofs.Opt.FullPassSound.Shared.RowCompaction

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Extracted.CoreToFullSsa (blockPc)
open RowCompaction

/-- A replacement of one function in the production arena. The
reference module linker only requires the header and that replacement. -/
structure FunctionReplacement (input optimized : ssa.SsaProgram) (fi : Usize) where
  original : ssa.SsaFunction
  updated : ssa.SsaFunction
  sourceAt : input.functions.val[fi.val]? = some original
  output : optimized = { input with functions := input.functions.set fi updated }
  header : SameFunctionHeader original updated
/-- One actual function-arena replacement with its row retention policy. -/
structure FunctionEdit (input optimized : ssa.SsaProgram) (fi : Usize) where
  original : ssa.SsaFunction
  updated : ssa.SsaFunction
  sourceAt : input.functions.val[fi.val]? = some original
  output : optimized = { input with functions := input.functions.set fi updated }
  header : SameFunctionHeader original updated
  keep : Nat → Nat → Bool
  block_count : updated.blocks.val.length = original.blocks.val.length
  row_width : ∀ {row} {block : ssa.SsaBlock}, original.blocks.val[row]? = some block →
    ∃ next, updated.blocks.val[row]? = some next ∧
      next.instrs.val.length = Compaction.position (keep row) block.instrs.val.length

abbrev FunctionEdit.replacement {input optimized : ssa.SsaProgram} {fi : Usize}
    (run : FunctionEdit input optimized fi) : FunctionReplacement input optimized fi :=
  ⟨run.original, run.updated, run.sourceAt, run.output, run.header⟩

theorem FunctionEdit.block_pc {input optimized : ssa.SsaProgram} {fi : Usize}
    (edit : FunctionEdit input optimized fi) (base relocated row : Nat)
    (inside : row ≤ edit.original.blocks.val.length) :
    blockPc edit.updated relocated row = relocated + Compaction.position
      (keepRows edit.keep edit.original.blocks.val) (blockPc edit.original base row - base) :=
  RowCompaction.block_pc _ _ edit.keep (fun _ _ found => edit.row_width found)
    base relocated row inside

/-- The only omitted PCs are those selected by the production bitmap in the
one function edited by this invocation. -/
def FunctionEdit.keepPc {input optimized : ssa.SsaProgram} {fi : Usize}
    (run : FunctionEdit input optimized fi) (base : Nat) (modAtom pc : Nat) : Bool :=
  if modAtom = run.original.mod_atom.val ∧ base ≤ pc then
    keepRows run.keep run.original.blocks.val (pc - base)
  else true

theorem FunctionEdit.keepPc_other_module {input optimized : ssa.SsaProgram}
    {fi : Usize} (run : FunctionEdit input optimized fi) (base modAtom pc : Nat)
    (other : modAtom ≠ run.original.mod_atom.val) :
    run.keepPc base modAtom pc = true := by
  simp [FunctionEdit.keepPc, other]

theorem FunctionEdit.keepPc_before {input optimized : ssa.SsaProgram}
    {fi : Usize} (run : FunctionEdit input optimized fi) (base modAtom pc : Nat)
    (before : pc < base) :
    run.keepPc base modAtom pc = true := by
  simp [FunctionEdit.keepPc, Nat.not_le_of_gt before]

theorem FunctionEdit.keepPc_after {input optimized : ssa.SsaProgram} {fi : Usize}
    (run : FunctionEdit input optimized fi) (base modAtom pc : Nat)
    (after : blockPc run.original base run.original.blocks.val.length ≤ pc) :
    run.keepPc base modAtom pc = true := by
  rw [blockPc_rowOffset] at after
  unfold FunctionEdit.keepPc
  split
  · apply RowCompaction.keepRows_outside
    omega
  · rfl

theorem FunctionEdit.position_other_module {input optimized : ssa.SsaProgram}
    {fi : Usize} (run : FunctionEdit input optimized fi) (base modAtom pc : Nat)
    (other : modAtom ≠ run.original.mod_atom.val) :
    Compaction.position (run.keepPc base modAtom) pc = pc :=
  position_all_retained _ _ (fun index _ => run.keepPc_other_module base modAtom index other)

theorem FunctionEdit.position_before {input optimized : ssa.SsaProgram} {fi : Usize}
    (run : FunctionEdit input optimized fi) (base modAtom pc : Nat) (before : pc ≤ base) :
    Compaction.position (run.keepPc base modAtom) pc = pc :=
  position_all_retained _ _ (fun index inside => run.keepPc_before base modAtom index (inside.trans_le before))

theorem FunctionEdit.position_inside {input optimized : ssa.SsaProgram} {fi : Usize}
    (run : FunctionEdit input optimized fi) (base offset : Nat) :
    Compaction.position (run.keepPc base run.original.mod_atom.val) (base + offset) =
      base + Compaction.position (keepRows run.keep run.original.blocks.val) offset := by
  rw [position_add, run.position_before base run.original.mod_atom.val base le_rfl]
  congr 1
  apply position_congr_bounded
  intro index _
  simp [FunctionEdit.keepPc]

/-- A retained PC in a later function is shifted only by the shrinkage of
the one edited function in that module. -/
theorem FunctionEdit.position_after {input optimized : ssa.SsaProgram} {fi : Usize}
    (run : FunctionEdit input optimized fi) (base pc : Nat)
    (later : blockPc run.original base run.original.blocks.val.length ≤ pc) :
    Compaction.position (run.keepPc base run.original.mod_atom.val) pc =
      blockPc run.updated base run.updated.blocks.val.length +
        (pc - blockPc run.original base run.original.blocks.val.length) := by
  let oldEnd := blockPc run.original base run.original.blocks.val.length
  have splitAt : pc = oldEnd + (pc - oldEnd) := by
    change oldEnd ≤ pc at later
    omega
  have trailing := position_all_retained
    (fun offset => run.keepPc base run.original.mod_atom.val (oldEnd + offset)) (pc - oldEnd)
    (fun offset _ => run.keepPc_after base _ _ (by
      change oldEnd ≤ oldEnd + offset
      omega))
  have atEnd :
      Compaction.position (run.keepPc base run.original.mod_atom.val) oldEnd =
        blockPc run.updated base run.updated.blocks.val.length := by
    have sourceEnd : oldEnd = base + rowOffset run.original.blocks.val run.original.blocks.val.length :=
      blockPc_rowOffset _ _ _
    rw [sourceEnd, run.position_inside, run.block_count]
    have final := run.block_pc base base run.original.blocks.val.length le_rfl
    rw [blockPc_rowOffset run.original base, Nat.add_sub_cancel_left] at final
    exact final.symm
  conv_lhs => rw [splitAt, position_add]
  rw [trailing, atEnd]

theorem reference_blockPc_add_base (f : ssa.SsaFunction) (base row : Nat) :
    blockPc f base row = base + blockPc f 0 row := by
  simp only [blockPc_rowOffset, Nat.zero_add]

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
def FunctionReplacement.referenceBase {input optimized : ssa.SsaProgram} {fi : Usize}
    (run : FunctionReplacement input optimized fi) : Nat :=
  functionsEnd ((input.functions.val.take fi.val).filter
    fun f => f.mod_atom.val == run.original.mod_atom.val) 0

/-- One unchanged function stays in its own module with the same code and
a constant shift of its PC interval. The selected function uses its actual
compacted function and its original module base. -/
inductive FunctionPlacement {input optimized : ssa.SsaProgram} {fi : Usize}
    (run : FunctionReplacement input optimized fi) :
    (ssa.SsaFunction × Nat) → (ssa.SsaFunction × Nat) → Prop where
  | otherModule {f : ssa.SsaFunction} {base : Nat}
      (other : f.mod_atom.val ≠ run.original.mod_atom.val) :
      FunctionPlacement run (f, base) (f, base)
  | before {f : ssa.SsaFunction} {base : Nat}
      (prior : blockPc f base f.blocks.val.length ≤ run.referenceBase) :
      FunctionPlacement run (f, base) (f, base)
  | after {f : ssa.SsaFunction} {base : Nat}
      (sameModule : f.mod_atom.val = run.original.mod_atom.val)
      (later : blockPc run.original run.referenceBase run.original.blocks.val.length ≤ base) :
      FunctionPlacement run (f, base)
        (f, blockPc run.updated run.referenceBase run.updated.blocks.val.length +
          (base - blockPc run.original run.referenceBase run.original.blocks.val.length))
  | selected : FunctionPlacement run (run.original, run.referenceBase) (run.updated, run.referenceBase)

private theorem located_before {input optimized : ssa.SsaProgram} {fi : Usize}
    (run : FunctionReplacement input optimized fi)
    (functions : List ssa.SsaFunction) (start : Nat)
    (bound : functionsEnd functions start ≤ run.referenceBase) :
    List.Forall₂ (FunctionPlacement run) (placeFunctions functions start) (placeFunctions functions start) := by
  induction functions generalizing start with
  | nil => exact .nil
  | cons f tail ih =>
    change functionsEnd tail (blockPc f start f.blocks.val.length) ≤ run.referenceBase at bound
    exact .cons (.before ((functionsEnd_ge tail _).trans bound)) (ih _ bound)

private theorem located_after {input optimized : ssa.SsaProgram} {fi : Usize}
    (run : FunctionReplacement input optimized fi)
    (functions : List ssa.SsaFunction) (offset : Nat)
    (inModule : ∀ f ∈ functions, f.mod_atom.val = run.original.mod_atom.val) :
    let before := blockPc run.original run.referenceBase run.original.blocks.val.length
    let after := blockPc run.updated run.referenceBase run.updated.blocks.val.length
    List.Forall₂ (FunctionPlacement run) (placeFunctions functions (before + offset))
      (placeFunctions functions (after + offset)) := by
  dsimp only
  induction functions generalizing offset with
  | nil => exact .nil
  | cons f rest ih =>
    let before := blockPc run.original run.referenceBase run.original.blocks.val.length
    let after := blockPc run.updated run.referenceBase run.updated.blocks.val.length
    change List.Forall₂ (FunctionPlacement run)
      ((f, before + offset) :: placeFunctions rest (blockPc f (before + offset) f.blocks.val.length))
      ((f, after + offset) :: placeFunctions rest (blockPc f (after + offset) f.blocks.val.length))
    apply List.Forall₂.cons
    · have current := FunctionPlacement.after (run := run) (f := f) (base := before + offset)
          (inModule f List.mem_cons_self) (Nat.le_add_right _ _)
      simpa only [before, after, Nat.add_sub_cancel_left] using current
    · rw [reference_blockPc_add_base f (before + offset), reference_blockPc_add_base f (after + offset),
        Nat.add_assoc, Nat.add_assoc]
      exact ih _ (fun g present => inModule g (List.mem_cons_of_mem _ present))

private theorem located_other {input optimized : ssa.SsaProgram} {fi : Usize}
    (run : FunctionReplacement input optimized fi) (functions : List ssa.SsaFunction) (start : Nat)
    (other : ∀ f ∈ functions, f.mod_atom.val ≠ run.original.mod_atom.val) :
    List.Forall₂ (FunctionPlacement run) (placeFunctions functions start) (placeFunctions functions start) := by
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

theorem FunctionReplacement.source_target_function_lists {input optimized : ssa.SsaProgram}
    {fi : Usize} (run : FunctionReplacement input optimized fi) :
    input.functions.val = input.functions.val.take fi.val ++ run.original :: input.functions.val.drop (fi.val + 1) ∧
    optimized.functions.val = input.functions.val.take fi.val ++ run.updated :: input.functions.val.drop (fi.val + 1) := by
  obtain ⟨before, after⟩ := split_replace run.sourceAt run.updated
  refine ⟨before, ?_⟩
  simpa only [run.output, alloc.vec.Vec.set_val_eq] using after

/-- Apply the production linker to the actual updated function arena. Module
order is preserved and each code interval is paired with its original. -/
theorem FunctionReplacement.located_functions {input optimized : ssa.SsaProgram} {fi : Usize}
    (run : FunctionReplacement input optimized fi) (modAtom : Nat) :
    List.Forall₂ (FunctionPlacement run) (moduleLayout input modAtom) (moduleLayout optimized modAtom) := by
  let pred := fun (f : ssa.SsaFunction) => f.mod_atom.val == modAtom
  obtain ⟨source, target⟩ := run.source_target_function_lists
  let first := (input.functions.val.take fi.val).filter pred
  let last := (input.functions.val.drop (fi.val + 1)).filter pred
  have moduleEq : run.updated.mod_atom = run.original.mod_atom := run.header.modAtom
  change List.Forall₂ (FunctionPlacement run) (placeFunctions (input.functions.val.filter pred) 0)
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
    change List.Forall₂ (FunctionPlacement run)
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


theorem FunctionPlacement.header {input optimized : ssa.SsaProgram}
    {fi : Usize} {run : FunctionReplacement input optimized fi}
    {source target : ssa.SsaFunction × Nat} (paired : FunctionPlacement run source target) :
    SameFunctionHeader source.1 target.1 := by
  cases paired with
  | selected => exact run.header
  | otherModule => exact .refl _
  | before => exact .refl _
  | after => exact .refl _

abbrev FunctionEdit.referenceBase {input optimized : ssa.SsaProgram} {fi : Usize}
    (run : FunctionEdit input optimized fi) : Nat := run.replacement.referenceBase

theorem FunctionEdit.located_functions {input optimized : ssa.SsaProgram} {fi : Usize}
    (run : FunctionEdit input optimized fi) (modAtom : Nat) :
    List.Forall₂ (FunctionPlacement run.replacement) (moduleLayout input modAtom)
      (moduleLayout optimized modAtom) :=
  run.replacement.located_functions modAtom

theorem FunctionPlacement.entry {input optimized : ssa.SsaProgram}
    {fi : Usize} {run : FunctionEdit input optimized fi}
    {source target : ssa.SsaFunction × Nat} (paired : FunctionPlacement run.replacement source target) :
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

/-- A PC map gives the actual relocated base of every function in the
paired reference layouts. -/
def FunctionReplacement.RelocatesEntries {input optimized : ssa.SsaProgram} {fi : Usize}
    (run : FunctionReplacement input optimized fi) (layout : PcLayout) : Prop :=
  ∀ source target, FunctionPlacement run source target →
    target.2 = layout source.1.mod_atom.val source.2

private theorem entry_search {input optimized : ssa.SsaProgram}
    {fi : Usize} {run : FunctionReplacement input optimized fi} {layout : PcLayout}
    (relocates : run.RelocatesEntries layout)
    {before after : List (ssa.SsaFunction × Nat)}
    (paired : List.Forall₂ (FunctionPlacement run) before after)
    (modAtom : Nat) (inModule : ∀ location ∈ before, location.1.mod_atom.val = modAtom) (id : ssa.FuncId) :
    findEntry after id = (findEntry before id).map (layout modAtom) := by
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
      have point := relocates _ _ related
      rw [show source.mod_atom.val = modAtom from inModule _ List.mem_cons_self] at point
      exact congrArg some point
    · have targetName : ¬target.id.val = id.val := by rw [same]; exact named
      simp only [List.findSome?_cons, lookup, named, targetName, ite_false]
      exact tailMatch

theorem FunctionReplacement.linked_entry {input optimized : ssa.SsaProgram}
    {fi : Usize} (run : FunctionReplacement input optimized fi) {layout : PcLayout}
    (relocates : run.RelocatesEntries layout) (modAtom : Nat) (id : ssa.FuncId) :
    findEntry (moduleLayout optimized modAtom) id =
      (findEntry (moduleLayout input modAtom) id).map (layout modAtom) := by
  apply entry_search relocates (run.located_functions modAtom) modAtom ?_ id
  intro place member
  change place ∈ placeFunctions (input.functions.val.filter (fun f => f.mod_atom.val == modAtom)) 0 at member
  exact beq_iff_eq.mp (List.mem_filter.mp (placeFunctions_origin member)).2

/-- The real linker looks up the same function IDs after compaction and
relocates the address of each successful lookup. -/
theorem FunctionEdit.linked_entry {input optimized : ssa.SsaProgram}
    {fi : Usize} (run : FunctionEdit input optimized fi)
    (modAtom : Nat) (id : ssa.FuncId) :
    findEntry (moduleLayout optimized modAtom) id =
      (findEntry (moduleLayout input modAtom) id).map
        (Compaction.position (run.keepPc run.referenceBase modAtom)) :=
  run.replacement.linked_entry (layout := fun m => Compaction.position (run.keepPc run.referenceBase m))
    (fun _ _ paired => FunctionPlacement.entry (run := run) paired)
    modAtom id

/-- The module-local relocation computed from the actual bitmap and linker
prefix of the optimized function. -/
def FunctionEdit.pcLayout {input optimized : ssa.SsaProgram} {fi : Usize}
    (run : FunctionEdit input optimized fi) : PcLayout :=
  fun modAtom => Compaction.position (run.keepPc run.referenceBase modAtom)

theorem FunctionEdit.keepPc_instruction {input optimized : ssa.SsaProgram} {fi : Usize}
    (edit : FunctionEdit input optimized fi) (base : Nat)
    {row column : Nat} {block : ssa.SsaBlock} (found : edit.original.blocks.val[row]? = some block)
    (within : column ≤ block.instrs.val.length) :
    edit.keepPc base edit.original.mod_atom.val (blockPc edit.original base row + column) =
      if column < block.instrs.val.length then edit.keep row column else true := by
  rw [blockPc_rowOffset, Nat.add_assoc]
  have inside : base ≤ base + (rowOffset edit.original.blocks.val row + column) := Nat.le_add_right _ _
  simp only [FunctionEdit.keepPc, and_true, inside, ite_true, Nat.add_sub_cancel_left]
  exact RowCompaction.keepRows_point edit.keep found within

theorem FunctionEdit.column_pc {input optimized : ssa.SsaProgram} {fi : Usize}
    (edit : FunctionEdit input optimized fi) {row column : Nat} {block : ssa.SsaBlock}
    (found : edit.original.blocks.val[row]? = some block) (within : column ≤ block.instrs.val.length) :
    edit.pcLayout edit.original.mod_atom.val (blockPc edit.original edit.referenceBase row + column) =
      blockPc edit.updated edit.referenceBase row + Compaction.position (edit.keep row) column := by
  rw [FunctionEdit.pcLayout, blockPc_rowOffset edit.original edit.referenceBase, Nat.add_assoc,
    edit.position_inside]
  have mapped := RowCompaction.column_pc edit.original edit.updated edit.keep
    (fun _ _ stored => edit.row_width stored) edit.referenceBase edit.referenceBase found within
  rwa [blockPc_rowOffset edit.original edit.referenceBase, Nat.add_assoc, Nat.add_sub_cancel_left] at mapped

theorem FunctionReplacement.paired_functions {input optimized : ssa.SsaProgram} {fi : Usize}
    (run : FunctionReplacement input optimized fi) {index : Nat} {source : ssa.SsaFunction}
    (found : input.functions.val[index]? = some source) :
    ∃ target, optimized.functions.val[index]? = some target ∧ SameFunctionHeader source target := by
  by_cases selected : index = fi.val
  · subst index
    have same := Option.some.inj (found.symm.trans run.sourceAt)
    subst source
    refine ⟨run.updated, ?_, run.header⟩
    simp only [run.output, alloc.vec.Vec.set_val_eq,
      List.getElem?_set_self (List.getElem?_eq_some_iff.mp run.sourceAt).1]
  · refine ⟨source, ?_, .refl _⟩
    simpa only [run.output, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm selected)] using found

theorem FunctionReplacement.no_function_lookup {input optimized : ssa.SsaProgram} {fi : Usize}
    (run : FunctionReplacement input optimized fi) {index : Nat}
    (absent : input.functions.val[index]? = none) :
    optimized.functions.val[index]? = none := by
  have beyond := List.getElem?_eq_none_iff.mp absent
  apply List.getElem?_eq_none_iff.mpr
  simpa only [run.output, alloc.vec.Vec.set_val_eq, List.length_set] using beyond

/-- Relink a CoreSSA function ID to the same ABI and its actual relocated
entry address. Missing and invalid identities still fail to resolve. -/
theorem FunctionReplacement.linked_callee {input optimized : ssa.SsaProgram} {fi : Usize}
    (run : FunctionReplacement input optimized fi) {layout : PcLayout}
    (relocates : run.RelocatesEntries layout) (idFn : ssa.FuncId) :
    LinkedCallee layout ((Extracted.CoreToFullSsa.programLink (funIndex := none) input).callee idFn)
      ((Extracted.CoreToFullSsa.programLink (funIndex := none) optimized).callee idFn) := by
  change LinkedCallee layout (calleeImpl input idFn) (calleeImpl optimized idFn)
  let resolve (p : ssa.SsaProgram) (f : ssa.SsaFunction) : Option (ssa.SsaFunction × Nat) := do
    if f.id.val ≠ idFn.val then none else
    let pc ← findEntry (moduleLayout p f.mod_atom.val) idFn
    return (f, pc)
  change LinkedCallee layout
    (do let f ← input.functions.val[idFn.val]?; resolve input f)
    (do let f ← optimized.functions.val[idFn.val]?; resolve optimized f)
  cases before : input.functions.val[idFn.val]? with
  | none =>
    rw [run.no_function_lookup before]
    exact .absent
  | some source =>
    obtain ⟨target, after, header⟩ := run.paired_functions before
    rw [after]
    change LinkedCallee layout (resolve input source) (resolve optimized target)
    unfold resolve
    rw [header.id, header.modAtom]
    split
    · exact .absent
    · rw [run.linked_entry relocates source.mod_atom.val idFn]
      cases findEntry (moduleLayout input source.mod_atom.val) idFn with
      | none => exact .absent
      | some pc => exact .present header.modAtom header.funAtom header.conv header.params header.results rfl


theorem FunctionReplacement.linked_export_ids {input optimized : ssa.SsaProgram}
    {funIndex : Option Extracted.CoreToFullSsa.FunIndexTable}
    {fi : Usize} (run : FunctionReplacement input optimized fi) :
    (Extracted.CoreToFullSsa.programLink optimized funIndex).exportId =
      (Extracted.CoreToFullSsa.programLink input funIndex).exportId := by
  rw [run.output]
  rfl

theorem FunctionReplacement.linked_literals {input optimized : ssa.SsaProgram}
    {fi : Usize} (run : FunctionReplacement input optimized fi) :
    (Extracted.CoreToFullSsa.programLink (funIndex := none) optimized).literal =
      (Extracted.CoreToFullSsa.programLink (funIndex := none) input).literal := by
  rw [run.output]
  rfl


private abbrev moduleCode := linkHelper% moduleCode

theorem FunctionEdit.paired_functions {input optimized : ssa.SsaProgram} {fi : Usize}
    (run : FunctionEdit input optimized fi) {index : Nat} {source : ssa.SsaFunction}
    (found : input.functions.val[index]? = some source) :
    ∃ target, optimized.functions.val[index]? = some target ∧ SameFunctionHeader source target :=
  run.replacement.paired_functions found

theorem FunctionEdit.no_function_lookup {input optimized : ssa.SsaProgram} {fi : Usize}
    (run : FunctionEdit input optimized fi) {index : Nat}
    (absent : input.functions.val[index]? = none) :
    optimized.functions.val[index]? = none :=
  run.replacement.no_function_lookup absent

theorem FunctionEdit.linked_callee {input optimized : ssa.SsaProgram} {fi : Usize}
    (run : FunctionEdit input optimized fi) (idFn : ssa.FuncId) :
    LinkedCallee run.pcLayout ((Extracted.CoreToFullSsa.programLink (funIndex := none) input).callee idFn)
      ((Extracted.CoreToFullSsa.programLink (funIndex := none) optimized).callee idFn) :=
  run.replacement.linked_callee (fun _ _ paired => FunctionPlacement.entry (run := run) paired) idFn

theorem FunctionEdit.linked_export_ids {input optimized : ssa.SsaProgram}
    {funIndex : Option Extracted.CoreToFullSsa.FunIndexTable} {fi : Usize}
    (run : FunctionEdit input optimized fi) :
    (Extracted.CoreToFullSsa.programLink optimized funIndex).exportId =
      (Extracted.CoreToFullSsa.programLink input funIndex).exportId :=
  run.replacement.linked_export_ids

theorem FunctionEdit.linked_literals {input optimized : ssa.SsaProgram} {fi : Usize}
    (run : FunctionEdit input optimized fi) :
    (Extracted.CoreToFullSsa.programLink (funIndex := none) optimized).literal =
      (Extracted.CoreToFullSsa.programLink (funIndex := none) input).literal :=
  run.replacement.linked_literals

theorem reference_export_table {core : ssa.SsaProgram} {external : Exports} {program : Program}
    (built : Extracted.CoreToFullSsa.program (funIndex := none) core external = some program) :
    program.exports = fun modAtom funAtom arity =>
      match (Extracted.CoreToFullSsa.programLink (funIndex := none) core).exportId modAtom funAtom arity with
      | some idFn => ((findEntry (moduleLayout core modAtom) idFn).map Export.function).getD .undefined
      | none => external modAtom funAtom arity := by
  let modules := (core.functions.val.map (·.mod_atom.val)).eraseDups
  let link := Extracted.CoreToFullSsa.programLink (funIndex := none) core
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
theorem FunctionReplacement.reference_tables {input optimized : ssa.SsaProgram}
    {fi : Usize} (run : FunctionReplacement input optimized fi) {layout : PcLayout}
    (relocates : run.RelocatesEntries layout)
    {external : Exports} {source target : Program}
    (closures : (Extracted.CoreToFullSsa.programLink (funIndex := none) optimized).funs =
      layout.closures (Extracted.CoreToFullSsa.programLink (funIndex := none) input).funs)
    (before : Extracted.CoreToFullSsa.program (funIndex := none) input external = some source)
    (after : Extracted.CoreToFullSsa.program (funIndex := none) optimized (layout.exports external) = some target) :
    target.exports = layout.exports source.exports ∧
      target.funs = layout.closures source.funs ∧ target.atomTable = source.atomTable := by
  have oldTables := Extracted.CoreToFullSsa.program_tables before
  have newTables := Extracted.CoreToFullSsa.program_tables after
  refine ⟨?_, newTables.2.trans (closures.trans (congrArg _ oldTables.2.symm)),
    newTables.1.trans ?_⟩
  · rw [reference_export_table after, reference_export_table before]
    funext modAtom funAtom arity
    rw [run.linked_export_ids]
    unfold PcLayout.exports
    cases found : (Extracted.CoreToFullSsa.programLink (funIndex := none) input).exportId modAtom funAtom arity with
    | none => simp [found]
    | some idFn =>
      simp only [run.linked_entry relocates, found]
      cases findEntry (moduleLayout input modAtom) idFn <;> rfl
  · rw [oldTables.1, run.output]


theorem FunctionEdit.reference_tables {input optimized : ssa.SsaProgram}
    {fi : Usize} (run : FunctionEdit input optimized fi)
    {external : Exports} {source target : Program}
    (closures : (Extracted.CoreToFullSsa.programLink (funIndex := none) optimized).funs =
      run.pcLayout.closures (Extracted.CoreToFullSsa.programLink (funIndex := none) input).funs)
    (before : Extracted.CoreToFullSsa.program (funIndex := none) input external = some source)
    (after : Extracted.CoreToFullSsa.program (funIndex := none) optimized (run.pcLayout.exports external) = some target) :
    target.exports = run.pcLayout.exports source.exports ∧
      target.funs = run.pcLayout.closures source.funs ∧ target.atomTable = source.atomTable :=
  run.replacement.reference_tables (fun _ _ paired => FunctionPlacement.entry (run := run) paired)
    closures before after

/-- The exact selected code rows occur at the recorded base in both actual
module layouts. -/
theorem FunctionReplacement.selected_locations {input optimized : ssa.SsaProgram}
    {fi : Usize} (run : FunctionReplacement input optimized fi) :
    (run.original, run.referenceBase) ∈ moduleLayout input run.original.mod_atom.val ∧
    (run.updated, run.referenceBase) ∈ moduleLayout optimized run.updated.mod_atom.val := by
  let pred := fun (f : ssa.SsaFunction) => f.mod_atom.val == run.original.mod_atom.val
  obtain ⟨source, target⟩ := run.source_target_function_lists
  have moduleEq : run.updated.mod_atom = run.original.mod_atom := run.header.modAtom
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

theorem FunctionEdit.selected_locations {input optimized : ssa.SsaProgram}
    {fi : Usize} (run : FunctionEdit input optimized fi) :
    (run.original, run.referenceBase) ∈ moduleLayout input run.original.mod_atom.val ∧
    (run.updated, run.referenceBase) ∈ moduleLayout optimized run.updated.mod_atom.val :=
  run.replacement.selected_locations

/-- Outside the edited function, the PC map is a translation on the
entire code interval of each unchanged function. -/
theorem FunctionPlacement.unchanged_position {input optimized : ssa.SsaProgram}
    {fi : Usize} {run : FunctionEdit input optimized fi}
    {f g : ssa.SsaFunction} {base relocated pc : Nat}
    (paired : FunctionPlacement run.replacement (f, base) (g, relocated))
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
      change blockPc run.updated run.referenceBase run.updated.blocks.val.length +
        (pc - blockPc run.original run.referenceBase run.original.blocks.val.length) =
        blockPc run.updated run.referenceBase run.updated.blocks.val.length +
          (base - blockPc run.original run.referenceBase run.original.blocks.val.length) + (pc - base)
      change blockPc run.original run.referenceBase run.original.blocks.val.length ≤ base at later
      omega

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

/-- Each original block entry moves with its enclosing function, counting
only retained instructions in earlier rows of the edited function. -/
theorem FunctionPlacement.block_location {input optimized : ssa.SsaProgram} {fi : Usize}
    {run : FunctionEdit input optimized fi} {source target : ssa.SsaFunction × Nat}
    (paired : FunctionPlacement run.replacement source target) (row : Nat)
    (within : row < source.1.blocks.val.length) :
    blockPc target.1 target.2 row = run.pcLayout source.1.mod_atom.val (blockPc source.1 source.2 row) := by
  cases paired with
  | otherModule other => exact (run.position_other_module _ _ _ other).symm
  | @before f base prior =>
    exact (run.position_before _ _ _ ((block_pc_le_end f base row).trans prior)).symm
  | @after f base sameModule later =>
    change blockPc f (_ + _) row = Compaction.position (run.keepPc run.referenceBase f.mod_atom.val)
      (blockPc f base row)
    rw [sameModule, run.position_after _ _ (later.trans (block_pc_ge_base f base row)),
      reference_blockPc_add_base f (_ + _), reference_blockPc_add_base f base row]
    change blockPc run.original run.referenceBase run.original.blocks.val.length ≤ base at later
    change blockPc run.updated run.referenceBase run.updated.blocks.val.length +
      (base - blockPc run.original run.referenceBase run.original.blocks.val.length) +
      blockPc f 0 row = blockPc run.updated run.referenceBase run.updated.blocks.val.length +
        (base + blockPc f 0 row - blockPc run.original run.referenceBase run.original.blocks.val.length)
    omega
  | selected =>
    change blockPc run.updated run.referenceBase row = Compaction.position
      (run.keepPc run.referenceBase run.original.mod_atom.val) (blockPc run.original run.referenceBase row)
    rw [run.block_pc run.referenceBase run.referenceBase row within.le,
      blockPc_rowOffset run.original run.referenceBase, Nat.add_sub_cancel_left, run.position_inside]

end BeamcProofs.Opt.FullPassSound
