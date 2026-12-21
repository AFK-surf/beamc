import BeamcProofs.Opt.Extracted.PipelineFunction
import BeamcProofs.Opt.FullPassSound.Gvn.ReferenceLowering
import BeamcProofs.Opt.FullPassSound.Gvn.Coordinates
import BeamcProofs.Sim.SsaToMach.LowerRtHeap
import BeamcProofs.Sim.SsaToMach.LowerRtReductionTrace
import BeamcProofs.Opt.FullPassSound.Shared.ReferenceTablesWith

namespace BeamcProofs.Sim.SsaToMach.LowerRtReductionLink

open Aeneas.Std BeamcCore.Opt
open Spec FullMachine
open Opt.Extracted
open Opt.Extracted.CoreToFullSsa (blockPc)
open Opt.Extracted.Pipeline (replaceFunction)
open Opt.FullPassSound
open Opt.FullPassSound.Gvn
open LowerRtPlacement (RuntimeCheck blockWithoutChecks functionHeader)
open LowerRtReductionTrace (RemovesOnlyChecks ErasableCheck)

/-- Retention policy for a single CoreSSA function. The linker needs only
the closure-creation rows to remain in the code. -/
structure RowFilter where
  keepInstruction : ssa.SsaInstr → Bool
  keepClosure : ∀ dst id free, keepInstruction (.MakeFun dst id free) = true
  /-- The `-nifs` stub's query rows stay (`CoreToFullSsa.nifArgs` reads them). -/
  keepNif : ∀ dsts args fail, keepInstruction (.Prim dsts .NifStart args fail) = true

def RowFilter.block (policy : RowFilter) (block : ssa.SsaBlock) :
    ssa.BlockId × alloc.vec.Vec ssa.ValId × ssa.SsaTerm × List ssa.SsaInstr :=
  (block.id, block.params, block.term, block.instrs.val.filter policy.keepInstruction)

def checkFilter (check : RuntimeCheck) : RowFilter :=
  ⟨check.keepInstruction, fun _ _ _ => by cases check <;> rfl, fun _ _ _ => by cases check <;> rfl⟩

variable (policy : RowFilter)

def stripBlock (block : ssa.SsaBlock) : ssa.SsaBlock :=
  let rows := alloc.vec.Vec.from (block.instrs.val.filter policy.keepInstruction)
    ((List.length_filter_le ..).trans block.instrs.slice.property)
  { block with instrs := rows }

/-- The common CoreSSA function obtained by retaining the rows selected by the policy. -/
def strip (f : ssa.SsaFunction) : ssa.SsaFunction :=
  have bound : f.blocks.val.length ≤ Usize.max := f.blocks.slice.property
  let rows := alloc.vec.Vec.from (f.blocks.val.map (stripBlock policy))
    (by simpa only [List.length_map] using bound)
  { f with blocks := rows }

theorem strip_rows (f : ssa.SsaFunction) :
    (strip policy f).blocks.val = f.blocks.val.map (stripBlock policy) := by
  change (Slice.from _ _).val = _
  rw [Slice.from_val]

theorem strip_instrs (b : ssa.SsaBlock) :
    (stripBlock policy b).instrs.val = b.instrs.val.filter policy.keepInstruction := by
  change (Slice.from _ _).val = _
  rw [Slice.from_val]

theorem strip_of_layout {f output : ssa.SsaFunction}
    (layout : functionHeader output = functionHeader f ∧
      output.blocks.val.map (policy.block) = f.blocks.val.map (policy.block)) :
    strip policy output = strip policy f := by
  obtain ⟨header, rows⟩ := layout
  have shape : (strip policy output).blocks = (strip policy f).blocks := by
    apply alloc.vec.Vec.ext
    rw [strip_rows, strip_rows]
    apply List.ext_getElem?
    intro i
    have same := congrArg (fun xs => xs[i]?) rows
    simp only [List.getElem?_map] at same ⊢
    cases h : output.blocks.val[i]? <;> cases j : f.blocks.val[i]? <;>
      simp only [h, j, Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at same ⊢
    · rename_i src dst
      cases src
      cases dst
      simp only [RowFilter.block, Prod.mk.injEq] at same
      obtain ⟨rfl, rfl, rfl, same⟩ := same
      simp only [stripBlock, ssa.SsaBlock.mk.injEq, true_and, and_true]
      apply alloc.vec.Vec.ext
      change (Slice.from _ _).val = (Slice.from _ _).val
      simpa only [Slice.from_val] using same
  cases output
  cases f
  simp only [functionHeader, ssa.SsaFunction.mk.injEq] at header
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl⟩ := header
  simpa only [strip, ssa.SsaFunction.mk.injEq, true_and, and_true] using shape

def retainRow (f : ssa.SsaFunction) (row column : Nat) : Bool :=
  ((f.blocks.val[row]?.bind fun block => block.instrs.val[column]?).map policy.keepInstruction).getD true

private theorem compact_filter (items : List α) (keep : α → Bool) (mask : Nat → Bool)
    (agrees : ∀ i item, items[i]? = some item → mask i = keep item) :
    Compaction.compact mask items = items.filter keep := by
  induction items generalizing mask with
  | nil => rfl
  | cons head tail ih =>
    rw [Compaction.compact, agrees 0 head rfl,
      ih (fun i => mask (i + 1)) (fun i item found => agrees (i + 1) item found)]
    simp only [List.filter_cons]

theorem strip_row {f : ssa.SsaFunction} {row : Nat} {b : ssa.SsaBlock}
    (read : f.blocks.val[row]? = some b) :
    (strip policy f).blocks.val[row]? = some (stripBlock policy b) := by
  rw [strip_rows, List.getElem?_map, read, Option.map_some]

private theorem strip_params (f : ssa.SsaFunction) (row : Nat) :
    ((strip policy f).blocks.val[row]?).map ssa.SsaBlock.params =
      (f.blocks.val[row]?).map ssa.SsaBlock.params := by
  rw [strip_rows, List.getElem?_map]
  cases f.blocks.val[row]? <;> rfl

private theorem strip_columns {f : ssa.SsaFunction} {row : Nat} {b : ssa.SsaBlock}
    (read : f.blocks.val[row]? = some b) :
    Compaction.compact (retainRow policy f row) b.instrs.val = (stripBlock policy b).instrs.val := by
  rw [strip_instrs]
  apply compact_filter
  intro column instruction found
  simp [retainRow, read, found]

def stripEdit {p : ssa.SsaProgram} {slot : Usize} {f : ssa.SsaFunction}
    (atSlot : p.functions.val[slot.val]? = some f) :
    FunctionEdit p (replaceFunction p slot (strip policy f)) slot where
  original := f
  updated := strip policy f
  sourceAt := atSlot
  output := rfl
  header := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  keep := retainRow policy f
  block_count := by rw [strip_rows, List.length_map]
  row_width := fun read =>
    ⟨_, strip_row policy read, by rw [← strip_columns policy read, Compaction.compact_length]⟩

local elab "referenceHelper%" helper:ident : term => do
  let moduleName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))

private abbrev moduleLayout := referenceHelper% moduleLayout
private abbrev placeFunctions := referenceHelper% placeFunctions

theorem strip_closures {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {p : ssa.SsaProgram} {slot : Usize} {f : ssa.SsaFunction}
    (atSlot : p.functions.val[slot.val]? = some f) :
    (CoreToFullSsa.programLink (replaceFunction p slot (strip policy f)) funIndex).funs =
      (stripEdit policy atSlot).pcLayout.closures (CoreToFullSsa.programLink p funIndex).funs := by
  let edit := stripEdit policy atSlot
  exact reference_closures_with edit.pcLayout (fun _ _ found => edit.paired_functions found)
    (fun _ absent => edit.no_function_lookup absent) edit.linked_entry funIndex

private theorem relocation {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {p : ssa.SsaProgram} {slot : Usize} {f : ssa.SsaFunction}
    (atSlot : p.functions.val[slot.val]? = some f) :
    let edit := stripEdit policy atSlot
    ReferenceRelocation edit.pcLayout f (strip policy f) edit.referenceBase edit.referenceBase
      (CoreToFullSsa.programLink p funIndex)
      (CoreToFullSsa.programLink (replaceFunction p slot (strip policy f)) funIndex) := by
  let edit := stripEdit policy atSlot
  refine ⟨rfl, rfl, strip_params policy f, ?_, edit.linked_callee, edit.linked_export_ids, ?_,
    edit.linked_literals, by first | rfl | (exact moved.funIndex) | (exact relocation.funIndex)⟩
  · exact FunctionPlacement.block_location (run := edit) .selected
  · rw [strip_closures policy atSlot]
    exact edit.pcLayout.closure_signatures _

theorem strip_reference {p : ssa.SsaProgram} {slot : Usize} {f : ssa.SsaFunction}
    (atSlot : p.functions.val[slot.val]? = some f) {source : FullSsa.Program} {external : Exports}
    (run : CoreToFullSsa.program (funIndex := none) p external = some source) :
    ∃ target, CoreToFullSsa.program (funIndex := none) (replaceFunction p slot (strip policy f))
      ((stripEdit policy atSlot).pcLayout.exports external) = some target := by
  let edit := stripEdit policy atSlot
  apply Gvn.reference_program_after_edit edit run (strip_closures policy atSlot)
  obtain ⟨original, resolve, link⟩ := linked_reference_function_at run (List.mem_of_getElem? atSlot)
    edit.selected_locations.1
  have moved := relocation (funIndex := none) policy atSlot
  change ∃ body, CoreToFullSsa.function (strip policy f) edit.referenceBase (fun _ => none)
    (CoreToFullSsa.programLink (funIndex := none) (replaceFunction p slot (strip policy f))) = some body
  apply Gvn.reference_function_success (entry := stripBlock policy original.entry)
  · have read : f.blocks.val[0]? = some original.entry := by
      simpa only [List.head?_eq_getElem?] using original.entryRead
    change (strip policy f).blocks.val.head? = _
    simpa only [List.head?_eq_getElem?] using strip_row policy read
  · intro row member instruction retained
    obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
    have foundOriginal : ∃ b, f.blocks.val[index]? = some b ∧ row = stripBlock policy b := by
      change (strip policy f).blocks.val[index]? = some row at found
      rw [strip_rows, List.getElem?_map] at found
      cases read : f.blocks.val[index]? with
      | none => simp [read] at found
      | some b => exact ⟨b, rfl, (Option.some.inj (by simpa only [read, Option.map_some] using found)).symm⟩
    obtain ⟨b, read, rfl⟩ := foundOriginal
    rw [strip_instrs] at retained
    have mem : instruction ∈ b.instrs.val := (List.mem_filter.mp retained).1
    obtain ⟨column, stored⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨old, _, translated⟩ := original.instruction_at read stored
    rw [link] at translated
    rw [show (stripBlock policy original.entry).params.val = original.entry.params.val from rfl,
      moved.instruction, translated]
    exact ⟨_, rfl⟩
  · intro row member
    obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
    change (strip policy f).blocks.val[index]? = some row at found
    rw [strip_rows, List.getElem?_map] at found
    cases read : f.blocks.val[index]? with
    | none => simp [read] at found
    | some b =>
      have equal : stripBlock policy b = row := Option.some.inj (by simpa only [read, Option.map_some] using found)
      subst row
      obtain ⟨old, _, translated⟩ := original.terminator_at read
      rw [resolve, link] at translated
      have same := moved.terminator original.entry.params.val b.term
      rw [translated] at same
      change ((CoreToFullSsa.term (strip policy f) edit.referenceBase original.entry.params.val
        (fun _ => none) b.term (CoreToFullSsa.programLink (funIndex := none) (replaceFunction p slot (strip policy f)))).map
        FullSsa.Block.control) = _ at same
      cases result : CoreToFullSsa.term (strip policy f) edit.referenceBase original.entry.params.val
        (fun _ => none) b.term (CoreToFullSsa.programLink (funIndex := none) (replaceFunction p slot (strip policy f))) with
      | none => simp [result] at same
      | some term => exact ⟨term, result⟩

section Linked
variable {p : ssa.SsaProgram} {slot : Usize} {f : ssa.SsaFunction}
  (atSlot : p.functions.val[slot.val]? = some f)

local notation "edit" => stripEdit policy atSlot
local notation "normalized" => replaceFunction p slot (strip policy f)
local notation "keepPc" => FunctionEdit.keepPc (stripEdit policy atSlot) (FunctionEdit.referenceBase (stripEdit policy atSlot))
local notation "place" => FunctionEdit.pcLayout (stripEdit policy atSlot)

theorem member_of_placement {core : ssa.SsaProgram} {m base : Nat} {g : ssa.SsaFunction}
    (found : (g, base) ∈ moduleLayout core m) : g ∈ core.functions.val ∧ g.mod_atom.val = m := by
  have inside {items : List ssa.SsaFunction} {start : Nat}
      (h : (g, base) ∈ placeFunctions items start) : g ∈ items := by
    induction items generalizing start with
    | nil => cases h
    | cons g' rest ih =>
      change (g, base) ∈ (g', start) :: placeFunctions rest (blockPc g' start g'.blocks.val.length) at h
      rcases List.mem_cons.mp h with same | later
      · cases same
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih later)
  have member := List.mem_filter.mp (inside found)
  exact ⟨member.1, beq_iff_eq.mp member.2⟩

theorem pair_of_member {l r : List α} {rel : α → α → Prop}
    (paired : List.Forall₂ rel l r) {a : α} (member : a ∈ l) :
    ∃ b ∈ r, rel a b := by
  induction paired with
  | nil => cases member
  | cons here later ih =>
    rcases List.mem_cons.mp member with same | tail
    · cases same
      exact ⟨_, List.mem_cons_self, here⟩
    · obtain ⟨b, found, h⟩ := ih tail
      exact ⟨b, List.mem_cons_of_mem _ found, h⟩

theorem linked_relocation {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {g g' : ssa.SsaFunction} {base base' : Nat}
    (paired : FunctionPlacement (edit).replacement (g, base) (g', base')) :
    ReferenceRelocation place g g' base base' (CoreToFullSsa.programLink p funIndex)
      (CoreToFullSsa.programLink normalized funIndex) := by
  have placeBlock := FunctionPlacement.block_location (run := edit) paired
  have sameSigs : funSignatures (CoreToFullSsa.programLink normalized funIndex).funs =
      funSignatures (CoreToFullSsa.programLink p funIndex).funs := by
    rw [strip_closures policy atSlot]
    exact (place).closure_signatures _
  have rule (same : g' = g) : ReferenceRelocation place g g' base base'
      (CoreToFullSsa.programLink p funIndex) (CoreToFullSsa.programLink normalized funIndex) := by
    subst g'
    exact ⟨rfl, rfl, fun _ => rfl, placeBlock, (edit).linked_callee, (edit).linked_export_ids,
      sameSigs, (edit).linked_literals, by first | rfl | (exact moved.funIndex) | (exact relocation.funIndex)⟩
  cases paired
  · exact rule rfl
  · exact rule rfl
  · exact rule rfl
  · exact relocation policy atSlot

theorem entry_params {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {source target : FullSsa.Program}
    {g g' : ssa.SsaFunction} {base base' : Nat}
    (moved : ReferenceRelocation place g g' base base'
      (CoreToFullSsa.programLink p funIndex) (CoreToFullSsa.programLink normalized funIndex))
    (old : ReferenceFunctionCode source g base) (new : ReferenceFunctionCode target g' base') :
    new.entry.params = old.entry.params := by
  have params := moved.blockParams 0
  simp only [← List.head?_eq_getElem?, old.entryRead, new.entryRead, Option.map_some] at params
  exact Option.some.inj params

/-- Row correspondence in a linked function. The offset to the terminator
is the number of retained instructions in the row. -/
structure RowProjection (mask : Nat → Nat → Bool) (layout : PcLayout)
    (g g' : ssa.SsaFunction) (base base' n : Nat) (old new : ssa.SsaBlock) where
  bits : Nat → Bool
  term : new.term = old.term
  rows : new.instrs.val = Compaction.compact bits old.instrs.val
  policy : ∀ i ≤ old.instrs.val.length,
    mask g.mod_atom.val (blockPc g base n + i) =
      if i < old.instrs.val.length then bits i else true
  position : ∀ i ≤ old.instrs.val.length, layout g.mod_atom.val (blockPc g base n + i) =
    blockPc g' base' n + Compaction.position bits i

local elab "referenceLemma%" file:ident helper:ident : term => do
  let ns := `BeamcProofs.Opt.FullPassSound.Gvn
  Lean.mkConstWithLevelParams
    (Lean.mkPrivateNameCore (ns.append file.getId) (ns.append helper.getId))

theorem matched_row
    {g g' : ssa.SsaFunction} {base base' n : Nat} {old : ssa.SsaBlock}
    (paired : FunctionPlacement (edit).replacement (g, base) (g', base'))
    (nonempty : 0 < f.blocks.val.length)
    (read : g.blocks.val[n]? = some old) :
    ∃ new, g'.blocks.val[n]? = some new ∧ Nonempty (RowProjection keepPc place g g' base base' n old new) := by
  have unchanged (same : g' = g)
      (different : g.mod_atom.val ≠ f.mod_atom.val ∨ base ≠ (edit).referenceBase) :
      ∃ new, g'.blocks.val[n]? = some new ∧ Nonempty (RowProjection keepPc place g g' base base' n old new) := by
    subst g'
    have lower : base ≤ blockPc g base n := by
      rw [Opt.FullPassSound.reference_blockPc_add_base]
      omega
    have location (i : Nat) (inside : i ≤ old.instrs.val.length) :
        blockPc g base n + i < blockPc g base g.blocks.val.length := by
      have size := CoreToFullSsa.terminator_before_end (base := base) read
      omega
    have identity (i : Nat) : Compaction.position (fun _ => true) i = i :=
      RowCompaction.position_all_retained _ i (fun _ _ => rfl)
    refine ⟨old, read, ⟨⟨fun _ => true, rfl, ?_, ?_, ?_⟩⟩⟩
    · induction old.instrs.val with
      | nil => rfl
      | cons head tail ih =>
        change head :: tail = head :: Compaction.compact (fun _ => true) tail
        rw [← ih]
    · intro i inside
      have same := FunctionPlacement.unchanged_position (run := edit) paired different
        (show base ≤ blockPc g base n + i by omega) (location i inside)
      simp [same.2.1]
    · intro i inside
      have same := FunctionPlacement.unchanged_position (run := edit) paired different
        (show base ≤ blockPc g base n + i by omega) (location i inside)
      rw [identity, same.2.2, Opt.FullPassSound.reference_blockPc_add_base g base n,
        Opt.FullPassSound.reference_blockPc_add_base g base' n]
      omega
  cases paired with
  | selected =>
    exact ⟨stripBlock policy old, strip_row policy read, ⟨⟨retainRow policy f n, rfl, (strip_columns policy read).symm,
      (fun _ inside => (edit).keepPc_instruction (edit).referenceBase read inside),
      (fun _ inside => (edit).column_pc read inside)⟩⟩⟩
  | otherModule other => exact unchanged rfl (.inl other)
  | before earlier =>
    change blockPc g base g.blocks.val.length ≤ (edit).referenceBase at earlier
    have strict : base < blockPc g base g.blocks.val.length := by
      have valid := CoreToFullSsa.terminator_before_end (base := base) read
      have lower : base ≤ blockPc g base n := by
        rw [Opt.FullPassSound.reference_blockPc_add_base]
        omega
      omega
    exact unchanged rfl (.inr (by omega))
  | after inModule later =>
    change blockPc f (edit).referenceBase f.blocks.val.length ≤ base at later
    have strict : (edit).referenceBase < blockPc f (edit).referenceBase f.blocks.val.length := by
      obtain ⟨first, readFirst⟩ : ∃ first, f.blocks.val[0]? = some first :=
        ⟨_, List.getElem?_eq_getElem nonempty⟩
      have valid := CoreToFullSsa.terminator_before_end (base := (edit).referenceBase) readFirst
      have start : blockPc f (edit).referenceBase 0 = (edit).referenceBase := rfl
      omega
    exact unchanged rfl (.inr (by omega))


variable {source target : FullSsa.Program} {external : Exports}
  (before : CoreToFullSsa.program (funIndex := none) p external = some source)

include before in
private theorem selected_code :
    Nonempty (ReferenceFunctionCode source f (edit).referenceBase) := by
  obtain ⟨code, _, _⟩ := linked_reference_function_at before
    (List.mem_of_getElem? atSlot) (edit).selected_locations.1
  exact ⟨code⟩

include before in
theorem omitted_instruction {m pc : Nat} (omitted : keepPc m pc = false) :
    m = f.mod_atom.val ∧
    ∃ (code : ReferenceFunctionCode source f (edit).referenceBase) (instruction : ssa.SsaInstr) (block : FullSsa.Block),
      (source.blocks m)[pc]? = some block ∧
      CoreToFullSsa.instr f (edit).referenceBase code.entry.params.val instruction code.link = some block ∧
      policy.keepInstruction instruction = false ∧ code.link = CoreToFullSsa.programLink (funIndex := none) p := by
  have sameModule : m = f.mod_atom.val := by
    by_contra different
    rw [(edit).keepPc_other_module _ _ _ different] at omitted
    contradiction
  subst m
  have start : (edit).referenceBase ≤ pc := by
    by_contra beyond
    rw [(edit).keepPc_before _ _ _ (by omega)] at omitted
    contradiction
  have finish : pc < blockPc f (edit).referenceBase f.blocks.val.length := by
    by_contra beyond
    have endAt := (edit).keepPc_after (edit).referenceBase f.mod_atom.val pc (Nat.le_of_not_gt beyond)
    exact Bool.noConfusion (omitted.symm.trans endAt)
  obtain ⟨code, _, link⟩ := linked_reference_function_at before
    (List.mem_of_getElem? atSlot) (edit).selected_locations.1
  have inside : code.cfg.contains pc := by
    refine ⟨start, ?_⟩
    change pc < (edit).referenceBase + code.compiled.size
    exact code.end_pc ▸ finish
  obtain ⟨block, read, origin⟩ := code.instruction_location inside
  cases origin with
  | instruction row column b instruction _ rowAt instrAt pcAt lowered =>
    have inside := (List.getElem?_eq_some_iff.mp instrAt).1
    have rowPolicy := (edit).keepPc_instruction (edit).referenceBase rowAt inside.le
    change keepPc f.mod_atom.val (blockPc f (edit).referenceBase row + column) =
      (if column < b.instrs.val.length then retainRow policy f row column else true) at rowPolicy
    rw [pcAt, rowPolicy, ite_eq_left inside] at omitted
    have skip : policy.keepInstruction instruction = false := by
      simpa [stripEdit, retainRow, rowAt, instrAt] using omitted
    exact ⟨rfl, code, instruction, block, read, lowered, skip, link⟩
  | terminator row b term rowAt pcAt _ =>
    have rowPolicy := (edit).keepPc_instruction (edit).referenceBase rowAt (Nat.le_refl b.instrs.val.length)
    change keepPc f.mod_atom.val (blockPc f (edit).referenceBase row + b.instrs.val.length) = _ at rowPolicy
    simp only [pcAt, rowPolicy, Nat.lt_irrefl, ite_false] at omitted
    contradiction

include before in
theorem relocated_read {m pc : Nat} {block : FullSsa.Block}
    (after : CoreToFullSsa.program (funIndex := none) normalized (PcLayout.exports place external) = some target)
    (read : (source.blocks m)[pc]? = some block) (keepHere : keepPc m pc = true) :
    (target.blocks m)[place m pc]? = some (rewriteBlock (place m) id block) := by
  obtain ⟨g, base, old, _, moduleEq, location, oldResolve, oldLink, inside, cell⟩ :=
    linked_reference_pc_origin before read
  obtain ⟨⟨g', base'⟩, targetLocation, paired⟩ :=
    pair_of_member ((edit).located_functions m) location
  have move := linked_relocation (funIndex := none) policy atSlot paired
  have ⟨inTarget, targetModule⟩ := member_of_placement targetLocation
  have targetAt : CoreToFullSsa.ModuleFunctionAt normalized g' base' := by
    change (g', base') ∈ moduleLayout normalized g'.mod_atom.val
    rw [targetModule]
    exact targetLocation
  obtain ⟨new, newResolve, newLink⟩ := linked_reference_function_at after inTarget targetAt
  obtain ⟨actual, originalRead, origin⟩ := old.instruction_location
    ⟨inside, by
      change pc < base + old.compiled.size
      have bound := (Array.getElem?_eq_some_iff.mp cell).1
      omega⟩
  have sameBlock : actual = block := Option.some.inj (originalRead.symm.trans (moduleEq.symm ▸ read))
  subst block
  obtain ⟨selected⟩ := selected_code policy atSlot before
  have selectedNonempty : 0 < f.blocks.val.length := by
    cases h : f.blocks.val with
    | nil => have := selected.entryRead; rw [h] at this; cases this
    | cons _ _ => simp
  have params := entry_params policy atSlot move old new
  cases origin with
  | instruction n i b instruction _ rowAt instrAt atPc translated =>
    obtain ⟨row, rowRead, ⟨view⟩⟩ := matched_row policy atSlot paired selectedNonempty rowAt
    have inside := (List.getElem?_eq_some_iff.mp instrAt).1
    have bit : view.bits i = true := by
      rw [← moduleEq, atPc, view.policy i inside.le, ite_eq_left inside] at keepHere
      exact keepHere
    have stored : row.instrs.val[Compaction.position view.bits i]? = some instruction := by
      rw [view.rows, Compaction.compact_lookup _ _ _ bit, instrAt]
    obtain ⟨next, arrived, lowered⟩ := new.instruction_at rowRead stored
    rw [newLink, params, move.instruction, ← oldLink, translated, Option.map_some] at lowered
    have same := (Option.some.inj lowered).symm
    rw [← moduleEq, ← same, atPc, view.position i inside.le]
    simpa only [targetModule, moduleEq] using arrived
  | terminator n b term rowAt atPc translated =>
    obtain ⟨row, rowRead, ⟨view⟩⟩ := matched_row policy atSlot paired selectedNonempty rowAt
    obtain ⟨next, arrived, lowered⟩ := new.terminator_at rowRead
    rw [newResolve, newLink, params, view.term] at lowered
    rw [oldResolve, oldLink] at translated
    have same := move.terminator old.entry.params.val b.term
    rw [lowered, translated, Option.map_some, Option.map_some] at same
    have width : row.instrs.val.length =
        Compaction.position view.bits b.instrs.val.length := by
      rw [view.rows, Compaction.compact_length]
    rw [← moduleEq, ← Option.some.inj same, atPc, view.position _ le_rfl, ← width]
    simpa only [targetModule, moduleEq] using arrived


private def moduleFunctions (core : ssa.SsaProgram) (m : Nat) : List ssa.SsaFunction :=
  core.functions.val.filter (fun g => g.mod_atom.val == m)

local elab "functionEnd%" : term => do
  let moduleName := `BeamcProofs.Opt.FullPassSound.Shared.FunctionEdit
  let decl := `BeamcProofs.Opt.FullPassSound.functionsEnd
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName decl)

private abbrev functionsEnd := functionEnd%

private theorem module_size {core : ssa.SsaProgram} {outside : Exports}
    {program : FullSsa.Program} (built : CoreToFullSsa.program (funIndex := none) core outside = some program) (m : Nat) :
    (program.blocks m).size = functionsEnd (moduleFunctions core m) 0 :=
  CoreToFullSsa.programWith_module_size CoreToFullSsa.referenceMember_sized
    (member := CoreToFullSsa.referenceMember) built m

private theorem functions_end_shift (functions : List ssa.SsaFunction) (base : Nat) :
    functionsEnd functions base = base + functionsEnd functions 0 := by
  induction functions generalizing base with
  | nil => simp [show functionsEnd [] base = base from rfl, show functionsEnd [] 0 = 0 from rfl]
  | cons g rest ih =>
    change functionsEnd rest (blockPc g base g.blocks.val.length) =
      base + functionsEnd rest (blockPc g 0 g.blocks.val.length)
    rw [ih (blockPc g base g.blocks.val.length), ih (blockPc g 0 g.blocks.val.length),
      Opt.FullPassSound.reference_blockPc_add_base g base]
    omega

/-- The linked code of every module shrinks by exactly the omitted rows, for any member
translation whose rows fill their function's PC range. -/
theorem relocated_size_with {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {member : CoreToFullSsa.Member} (sized : member.Sized)
    (before : CoreToFullSsa.programWith member p external funIndex = some source)
    (after : CoreToFullSsa.programWith member normalized (PcLayout.exports place external) funIndex = some target)
    (m : Nat) :
    (target.blocks m).size = place m (source.blocks m).size := by
  rw [show (target.blocks m).size = functionsEnd (moduleFunctions normalized m) 0 from
      CoreToFullSsa.programWith_module_size sized after m,
    show (source.blocks m).size = functionsEnd (moduleFunctions p m) 0 from
      CoreToFullSsa.programWith_module_size sized before m]
  obtain ⟨old, new⟩ := (edit).replacement.source_target_function_lists
  let suffix := (p.functions.val.drop (slot.val + 1)).filter (fun g => g.mod_atom.val == m)
  let prior := (p.functions.val.take slot.val).filter (fun g => g.mod_atom.val == m)
  have lists :
      moduleFunctions p m = prior ++ (if f.mod_atom.val == m then [f] else []) ++ suffix ∧
      moduleFunctions normalized m =
        prior ++ (if f.mod_atom.val == m then [strip policy f] else []) ++ suffix := by
    unfold moduleFunctions
    constructor
    · nth_rw 1 [old]
      simp only [stripEdit, List.filter_append, List.filter_cons,
        List.append_assoc]
      cases f.mod_atom.val == m <;> rfl
    · rw [new]
      simp only [stripEdit, List.filter_append, List.filter_cons,
        List.append_assoc]
      have modEq : (strip policy f).mod_atom = f.mod_atom := rfl
      cases h : f.mod_atom.val == m <;> simp [h, prior, suffix, modEq]
  rw [lists.1, lists.2]
  by_cases same : m = f.mod_atom.val
  · subst m
    simp only [beq_self_eq_true, ite_true]
    have base : functionsEnd prior 0 = (edit).referenceBase := rfl
    have apply_append (a b : List ssa.SsaFunction) (start : Nat) :
        functionsEnd (a ++ b) start = functionsEnd b (functionsEnd a start) :=
      List.foldl_append ..
    rw [apply_append, apply_append, apply_append, apply_append, base]
    change functionsEnd suffix (blockPc (strip policy f) (edit).referenceBase (strip policy f).blocks.val.length) =
      place f.mod_atom.val (functionsEnd suffix (blockPc f (edit).referenceBase f.blocks.val.length))
    rw [functions_end_shift suffix (blockPc (strip policy f) (edit).referenceBase (strip policy f).blocks.val.length),
      functions_end_shift suffix (blockPc f (edit).referenceBase f.blocks.val.length)]
    have goes := (edit).position_after (edit).referenceBase
      (blockPc f (edit).referenceBase f.blocks.val.length + functionsEnd suffix 0) (Nat.le_add_right _ _)
    change place f.mod_atom.val (blockPc f (edit).referenceBase f.blocks.val.length + functionsEnd suffix 0) =
      blockPc (strip policy f) (edit).referenceBase (strip policy f).blocks.val.length +
      (blockPc f (edit).referenceBase f.blocks.val.length + functionsEnd suffix 0 -
        blockPc f (edit).referenceBase f.blocks.val.length) at goes
    rw [Nat.add_sub_cancel_left] at goes
    exact goes.symm
  · have different : (f.mod_atom.val == m) = false := beq_eq_false_iff_ne.mpr (Ne.symm same)
    simp only [different, Bool.false_eq_true, ite_false, List.append_nil]
    exact ((edit).position_other_module _ _ _ same).symm

theorem keep_outside_with
    (omittedInside : ∀ m pc, keepPc m pc = false → pc < (source.blocks m).size)
    (m pc : Nat) (outside : (source.blocks m).size ≤ pc) : keepPc m pc = true := by
  cases kept : keepPc m pc with
  | true => rfl
  | false => exact (Nat.not_lt_of_ge outside (omittedInside m pc kept)).elim

/-- Compacting the source program by the strip edit gives the linked program of the
stripped function, for any member translation: the rows it keeps move by `place`
(`relocatedRead`), the rows it omits are inside the source code (`omittedInside`), and
the tables move with the edit. -/
theorem strip_compact_with {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {member : CoreToFullSsa.Member} (sized : member.Sized)
    (before : CoreToFullSsa.programWith member p external funIndex = some source)
    (after : CoreToFullSsa.programWith member normalized (PcLayout.exports place external) funIndex = some target)
    (tables : target.exports = PcLayout.exports place source.exports ∧
      target.funs = PcLayout.closures place source.funs ∧ target.atomTable = source.atomTable)
    (relocatedRead : ∀ {m pc : Nat} {block : FullSsa.Block},
      (source.blocks m)[pc]? = some block → keepPc m pc = true →
        (target.blocks m)[place m pc]? = some (rewriteBlock (place m) id block))
    (omittedInside : ∀ m pc, keepPc m pc = false → pc < (source.blocks m).size) :
    LowerRtReductionTrace.compact keepPc source = target := by
  have blocks : (LowerRtReductionTrace.compact keepPc source).blocks = target.blocks := by
    funext m
    have size : ((LowerRtReductionTrace.compact keepPc source).blocks m).size =
        (target.blocks m).size := by
      rw [relocated_size_with policy atSlot sized before after m]
      simp [LowerRtReductionTrace.compact, Compaction.apply, Compaction.compact_length, FunctionEdit.pcLayout]
    apply Array.ext size
    intro pc one two
    have outside := keep_outside_with policy atSlot omittedInside m
    obtain ⟨origin, kept, rfl⟩ := Compaction.retained_preimage (keepPc m) (source.blocks m).size outside pc
    have step := Compaction.apply_lookup keepPc (fun _ _ => id) source m origin kept
    cases read : (source.blocks m)[origin]? with
    | none =>
      simp only [read, Option.map_none] at step
      have noPc := Array.getElem?_eq_none_iff.mp step
      exact False.elim (Nat.not_lt_of_ge noPc one)
    | some block =>
      have matched := relocatedRead read kept
      let pc := Compaction.position (keepPc m) origin
      have same : ((LowerRtReductionTrace.compact keepPc source).blocks m)[pc]? =
        (target.blocks m)[Compaction.position (keepPc m) origin]? := by
        change ((Compaction.apply keepPc (fun _ _ => id) source).blocks m)[pc]? = _
        rw [step, read]
        exact matched.symm
      dsimp only [pc] at same
      exact Option.some.inj (by simpa only [Array.getElem?_eq_getElem one,
        Array.getElem?_eq_getElem two] using same)
  cases source
  cases target
  simp only [LowerRtReductionTrace.compact, Compaction.apply, FullSsa.Program.mk.injEq] at blocks tables ⊢
  exact ⟨blocks, tables.1.symm, tables.2.2.symm, tables.2.1.symm⟩

include before in
private theorem relocated_size (after : CoreToFullSsa.program (funIndex := none) normalized
      (PcLayout.exports place external) = some target) (m : Nat) :
    (target.blocks m).size = place m (source.blocks m).size :=
  relocated_size_with policy atSlot CoreToFullSsa.referenceMember_sized
    (member := CoreToFullSsa.referenceMember) before after m

/-- A row the strip edit omits lies in the selected function's code, for any member
translation whose rows fill their function's PC range. -/
theorem omitted_inside_with {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {member : CoreToFullSsa.Member} (sized : member.Sized)
    (before : CoreToFullSsa.programWith member p external funIndex = some source)
    (m pc : Nat) (kept : keepPc m pc = false) : pc < (source.blocks m).size := by
  have sameModule : m = f.mod_atom.val := by
    by_contra different
    rw [(edit).keepPc_other_module _ _ _ different] at kept
    contradiction
  subst m
  have start : (edit).referenceBase ≤ pc := by
    by_contra beyond
    rw [(edit).keepPc_before _ _ _ (by omega)] at kept
    contradiction
  have finish : pc < blockPc f (edit).referenceBase f.blocks.val.length := by
    by_contra beyond
    have endAt := (edit).keepPc_after (edit).referenceBase f.mod_atom.val pc (Nat.le_of_not_gt beyond)
    exact Bool.noConfusion (kept.symm.trans endAt)
  obtain ⟨rows, lowered, codeRead⟩ := CoreToFullSsa.programWith_function_at sized before
    (List.mem_of_getElem? atSlot) (edit).selected_locations.1
  have width := sized _ _ _ _ _ lowered
  have inside : pc - (edit).referenceBase < rows.size := by omega
  have cell := codeRead (pc - (edit).referenceBase) inside
  rw [Nat.add_sub_cancel' start, Array.getElem?_eq_getElem inside] at cell
  exact (Array.getElem?_eq_some_iff.mp cell).1

include before in
private theorem omitted_inside (m pc : Nat) (kept : keepPc m pc = false) : pc < (source.blocks m).size :=
  omitted_inside_with policy atSlot CoreToFullSsa.referenceMember_sized
    (member := CoreToFullSsa.referenceMember) before m pc kept

include before in
theorem keep_outside (m pc : Nat) (outside : (source.blocks m).size ≤ pc) : keepPc m pc = true :=
  keep_outside_with policy atSlot (omitted_inside policy atSlot before) m pc outside

include before in
theorem strip_compact (after : CoreToFullSsa.program (funIndex := none) normalized
      (PcLayout.exports place external) = some target) :
    LowerRtReductionTrace.compact keepPc source = target :=
  strip_compact_with policy atSlot CoreToFullSsa.referenceMember_sized
    (member := CoreToFullSsa.referenceMember) before after
    ((edit).reference_tables (strip_closures policy atSlot) before after)
    (fun read kept => relocated_read policy atSlot before after read kept)
    (omitted_inside policy atSlot before)

end Linked

variable (check : RuntimeCheck)

theorem keep_safe {p : ssa.SsaProgram} {slot : Usize} {f : ssa.SsaFunction}
    (atSlot : p.functions.val[slot.val]? = some f) {source : FullSsa.Program} {external : Exports}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source) :
    RemovesOnlyChecks ((stripEdit (checkFilter check) atSlot).keepPc
      (stripEdit (checkFilter check) atSlot).referenceBase) source := by
  intro m pc omitted
  obtain ⟨_, _, instruction, block, read, lowered, skip, _⟩ :=
    omitted_instruction (checkFilter check) atSlot before omitted
  refine ⟨block, read, ?_⟩
  change check.keepInstruction instruction = false at skip
  cases check <;> cases instruction <;> simp only [RuntimeCheck.keepInstruction, reduceCtorEq] at skip
  · exact (Option.some.inj lowered) ▸ ErasableCheck.reductions _
  · exact (Option.some.inj lowered) ▸ ErasableCheck.heap _

theorem replacement_at {p : ssa.SsaProgram} {slot : Usize} {f : ssa.SsaFunction}
    (atSlot : p.functions.val[slot.val]? = some f) (updated : ssa.SsaFunction) :
    (replaceFunction p slot updated).functions.val[slot.val]? = some updated := by
  rw [replaceFunction, alloc.vec.Vec.set_val_eq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp atSlot).1]

theorem replace_twice (p : ssa.SsaProgram) (slot : Usize) (first second : ssa.SsaFunction) :
    replaceFunction (replaceFunction p slot first) slot second = replaceFunction p slot second := by
  unfold replaceFunction
  congr 1
  apply alloc.vec.Vec.ext
  simp only [alloc.vec.Vec.set_val_eq, List.set_set]

/-- Apply the relocation used to erase runtime checks in the selected
function to the current frame and every continuation, ignoring only budget. -/
def normalizedState {p : ssa.SsaProgram} {slot : Usize} {f : ssa.SsaFunction}
    (atSlot : p.functions.val[slot.val]? = some f) (state : FullMachine.State World) : FullMachine.State World :=
  (stripEdit (checkFilter check) atSlot).pcLayout.state (Licm.withBudget state 0)

/-- Initial states agree after relocating the PCs in both linked programs. -/
def EntryAgreement {p : ssa.SsaProgram} {slot : Usize} {f : ssa.SsaFunction}
    (atSlot : p.functions.val[slot.val]? = some f) (output : ssa.SsaFunction)
    (s t : FullMachine.State World) : Prop :=
  normalizedState check (replacement_at atSlot output) t = normalizedState check atSlot s

/-- Compaction fixes PC zero, and an initial frame has no saved addresses. -/
theorem EntryAgreement.initial_zero {p : ssa.SsaProgram} {slot : Usize} {f : ssa.SsaFunction}
    (atSlot : p.functions.val[slot.val]? = some f) (output : ssa.SsaFunction)
    (moduleAtom : Nat) (process : Process World) (args : List FullVal) :
    EntryAgreement check atSlot output (FullMachine.State.initial ⟨moduleAtom, 0⟩ process args)
      (FullMachine.State.initial ⟨moduleAtom, 0⟩ process args) := rfl

/-- A fallback resolver cannot point into the edited module. The ordinary
compiler link resolves those function addresses through its CoreSSA tables. -/
def ExternalOutside (external : Exports) (m : Nat) : Prop :=
  ∀ n arity pc, external m n arity ≠ .function pc

theorem fixed_externals (policy : RowFilter) {p : ssa.SsaProgram} {slot : Usize} {f : ssa.SsaFunction}
    (atSlot : p.functions.val[slot.val]? = some f)
    {external : Exports} (outside : ExternalOutside external f.mod_atom.val) :
    (stripEdit policy atSlot).pcLayout.exports external = external := by
  funext m n arity
  unfold PcLayout.exports
  cases found : external m n arity
  case function pc =>
    by_cases same : m = f.mod_atom.val
    · subst m
      exact False.elim (outside _ _ _ found)
    · have pcEq := (stripEdit policy atSlot).position_other_module (stripEdit policy atSlot).referenceBase m pc same
      change Export.function ((stripEdit policy atSlot).pcLayout m pc) = Export.function pc
      exact congrArg Export.function pcEq
  all_goals rfl

/-- The two layout projections link to the same compacted program.
Each projection relocates both the active PC and physical continuation PCs. -/
theorem compact_eq_of_layout {p : ssa.SsaProgram} {slot : Usize} {f output : ssa.SsaFunction}
    (atSlot : p.functions.val[slot.val]? = some f)
    (layout : functionHeader output = functionHeader f ∧
      output.blocks.val.map policy.block = f.blocks.val.map policy.block)
    {external : Exports} (outside : ExternalOutside external f.mod_atom.val)
    {source target : FullSsa.Program}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (replaceFunction p slot output) external = some target) :
    LowerRtReductionTrace.compact
      ((stripEdit policy (replacement_at atSlot output)).keepPc
        (stripEdit policy (replacement_at atSlot output)).referenceBase) target =
    LowerRtReductionTrace.compact ((stripEdit policy atSlot).keepPc
      (stripEdit policy atSlot).referenceBase) source := by
  have updated := replacement_at atSlot output
  have moduleEq := congrArg ssa.SsaFunction.mod_atom
    layout.1
  change output.mod_atom = f.mod_atom at moduleEq
  have outsideTarget : ExternalOutside external output.mod_atom.val := by rwa [moduleEq]
  obtain ⟨sourceNormal, sourceRun⟩ := strip_reference policy atSlot before
  obtain ⟨targetNormal, targetRun⟩ := strip_reference policy updated after
  have sourceCompact := strip_compact policy atSlot before sourceRun
  have targetCompact := strip_compact policy updated after targetRun
  rw [fixed_externals policy atSlot outside] at sourceRun
  rw [fixed_externals policy updated outsideTarget, replace_twice, strip_of_layout policy layout] at targetRun
  have same := Option.some.inj (targetRun.symm.trans sourceRun)
  exact targetCompact.trans (same.trans sourceCompact.symm)

/-- Successful extraction of the production pass refines the finite
observations of the original function in its actual linked program. The
entry relation relocates coordinates, preserves register and process
contents, and ignores the remaining reductions budget. -/
private theorem erased_finite (runtime : Runtime World)
    {p : ssa.SsaProgram} {slot : Usize} {f output : ssa.SsaFunction}
    (atSlot : p.functions.val[slot.val]? = some f)
    (layout : functionHeader output = functionHeader f ∧
      output.blocks.val.map (blockWithoutChecks check) = f.blocks.val.map (blockWithoutChecks check))
    {external : Exports} (outside : ExternalOutside external f.mod_atom.val)
    {source target : FullSsa.Program}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (replaceFunction p slot output) external = some target)
    {s t : FullMachine.State World}
    (initial : EntryAgreement check atSlot output s t) :
    ObservableTraceRefines (executionTraces runtime target t) (executionTraces runtime source s) := by
  have updated := replacement_at atSlot output
  have paired := compact_eq_of_layout (checkFilter check) atSlot layout outside before after
  exact LowerRtReductionTrace.finite_of_compact_eq runtime
    (LowerRtReductionTrace.waitNextKept_of_reference fun _ _ _ => reference_code_shape before)
    (LowerRtReductionTrace.waitNextKept_of_reference fun _ _ _ => reference_code_shape after)
    (keep_safe check atSlot before) (keep_safe check updated after) paired initial

/-- The production reduction pass preserves finite observations. -/
theorem inserted_finite (runtime : Runtime World)
    {p : ssa.SsaProgram} {slot : Usize} {f withReds : ssa.SsaFunction}
    (atSlot : p.functions.val[slot.val]? = some f)
    (inserted : BeamcCore.LowerRt.lower_rt.insert_cycle_reductions f = .ok withReds)
    {external : Exports} (outside : ExternalOutside external f.mod_atom.val)
    {source target : FullSsa.Program}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (replaceFunction p slot withReds) external = some target)
    {s t : FullMachine.State World}
    (initial : EntryAgreement .reductions atSlot withReds s t) :
    ObservableTraceRefines (executionTraces runtime target t) (executionTraces runtime source s) :=
  erased_finite .reductions runtime atSlot (LowerRtPlacement.insert_cycle_reductions_layout inserted)
    outside before after initial

/-- The production heap writeback uses the same linked compaction proof. -/
theorem rebuilt_finite (runtime : Runtime World)
    {p : ssa.SsaProgram} {slot : Usize} {f rebuilt : ssa.SsaFunction}
    (atSlot : p.functions.val[slot.val]? = some f)
    (ran : LowerRtPlacement.rebuildHeapChecks f = .ok (.Ok rebuilt))
    {external : Exports} (outside : ExternalOutside external f.mod_atom.val)
    {source target : FullSsa.Program}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (replaceFunction p slot rebuilt) external = some target)
    {s t : FullMachine.State World}
    (initial : EntryAgreement .heap atSlot rebuilt s t) :
    ObservableTraceRefines (executionTraces runtime target t) (executionTraces runtime source s) :=
  erased_finite .heap runtime atSlot (LowerRtPlacement.rebuild_heap_checks_layout ran)
    outside before after initial

end BeamcProofs.Sim.SsaToMach.LowerRtReductionLink
