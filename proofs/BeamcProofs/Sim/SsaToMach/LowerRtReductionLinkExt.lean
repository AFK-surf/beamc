import BeamcProofs.Sim.SsaToMach.LowerRtReductionLink
import BeamcProofs.Opt.Extracted.CoreToFullSsaExtRelocate
import BeamcProofs.Opt.Extracted.CoreToFullSsaLink

/-!
# Stripping rows from a function of `programExt`

The full-form instance of the strip compaction in `LowerRtReductionLink`. The
member-generic part (`relocated_size_with`, `omitted_inside_with`,
`strip_compact_with`) is shared with the reference translation; this file
supplies what depends on the rows: each row the edit keeps moves by the
edit's layout (`relocated_read_ext`), the tables move with it
(`tables_ext`).

The premise `stripHandlers` says stripping does not change which blocks are
handler landings (`handlerAt`); the strip policy of either check pass meets it
because `afterReductionHeader` skips every runtime check (`RedsCheck` and `HeapCheck`,
`dropWhile isRuntimeCheck`).
-/

namespace BeamcProofs.Sim.SsaToMach.LowerRtReductionLink

open Aeneas.Std BeamcCore.Opt
open Spec FullMachine
open Opt.Extracted
open Opt.Extracted.CoreToFullSsa (blockPc handlerAt resumeAt ExtFunctionCode programExt
  programExt_function_code programExt_pc_origin)
open Opt.Extracted.Pipeline (replaceFunction)
open Opt.FullPassSound
open Opt.FullPassSound.Gvn
open CoreToFullSsa.Internal (findEntry moduleLayout)
open LowerRtPlacement (functionHeader)

variable (policy : RowFilter)

section Linked
variable {p : ssa.SsaProgram} {slot : Usize} {f : ssa.SsaFunction}
  (atSlot : p.functions.val[slot.val]? = some f)

local notation "edit" => stripEdit policy atSlot
local notation "normalized" => replaceFunction p slot (strip policy f)
local notation "keepPc" => FunctionEdit.keepPc (stripEdit policy atSlot) (FunctionEdit.referenceBase (stripEdit policy atSlot))
local notation "place" => FunctionEdit.pcLayout (stripEdit policy atSlot)

variable {source target : FullSsa.Program} {external : Exports}

/-- The tables of the stripped program move with the edit. -/
theorem tables_ext {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} (before : programExt p external funIndex = some source)
    (after : programExt normalized (PcLayout.exports place external) funIndex = some target) :
    target.exports = PcLayout.exports place source.exports ∧
      target.funs = PcLayout.closures place source.funs ∧ target.atomTable = source.atomTable := by
  have old := CoreToFullSsa.programWith_tables (member := CoreToFullSsa.extMember) before
  have new := CoreToFullSsa.programWith_tables (member := CoreToFullSsa.extMember) after
  refine ⟨?_, new.2.1.trans ((strip_closures policy atSlot).trans (congrArg _ old.2.1.symm)),
    new.1.trans old.1.symm⟩
  rw [new.2.2, old.2.2]
  funext modAtom funAtom arity
  rw [(edit).linked_export_ids]
  unfold PcLayout.exports
  cases found : (CoreToFullSsa.programLink p funIndex).exportId modAtom funAtom arity with
  | none => simp [found]
  | some idFn =>
    have entry : findEntry (moduleLayout normalized modAtom) idFn =
        (findEntry (moduleLayout p modAtom) idFn).map (place modAtom) :=
      (edit).linked_entry modAtom idFn
    simp only [entry, found]
    cases findEntry (moduleLayout p modAtom) idFn <;> rfl

private theorem nonempty_of_code {program : FullSsa.Program} {g : ssa.SsaFunction} {base : Nat}
    (code : ExtFunctionCode program g base) : 0 < g.blocks.val.length := by
  cases h : g.blocks.val with
  | nil => have := code.entryRead; rw [h] at this; cases this
  | cons _ _ => simp

private theorem handlers_of_placement {g g' : ssa.SsaFunction} {base base' : Nat}
    (stripHandlers : ∀ e, handlerAt (strip policy f) e = handlerAt f e)
    (paired : FunctionPlacement (edit).replacement (g, base) (g', base')) :
    ∀ e, handlerAt g' e = handlerAt g e := by
  cases paired <;> first | exact fun _ => rfl | exact stripHandlers

/-- A row's body holds the same `-nifs` queries after stripping: the policy keeps every `NifStart` row
(`RowFilter.keepNif`). -/
private theorem any_filter_of {α : Type} {p q : α → Bool} (keep : ∀ x, p x = true → q x = true) :
    ∀ l : List α, (l.filter q).any p = l.any p
  | [] => rfl
  | x :: xs => by
    have ih := any_filter_of keep xs
    by_cases hq : q x = true
    · simp [List.filter_cons, hq, ih]
    · have hp : p x = false := by
        cases h : p x
        · rfl
        · exact absurd (keep x h) hq
      simp [List.filter_cons, hq, hp, ih]

/-- **Stripping keeps a query's stub arguments** (`nifArgs`): it keeps every `NifStart` row and every
terminator and row number. -/
theorem nifArgs_strip (g : ssa.SsaFunction) (d : List ssa.ValId) :
    CoreToFullSsa.nifArgs (strip policy g) d = CoreToFullSsa.nifArgs g d := by
  have holds : ∀ d b, CoreToFullSsa.holdsNifQuery d (stripBlock policy b) = CoreToFullSsa.holdsNifQuery d b := by
    intro d b
    unfold CoreToFullSsa.holdsNifQuery
    rw [strip_instrs]
    apply any_filter_of
    intro i matched
    cases i <;> simp [CoreToFullSsa.isNifQuery] at matched
    rename_i dsts op args fail
    cases op <;> simp [CoreToFullSsa.isNifQuery] at matched
    exact policy.keepNif dsts args fail
  refine CoreToFullSsa.nifArgs_congr (by simp [strip_rows]) (fun d' k h1 h2 => ?_) (fun k h1 h2 => ?_) d
  · have e : (strip policy g).blocks.val[k] = stripBlock policy g.blocks.val[k] := by
      simp [strip_rows]
    rw [e]
    exact holds d' _
  · have e : (strip policy g).blocks.val[k] = stripBlock policy g.blocks.val[k] := by
      simp [strip_rows]
    rw [e]
    rfl

private theorem nifs_of_placement {g g' : ssa.SsaFunction} {base base' : Nat}
    (paired : FunctionPlacement (edit).replacement (g, base) (g', base')) :
    ∀ d, CoreToFullSsa.nifArgs g' d = CoreToFullSsa.nifArgs g d := by
  cases paired <;> first | exact fun _ => rfl | exact nifArgs_strip policy f

/-- A kept wait stays the last instruction of its row. -/
private theorem resume_kept {names : CoreToFullSsa.ExtCtx} {g g' : ssa.SsaFunction} {base base' : Nat}
    {entry : List ssa.ValId} {link link' : CoreToFullSsa.Link} {b row : ssa.SsaBlock}
    {bits : Nat → Bool} {index : Nat} {i : ssa.SsaInstr} {block : FullSsa.Block}
    (moved : ReferenceRelocation place g g' base base' link link')
    (term : row.term = b.term)
    (rows : row.instrs.val = Compaction.compact bits b.instrs.val)
    (bit : bits index = true)
    (translated : CoreToFullSsa.instrExt names g base entry i link (resumeAt g base entry b index) =
      some block) :
    CoreToFullSsa.instrExt names g' base' entry i link'
        (resumeAt g' base' entry row (Compaction.position bits index)) =
      CoreToFullSsa.instrExt names g' base' entry i link'
        ((resumeAt g base entry b index).map (FullSsa.Edge.relocate (place g.mod_atom.val) id)) := by
  by_cases wait : ∃ duration timedOut, i = .RecvWait duration timedOut
  · obtain ⟨duration, timedOut, rfl⟩ := wait
    by_cases last : index + 1 = b.instrs.val.length
    · have width : Compaction.position bits index + 1 = row.instrs.val.length := by
        rw [rows, Compaction.compact_length, ← last, Compaction.position_next, bit]
        rfl
      unfold resumeAt
      rw [if_pos width, if_pos last, term, CoreToFullSsa.resumeEdge_relocated moved]
    · unfold resumeAt at translated
      rw [if_neg last] at translated
      exact (CoreToFullSsa.instrExt_wait_resume translated).elim
  · exact CoreToFullSsa.instrExt_resume_irrelevant
      (fun duration timedOut same => wait ⟨duration, timedOut, same⟩) _ _

/-- Each row the strip edit keeps reads, moved, at its new address. -/
theorem relocated_read_ext {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} (stripHandlers : ∀ e, handlerAt (strip policy f) e = handlerAt f e)
    (before : programExt p external funIndex = some source)
    (after : programExt normalized (PcLayout.exports place external) funIndex = some target)
    {m pc : Nat} {block : FullSsa.Block}
    (read : (source.blocks m)[pc]? = some block) (keepHere : keepPc m pc = true) :
    (target.blocks m)[place m pc]? = some (rewriteBlock (place m) id block) := by
  obtain ⟨g, base, old, inProgram, moduleEq, location, oldLink, oldNames, inside, cell⟩ :=
    programExt_pc_origin before read
  subst moduleEq
  obtain ⟨⟨g', base'⟩, targetLocation, paired⟩ :=
    pair_of_member ((edit).located_functions g.mod_atom.val) location
  have move := linked_relocation (funIndex := funIndex) policy atSlot paired
  have handlersOf := handlers_of_placement policy atSlot stripHandlers paired
  have nifsOf := nifs_of_placement policy atSlot paired
  have ⟨inTarget, targetModule⟩ := member_of_placement targetLocation
  have targetAt : CoreToFullSsa.ModuleFunctionAt normalized g' base' := by
    change (g', base') ∈ moduleLayout normalized g'.mod_atom.val
    rw [targetModule]
    exact targetLocation
  obtain ⟨new, newLink, newNames⟩ := programExt_function_code after inTarget targetAt
  obtain ⟨selected, -, -⟩ := programExt_function_code before (List.mem_of_getElem? atSlot)
    (edit).selected_locations.1
  have params : new.entry.params = old.entry.params := by
    have same := move.blockParams 0
    simp only [← List.head?_eq_getElem?, old.entryRead, new.entryRead, Option.map_some] at same
    exact Option.some.inj same
  have names : new.names = old.names := by rw [newNames, oldNames]; rfl
  obtain ⟨n, b, index, rowAt, atPc, origin⟩ :=
    CoreToFullSsa.functionExt_position old.entryRead old.lowered (offset := pc - base) cell
  have pcAt : pc = blockPc g base n + index := by omega
  obtain ⟨row, rowRead, ⟨view⟩⟩ := matched_row policy atSlot paired (nonempty_of_code selected) rowAt
  rcases origin with ⟨i, instrAt, translated⟩ | ⟨last, translated⟩
  · have inside := (List.getElem?_eq_some_iff.mp instrAt).1
    have bit : view.bits index = true := by
      rw [pcAt, view.policy index inside.le, ite_eq_left inside] at keepHere
      exact keepHere
    have stored : row.instrs.val[Compaction.position view.bits index]? = some i := by
      rw [view.rows, Compaction.compact_lookup _ _ _ bit, instrAt]
    obtain ⟨actual, arrived, lowered⟩ := new.instruction_at rowRead stored
    rw [names, newLink, params] at lowered
    rw [oldLink] at translated
    rw [resume_kept policy atSlot move view.term view.rows bit translated,
      CoreToFullSsa.instrExt_relocated move handlersOf nifsOf, translated, Option.map_some] at lowered
    have same := Option.some.inj lowered
    rw [pcAt, view.position index inside.le, same]
    simpa only [targetModule] using arrived
  · obtain ⟨actual, arrived, lowered⟩ := new.terminator_at rowRead
    rw [newLink, params, view.term] at lowered
    rw [oldLink] at translated
    have width : row.instrs.val.length = Compaction.position view.bits b.instrs.val.length := by
      rw [view.rows, Compaction.compact_length]
    have there : place g.mod_atom.val (base + (pc - base)) =
        blockPc g' base' n + row.instrs.val.length := by
      rw [atPc, last, view.position _ le_rfl, width]
    have next : ∀ r < g.blocks.val.length,
        blockPc g' base' r = blockPc g' base' n + row.instrs.val.length + 1 ↔
          blockPc g base r = base + (pc - base) + 1 := by
      intro r inside
      rw [atPc, last, CoreToFullSsa.blockPc_next_iff rowRead (by rw [CoreToFullSsa.ReferenceRelocation.length_eq move]; omega),
        CoreToFullSsa.blockPc_next_iff rowAt inside.le]
    have relocated := CoreToFullSsa.termBlockExt_relocated move old.entry.params.val b.term
      (base + (pc - base)) (blockPc g' base' n + row.instrs.val.length) next
    rw [relocated, translated, Option.map_some] at lowered
    have pcEq : pc = base + (pc - base) := by omega
    have same := Option.some.inj lowered
    rw [pcEq, there, same]
    simpa only [targetModule] using arrived

/-- Every function placed in the stripped program translates. -/
theorem function_relocated_ext {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} (stripHandlers : ∀ e, handlerAt (strip policy f) e = handlerAt f e)
    (before : programExt p external funIndex = some source) {m : Nat} {g g' : ssa.SsaFunction}
    {base base' : Nat} (location : (g, base) ∈ moduleLayout p m)
    (paired : FunctionPlacement (edit).replacement (g, base) (g', base')) :
    ∃ rows, CoreToFullSsa.functionExt (.ofProgram (replaceFunction p slot (strip policy f))) g' base'
      (CoreToFullSsa.programLink (replaceFunction p slot (strip policy f)) funIndex) = some rows := by
  obtain ⟨inProgram, moduleEq⟩ := member_of_placement location
  subst moduleEq
  obtain ⟨old, oldLink, oldNames⟩ := programExt_function_code before inProgram location
  obtain ⟨selected, -, -⟩ := programExt_function_code before (List.mem_of_getElem? atSlot)
    (edit).selected_locations.1
  have move := linked_relocation (funIndex := funIndex) policy atSlot paired
  have handlersOf := handlers_of_placement policy atSlot stripHandlers paired
  have nifsOf := nifs_of_placement policy atSlot paired
  have firstParams := move.blockParams 0
  rw [← List.head?_eq_getElem?, ← List.head?_eq_getElem?, old.entryRead, Option.map_some] at firstParams
  obtain ⟨entry, head, params⟩ : ∃ entry, g'.blocks.val.head? = some entry ∧
      entry.params = old.entry.params := by
    cases h : g'.blocks.val.head? with
    | none => rw [h] at firstParams; cases firstParams
    | some entry =>
      rw [h, Option.map_some] at firstParams
      exact ⟨entry, rfl, Option.some.inj firstParams⟩
  have names : CoreToFullSsa.ExtCtx.ofProgram (replaceFunction p slot (strip policy f)) = old.names := by
    rw [oldNames]; rfl
  rw [names]
  have source_row : ∀ {row : Nat} {b' : ssa.SsaBlock}, g'.blocks.val[row]? = some b' →
      ∃ b, g.blocks.val[row]? = some b := by
    intro row b' read
    have inside := (List.getElem?_eq_some_iff.mp read).1
    rw [CoreToFullSsa.ReferenceRelocation.length_eq move] at inside
    exact ⟨_, List.getElem?_eq_getElem inside⟩
  apply CoreToFullSsa.functionExt_of_rows head
  · intro row b' k' i read at_
    obtain ⟨b, rowAt⟩ := source_row read
    obtain ⟨row', rowRead, ⟨view⟩⟩ := matched_row policy atSlot paired (nonempty_of_code selected) rowAt
    have same : row' = b' := Option.some.inj (rowRead.symm.trans read)
    subst same
    rw [view.rows] at at_
    obtain ⟨k, bit, position, stored⟩ := Compaction.compact_preimage _ _ _ at_
    subst position
    obtain ⟨actual, -, translated⟩ := old.instruction_at rowAt stored
    rw [oldLink] at translated
    refine ⟨rewriteBlock (place g.mod_atom.val) id actual, ?_⟩
    rw [params, resume_kept policy atSlot move view.term view.rows bit translated,
      CoreToFullSsa.instrExt_relocated move handlersOf nifsOf, translated, Option.map_some]
  · intro row b' read
    obtain ⟨b, rowAt⟩ := source_row read
    obtain ⟨row', rowRead, ⟨view⟩⟩ := matched_row policy atSlot paired (nonempty_of_code selected) rowAt
    have same : row' = b' := Option.some.inj (rowRead.symm.trans read)
    subst same
    obtain ⟨actual, -, translated⟩ := old.terminator_at rowAt
    rw [oldLink] at translated
    have next : ∀ r < g.blocks.val.length,
        blockPc g' base' r = blockPc g' base' row + row'.instrs.val.length + 1 ↔
          blockPc g base r = blockPc g base row + b.instrs.val.length + 1 := by
      intro r inside
      rw [CoreToFullSsa.blockPc_next_iff rowRead (by rw [CoreToFullSsa.ReferenceRelocation.length_eq move]; omega),
        CoreToFullSsa.blockPc_next_iff rowAt inside.le]
    have relocated := CoreToFullSsa.termBlockExt_relocated move old.entry.params.val b.term
      (blockPc g base row + b.instrs.val.length) (blockPc g' base' row + row'.instrs.val.length) next
    rw [translated, Option.map_some] at relocated
    exact ⟨_, by rw [params, view.term]; exact relocated⟩

private theorem source_of_target {α β : Type} {relation : α → β → Prop}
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

/-- The stripped program links. -/
theorem strip_reference_ext {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} (stripHandlers : ∀ e, handlerAt (strip policy f) e = handlerAt f e)
    (before : programExt p external funIndex = some source) :
    ∃ target, programExt normalized (PcLayout.exports place external) funIndex = some target := by
  apply CoreToFullSsa.programWith_of_members (member := CoreToFullSsa.extMember)
  intro m g' base' found
  obtain ⟨⟨g, base⟩, location, paired⟩ := source_of_target ((edit).located_functions m) found
  exact function_relocated_ext policy atSlot stripHandlers before location paired

/-- `strip_compact` for the full-form translation. -/
theorem strip_compact_ext {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} (stripHandlers : ∀ e, handlerAt (strip policy f) e = handlerAt f e)
    (before : programExt p external funIndex = some source)
    (after : programExt normalized (PcLayout.exports place external) funIndex = some target) :
    LowerRtReductionTrace.compact keepPc source = target :=
  strip_compact_with policy atSlot CoreToFullSsa.extMember_sized
    (member := CoreToFullSsa.extMember) before after
    (tables_ext policy atSlot before after)
    (fun read kept => relocated_read_ext policy atSlot stripHandlers before after read kept)
    (omitted_inside_with policy atSlot CoreToFullSsa.extMember_sized
      (member := CoreToFullSsa.extMember) before)

end Linked

/-- `compact_eq_of_layout` for the full-form translation: the two layout projections
link to the same compacted program. -/
theorem compactExt_eq_of_layout {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {p : ssa.SsaProgram} {slot : Usize} {f output : ssa.SsaFunction}
    (atSlot : p.functions.val[slot.val]? = some f)
    (layout : functionHeader output = functionHeader f ∧
      output.blocks.val.map policy.block = f.blocks.val.map policy.block)
    (handlersSource : ∀ e, handlerAt (strip policy f) e = handlerAt f e)
    (handlersTarget : ∀ e, handlerAt (strip policy output) e = handlerAt output e)
    {external : Exports} (outside : ExternalOutside external f.mod_atom.val)
    {source target : FullSsa.Program}
    (before : programExt p external funIndex = some source)
    (after : programExt (replaceFunction p slot output) external funIndex = some target) :
    LowerRtReductionTrace.compact
      ((stripEdit policy (replacement_at atSlot output)).keepPc
        (stripEdit policy (replacement_at atSlot output)).referenceBase) target =
    LowerRtReductionTrace.compact ((stripEdit policy atSlot).keepPc
      (stripEdit policy atSlot).referenceBase) source := by
  have updated := replacement_at atSlot output
  have moduleEq := congrArg ssa.SsaFunction.mod_atom layout.1
  change output.mod_atom = f.mod_atom at moduleEq
  have outsideTarget : ExternalOutside external output.mod_atom.val := by rwa [moduleEq]
  obtain ⟨sourceNormal, sourceRun⟩ := strip_reference_ext policy atSlot handlersSource before
  obtain ⟨targetNormal, targetRun⟩ := strip_reference_ext policy updated handlersTarget after
  have sourceCompact := strip_compact_ext policy atSlot handlersSource before sourceRun
  have targetCompact := strip_compact_ext policy updated handlersTarget after targetRun
  rw [fixed_externals policy atSlot outside] at sourceRun
  rw [fixed_externals policy updated outsideTarget, replace_twice, strip_of_layout policy layout] at targetRun
  have same := Option.some.inj (targetRun.symm.trans sourceRun)
  exact targetCompact.trans (same.trans sourceCompact.symm)

end BeamcProofs.Sim.SsaToMach.LowerRtReductionLink
