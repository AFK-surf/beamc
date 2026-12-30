import BeamcProofs.Opt.Extracted.SinkCode
import BeamcProofs.Opt.Extracted.CoreToFullSsaCaptureKeys
/-
  Every sweep of a production sink run lowers wherever its input lowers.

  A sweep only regroups the instructions of a function: it keeps every
  instruction, and the moved ones are boxes, never closures. So it fills as
  many PCs as its input, every function keeps its entry, the linker tables
  relate by the identity, and each output instruction and terminator lowers
  as the input's, with its block starts moved.
-/

namespace BeamcProofs.Opt.Extracted.SinkLayout

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc)
open BeamcProofs.Opt.Extracted.TcoConcrete (instrMakeFun blockMakeFuns)

theorem compact_mem {α : Type} {keep : Nat → Bool} {xs : List α} {x : α}
    (member : x ∈ Compaction.compact keep xs) : x ∈ xs := by
  induction xs generalizing keep with
  | nil => cases member
  | cons head tail ih =>
    simp only [Compaction.compact] at member
    split at member
    · rcases List.mem_cons.mp member with rfl | later
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih later)
    · exact List.mem_cons_of_mem _ (ih member)

theorem blockPc_end_total (f : ssa.SsaFunction) (base : Nat) :
    blockPc f base f.blocks.val.length = base + rowTotal f.blocks.val + f.blocks.val.length := by
  unfold blockPc rowTotal
  rw [List.take_length]
  generalize f.blocks.val = blocks
  induction blocks generalizing base with
  | nil => simp
  | cons block rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.length_cons]
    rw [ih]
    omega

theorem Movable.not_closure {instr : ssa.SsaInstr} {dst : ssa.ValId} (movable : Movable instr dst) :
    instrMakeFun instr = none := by
  cases movable <;> rfl

section Sweep

variable {before after : ssa.SsaFunction} {moves : U32} (sweep : Sweep before after moves)
include sweep

theorem Sweep.width (base : Nat) :
    blockPc after base after.blocks.val.length = blockPc before base before.blocks.val.length := by
  rw [blockPc_end_total, blockPc_end_total, sweep.total, sweep.sameRows.length]

/-- Every output instruction is an input instruction. -/
theorem Sweep.instr_origin {row : ssa.SsaBlock} (rowMem : row ∈ after.blocks.val) {x : ssa.SsaInstr}
    (member : x ∈ row.instrs.val) : ∃ blk ∈ before.blocks.val, x ∈ blk.instrs.val := by
  obtain ⟨j, atRow⟩ := List.getElem?_of_mem rowMem
  have inside : j < before.blocks.val.length := by
    rw [← sweep.sameRows.length]; exact (List.getElem?_eq_some_iff.mp atRow).1
  obtain ⟨old, oldAt⟩ : ∃ old, before.blocks.val[j]? = some old := ⟨_, List.getElem?_eq_getElem inside⟩
  obtain ⟨keep, prefixRow, installed, queuedAt, installedAt, _, contents, _⟩ := sweep.rows oldAt
  cases Option.some.inj (atRow.symm.trans installedAt)
  rw [contents] at member
  rcases List.mem_append.mp member with queued | kept
  · obtain ⟨index, atIndex⟩ := List.getElem?_of_mem queued
    obtain ⟨sourceBlock, original, _, originalAt, _, ⟨origin⟩⟩ := sweep.inserted_origin queuedAt atIndex
    exact ⟨original, List.mem_of_getElem? originalAt, List.mem_of_getElem? origin.instruction⟩
  · exact ⟨old, List.mem_of_getElem? oldAt, compact_mem kept⟩

theorem Sweep.makeFuns (k v : Nat) :
    (k, v) ∈ after.blocks.val.flatMap blockMakeFuns ↔ (k, v) ∈ before.blocks.val.flatMap blockMakeFuns := by
  simp only [List.mem_flatMap, blockMakeFuns, List.mem_filterMap]
  constructor
  · rintro ⟨row, rowMem, x, xMem, made⟩
    obtain ⟨blk, blkMem, xMem'⟩ := sweep.instr_origin rowMem xMem
    exact ⟨blk, blkMem, x, xMem', made⟩
  · rintro ⟨blk, blkMem, x, xMem, made⟩
    obtain ⟨j, oldAt⟩ := List.getElem?_of_mem blkMem
    obtain ⟨i, atI⟩ := List.getElem?_of_mem xMem
    obtain ⟨keep, prefixRow, installed, _, installedAt, _, contents, movable⟩ := sweep.rows oldAt
    have iInside := (List.getElem?_eq_some_iff.mp atI).1
    have kept : keep i = true := by
      by_contra dropped
      obtain ⟨dst, isMovable⟩ := movable i iInside (by simpa using dropped)
      have same : blk.instrs.val[i] = x := (List.getElem?_eq_some_iff.mp atI).2
      rw [same] at isMovable
      rw [isMovable.not_closure] at made
      cases made
    refine ⟨installed, List.mem_of_getElem? installedAt, x, ?_, made⟩
    rw [contents]
    apply List.mem_append_right
    exact List.mem_of_getElem? ((Compaction.compact_lookup keep _ i kept).trans atI)

end Sweep

section Program

variable {input : ssa.SsaProgram} {fi : Usize} {g g' : ssa.SsaFunction} {moves : U32}

/-- The program with a function replaced by a sweep output. -/
abbrev sweptProgram (input : ssa.SsaProgram) (fi : Usize) (g' : ssa.SsaFunction) : ssa.SsaProgram :=
  { input with functions := input.functions.set fi g' }

def sweepReplacement (sourceAt : input.functions.val[fi.val]? = some g) (sweep : Sweep g g' moves) :
    FunctionReplacement input (sweptProgram input fi g') fi where
  original := g
  updated := g'
  sourceAt := sourceAt
  output := rfl
  header := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [sweep.metadata])

theorem sweep_relocates (sourceAt : input.functions.val[fi.val]? = some g) (sweep : Sweep g g' moves) :
    (sweepReplacement sourceAt sweep).RelocatesEntries (fun _ => id) := by
  intro source target paired
  cases paired with
  | otherModule => rfl
  | before => rfl
  | selected => rfl
  | @after h base _ later =>
    have same := sweep.width (sweepReplacement sourceAt sweep).referenceBase
    change blockPc g _ g.blocks.val.length ≤ base at later
    show blockPc g' _ g'.blocks.val.length + (base - blockPc g _ g.blocks.val.length) = base
    rw [same]
    omega

theorem sweep_closures (sourceAt : input.functions.val[fi.val]? = some g) (sweep : Sweep g g' moves)
    {external : Exports} {source : Program} (lowered : CoreToFullSsa.program (funIndex := none) input external = some source) :
    (CoreToFullSsa.programLink (funIndex := none) (sweptProgram input fi g')).funs =
      PcLayout.closures (fun _ => id) (CoreToFullSsa.programLink (funIndex := none) input).funs := by
  let run := sweepReplacement sourceAt sweep
  apply reference_closures_of_preserved_counts (fun _ => id) (fun _ _ found => run.paired_functions found)
    (fun _ absent => run.no_function_lookup absent)
    (run.linked_entry (sweep_relocates sourceAt sweep))
  intro index _ _ _ _
  exact CoreToFullSsa.captureCounts_set_lookup_eq_of_keys run.sourceAt run.output lowered
    (fun k v member => (sweep.makeFuns k v).mp member)
    (fun k v member => .inl ⟨v, (sweep.makeFuns k v).mpr member⟩) index

/-- The linker tables of the input and the output of a sweep relate by the
identity. -/
theorem sweep_link_relocation (sourceAt : input.functions.val[fi.val]? = some g) (sweep : Sweep g g' moves)
    {external : Exports} {source : Program} (lowered : CoreToFullSsa.program (funIndex := none) input external = some source) :
    ReferenceLinkRelocation (fun _ => id) g g' (CoreToFullSsa.programLink (funIndex := none) input)
      (CoreToFullSsa.programLink (funIndex := none) (sweptProgram input fi g')) := by
  let run := sweepReplacement sourceAt sweep
  have relocates := sweep_relocates sourceAt sweep
  refine ⟨run.header.modAtom, run.linked_callee relocates, run.linked_export_ids, ?_, run.linked_literals, by first | rfl | (exact moved.funIndex) | (exact relocation.funIndex)⟩
  rw [sweep_closures sourceAt sweep lowered]
  exact PcLayout.closure_signatures _ _

/-- A sweep output lowers wherever its input lowers. -/
theorem sweep_function_lowering (sweep : Sweep g g' moves) {source : Program} {base : Nat}
    (code : ReferenceFunctionCode source g base) (resolve : code.resolve = fun _ => none)
    {newLink : CoreToFullSsa.Link} (moved : ReferenceLinkRelocation (fun _ => id) g g' code.link newLink) :
    ∃ body, CoreToFullSsa.function g' base (fun _ => none) newLink = some body := by
  have same := sweep.sameRows
  have first := code.entryRead
  rw [List.head?_eq_getElem?] at first
  have params := same.params 0
  rw [first] at params
  obtain ⟨entry', entryAt⟩ : ∃ entry', g'.blocks.val[0]? = some entry' := by
    cases atZero : g'.blocks.val[0]? with
    | none => rw [atZero] at params; cases params
    | some e => exact ⟨e, rfl⟩
  rw [entryAt] at params
  have entryParams : entry'.params = code.entry.params := Option.some.inj params
  refine reference_function_success (entry := entry') (by rw [List.head?_eq_getElem?]; exact entryAt) ?_ ?_
  · intro row rowMem x xMem
    rw [entryParams, same.instruction moved]
    obtain ⟨blk, blkMem, xMem'⟩ := sweep.instr_origin rowMem xMem
    obtain ⟨c, atC⟩ := List.getElem?_of_mem blkMem
    obtain ⟨k, atK⟩ := List.getElem?_of_mem xMem'
    obtain ⟨_, _, lowered⟩ := code.instruction_at atC atK
    rw [lowered]
    exact ⟨_, rfl⟩
  · intro row rowMem
    rw [entryParams, same.terminator moved]
    obtain ⟨r, atRow⟩ := List.getElem?_of_mem rowMem
    have terms := same.terms r
    rw [atRow] at terms
    cases atA : g.blocks.val[r]? with
    | none => rw [atA] at terms; cases terms
    | some blk =>
      rw [atA] at terms
      have sameTerm : row.term = blk.term := Option.some.inj terms
      obtain ⟨_, _, lowered⟩ := code.terminator_at atA
      rw [resolve] at lowered
      rw [sameTerm, lowered]
      exact ⟨_, rfl⟩

/-- **A sweep lowers.** The program with a sweep output in place lowers
wherever the program with its input lowers, with the same external
resolver. -/
theorem sweep_program_lowering (sourceAt : input.functions.val[fi.val]? = some g) (sweep : Sweep g g' moves)
    {external : Exports} {source : Program} (lowered : CoreToFullSsa.program (funIndex := none) input external = some source) :
    ∃ target, CoreToFullSsa.program (funIndex := none) (sweptProgram input fi g') external = some target := by
  let run := sweepReplacement sourceAt sweep
  have relocates := sweep_relocates sourceAt sweep
  obtain ⟨code, resolve, link⟩ := linked_reference_function_at lowered (List.mem_of_getElem? sourceAt)
    run.selected_locations.1
  have moved := sweep_link_relocation sourceAt sweep lowered
  obtain ⟨body, loweredOut⟩ := sweep_function_lowering sweep code resolve (link ▸ moved)
  obtain ⟨target, after⟩ := reference_program_after_replacement run relocates
    (fun {_ _ _} paired _ _ => by cases relocates _ _ paired; rfl) lowered
    (sweep_closures sourceAt sweep lowered) ⟨body, loweredOut⟩
  have identity : PcLayout.exports (fun _ => id) external = external := by
    funext m n a
    unfold PcLayout.exports
    cases external m n a <;> rfl
  rw [identity] at after
  exact ⟨target, after⟩

theorem swept_at (sourceAt : input.functions.val[fi.val]? = some g) (g' : ssa.SsaFunction) :
    (sweptProgram input fi g').functions.val[fi.val]? = some g' := by
  have inside := (List.getElem?_eq_some_iff.mp sourceAt).1
  simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set_self inside]

theorem swept_twice (g' g'' : ssa.SsaFunction) :
    sweptProgram (sweptProgram input fi g') fi g'' = sweptProgram input fi g'' := by
  change { input with functions := (input.functions.set fi g').set fi g'' } = _
  congr 1
  apply alloc.vec.Vec.ext
  simp only [alloc.vec.Vec.set_val_eq, List.set_set]

theorem swept_self (sourceAt : input.functions.val[fi.val]? = some g) : sweptProgram input fi g = input := by
  have kept : input.functions.set fi g = input.functions := by
    apply alloc.vec.Vec.ext
    rw [alloc.vec.Vec.set_val_eq]
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_set]
    split
    · rename_i at_
      subst at_
      rw [if_pos (List.getElem?_eq_some_iff.mp sourceAt).1, sourceAt]
    · rfl
  change { input with functions := input.functions.set fi g } = input
  rw [kept]

/-- **A production sink run lowers.** Every function of a lowered program
can be replaced by its `sink_boxes` output, and the program still lowers. -/
theorem sink_boxes_lowering {out : ssa.SsaFunction} (run : opt.sink.sink_boxes g = ok (moves, out))
    (sourceAt : input.functions.val[fi.val]? = some g) {external : Exports} {source : Program}
    (lowered : CoreToFullSsa.program (funIndex := none) input external = some source) :
    ∃ target, CoreToFullSsa.program (funIndex := none) (sweptProgram input fi out) external = some target := by
  have history := sweeps run
  clear run
  induction history with
  | initial => exact ⟨source, by rw [swept_self sourceAt]; exact lowered⟩
  | @next middle after _ _ _ _ sweep _ ih =>
    obtain ⟨target, middleLowered⟩ := ih
    obtain ⟨target', afterLowered⟩ := sweep_program_lowering (swept_at sourceAt middle) sweep middleLowered
    rw [swept_twice] at afterLowered
    exact ⟨target', afterLowered⟩

end Program

end BeamcProofs.Opt.Extracted.SinkLayout
