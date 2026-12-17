import BeamcProofs.Opt.FullPassSound.Licm.MotionLookup

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Extracted.CoreToFullSsa (blockPc blockPc_pos function program programLink)
open Gvn (instructionCount ReferenceFunctionCode ReferenceLinkRelocation)

private theorem roundLayout.locations {p q : ssa.SsaProgram} {fi : Usize}
    (edit : FunctionReplacement p q fi) (positions : List (U32 × U32))
    (sourceNonempty : edit.referenceBase <
      blockPc edit.original edit.referenceBase edit.original.blocks.val.length)
    (sameRows : edit.original.blocks.val.length ≤ edit.updated.blocks.val.length)
    {f g : ssa.SsaFunction} {base relocated : Nat}
    (paired : FunctionPlacement edit (f, base) (g, relocated)) (same : g = f)
    (row : Nat) (valid : row < f.blocks.val.length) :
    blockPc f relocated row = roundLayout edit positions f.mod_atom.val (blockPc f base row) := by
  have place : base ≤ blockPc f base row := by
    rw [reference_blockPc_add_base]
    omega
  have endAt : blockPc f base row < blockPc f base f.blocks.val.length := by
    obtain ⟨_, read⟩ := show ∃ block, f.blocks.val[row]? = some block from ⟨_, List.getElem?_eq_getElem valid⟩
    rw [RowCompaction.blockPc_rowOffset, RowCompaction.blockPc_rowOffset]
    have before := offset_in_rows read (col := 0) (Nat.zero_le _)
    omega
  by_cases elsewhere : f.mod_atom.val ≠ edit.original.mod_atom.val ∨ base ≠ edit.referenceBase
  · have moved := roundLayout.unchanged edit positions sourceNonempty paired elsewhere place endAt
    rw [moved, reference_blockPc_add_base f relocated row, reference_blockPc_add_base f base row,
      Nat.add_sub_cancel_left]
  · have startedAndModule : f.mod_atom.val = edit.original.mod_atom.val ∧ base = edit.referenceBase := by
      simpa only [not_or, ne_eq, not_not] using elsewhere
    obtain ⟨inModule, atBase⟩ := startedAndModule
    cases paired with
    | otherModule different => exact False.elim (different inModule)
    | before hasSpace =>
      exact False.elim (Nat.not_lt_of_ge (hasSpace.trans_eq atBase.symm) (place.trans_lt endAt))
    | after _ later => exact False.elim (Nat.not_lt_of_ge (later.trans_eq atBase) sourceNonempty)
    | selected =>
      have found : edit.original.blocks.val[row]? = some edit.original.blocks.val[row] :=
        List.getElem?_eq_getElem valid
      have moved := roundLayout.column edit positions found (valid.trans_le sameRows)
        (col := 0) (Nat.zero_le _)
      simpa only [Nat.add_zero, retainedColumn, Compaction.position, same] using moved.symm

private theorem code_cast_fields {source : Program} {f g : ssa.SsaFunction} {base : Nat}
    (same : f = g) (code : ReferenceFunctionCode source f base) :
    let transported : ReferenceFunctionCode source g base := same ▸ code
    transported.resolve = code.resolve ∧ transported.link = code.link := by
  subst g
  exact ⟨rfl, rfl⟩

/-- The paired functions are the selected blocks of the two real reference
modules. Their ABI parameters and linker lookups agree under the round layout. -/
structure LinkedHoistRound {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts}
    (round : HoistRound fi p q fx fx') (source target : Program) (external : Exports) where
  edit : FunctionReplacement p q fi
  source_eq : edit.original = round.source
  result_eq : edit.updated = round.result
  original : ReferenceFunctionCode source round.source edit.referenceBase
  updated : ReferenceFunctionCode target round.result edit.referenceBase
  originalResolve : original.resolve = fun _ => none
  updatedResolve : updated.resolve = fun _ => none
  originalLink : original.link = programLink (funIndex := none) p
  updatedLink : updated.link = programLink (funIndex := none) q
  entryParams : updated.entry.params = original.entry.params
  relocates : edit.RelocatesEntries (roundLayout edit round.candidates.val)
  linkCode : ReferenceLinkRelocation (roundLayout edit round.candidates.val)
    round.source round.result original.link updated.link
  lowerSource : program (funIndex := none) p external = some source
  lowerTarget : program (funIndex := none) q ((roundLayout edit round.candidates.val).exports external) = some target

/-- The actual round output compiles in the reference bridge with each
module's exports and closure code pointers relocated by the production rows. -/
theorem HoistRound.reference_lowering {p q : ssa.SsaProgram} {fi : Usize}
    {fx fx' : opt.facts.Facts} (round : HoistRound fi p q fx fx')
    {source : Program} {external : Exports} (before : program (funIndex := none) p external = some source)
    (checked : ssa.verify.verify_code round.source = ok 0#u8)
    (instructionsFit : instructionCount round.source.blocks.val < 2 ^ 32)
    (blocksFit : round.source.blocks.val.length < 2 ^ 32) :
    ∃ target : Program, Nonempty (LinkedHoistRound round source target external) := by
  obtain ⟨edit, orig, updated⟩ := round.replacement
  obtain ⟨sourceCode, resolve, link⟩ := Gvn.linked_reference_function_at before
    (List.mem_of_getElem? edit.sourceAt) edit.selected_locations.1
  let code : ReferenceFunctionCode source round.source edit.referenceBase := orig ▸ sourceCode
  have aligned := code_cast_fields orig sourceCode
  have resolves : code.resolve = fun _ => none := aligned.1.trans resolve
  have linked : code.link = programLink (funIndex := none) p := aligned.2.trans link
  let layout := roundLayout edit round.candidates.val
  have supported := reference_term_supported code
  have cols : ∀ row ∈ round.source.blocks.val, row.instrs.val.length ≤ 2 ^ 32 := fun _ found =>
    ((Gvn.block_instruction_width found).trans_lt instructionsFit).le
  have nonempty : 0 < edit.original.blocks.val.length := by
    have entryRead := sourceCode.entryRead
    rw [List.head?_eq_getElem?] at entryRead
    exact (List.getElem?_eq_some_iff.mp entryRead).1
  have beginEnd := blockPc_pos (f := edit.original) (base := edit.referenceBase) nonempty (Nat.le_refl _)
  have entries : edit.RelocatesEntries layout := motionLayout_entries _ _ beginEnd
  have counts := round.capture_counts supported blocksFit cols
  have closures : (programLink (funIndex := none) q).funs = layout.closures (programLink (funIndex := none) p).funs :=
    reference_closures_of_preserved_counts layout (fun _ _ found => edit.paired_functions found)
      (fun _ found => edit.no_function_lookup found) (edit.linked_entry entries)
      (fun _ _ _ _ _ => by rw [counts])
  have relocated : ReferenceLinkRelocation layout round.source round.result code.link (programLink (funIndex := none) q) := by
    rw [linked, ← orig, ← updated]
    exact ⟨edit.header.modAtom, edit.linked_callee entries, edit.linked_export_ids,
      by rw [closures]; exact layout.closure_signatures _, edit.linked_literals, by first | rfl | (exact moved.funIndex) | (exact relocation.funIndex)⟩
  have editedCode := round.reference_function_lowering code relocated resolves checked instructionsFit blocksFit
  rw [← updated] at editedCode
  obtain ⟨motion, _, _⟩ := round.motion_shape supported blocksFit cols
  have enoughRows : edit.original.blocks.val.length ≤ edit.updated.blocks.val.length := by
    rw [orig, updated, motion.widths]
    obtain ⟨_, _, reused | appended⟩ := round.prepared_shape supported
    · rw [reused.1]
    · obtain ⟨prep⟩ := appended
      rw [prep.blocks]
      omega
  obtain ⟨target, lowered⟩ := Gvn.reference_program_after_replacement edit entries
    (fun placed => roundLayout.locations edit _ beginEnd enoughRows placed rfl) before closures editedCode
  have stored : edit.updated ∈ q.functions.val := by
    apply List.mem_of_getElem? (i := fi.val)
    simp only [edit.output, alloc.vec.Vec.set_val_eq,
      List.getElem?_set_self (List.getElem?_eq_some_iff.mp edit.sourceAt).1]
  obtain ⟨targetCode, newResolve, newLink⟩ :=
    Gvn.linked_reference_function_at lowered stored edit.selected_locations.2
  let next : ReferenceFunctionCode target round.result edit.referenceBase := updated ▸ targetCode
  have nextFields := code_cast_fields updated targetCode
  have nextResolve : next.resolve = fun _ => none := nextFields.1.trans newResolve
  have nextLink : next.link = programLink (funIndex := none) q := nextFields.2.trans newLink
  have params : next.entry.params = code.entry.params := by
    have entry := code.entryRead
    rw [List.head?_eq_getElem?] at entry
    obtain ⟨_, _, rows⟩ := round.retained_rows supported blocksFit cols
    obtain ⟨first, found, params, _, _⟩ := rows 0 code.entry entry
    have newEntry := next.entryRead
    rw [List.head?_eq_getElem?] at newEntry
    have same := Option.some.inj (newEntry.symm.trans found)
    rw [same]
    exact params
  exact ⟨target, ⟨edit, orig, updated, code, next, resolves, nextResolve, linked, nextLink, params,
    entries, by rwa [nextLink], before, lowered⟩⟩

end BeamcProofs.Opt.FullPassSound.Licm
