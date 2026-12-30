import BeamcProofs.Opt.FullPassSound.Licm.Addresses
import BeamcProofs.Opt.FullPassSound.Licm.Captures
import BeamcProofs.Opt.FullPassSound.Licm.Destinations
import BeamcProofs.Opt.FullPassSound.Licm.LoweringInputs
import BeamcProofs.Opt.FullPassSound.Licm.LowerOperations

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Gvn (ReferenceFunctionCode ReferenceLinkRelocation instructionCount referenceTypeReads)
open Extracted.CoreToFullSsa (Link instr term edge blockPc)

private theorem cast_block {index : Usize} (fits : index.val < 2 ^ 32) :
    (UScalar.cast .U32 index).val = index.val := by
  rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, Nat.mod_eq_of_lt fits]

private def KeepsTypePrefix (f g : ssa.SsaFunction) : Prop :=
  ∀ i < f.val_types.val.length, g.val_types.val[i]? = f.val_types.val[i]?

private theorem source_instruction_maps {f g : ssa.SsaFunction} {base newBase : Nat}
    {layout : PcLayout} {link newLink : Link}
    (moved : ReferenceLinkRelocation layout f g link newLink) {entry : List ssa.ValId}
    {source : Program} (code : ReferenceFunctionCode source f base)
    (args : entry = code.entry.params.val) (oldLink : code.link = link)
    (checked : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (types : KeepsTypePrefix f g) {move : ssa.BlockId → ssa.BlockId}
    (arity : KeepsEdgeArity f g move)
    {atRow atOpcode : Nat} {row : ssa.SsaBlock} {opcode : ssa.SsaInstr}
    (rowFound : f.blocks.val[atRow]? = some row) (opFound : row.instrs.val[atOpcode]? = some opcode) :
    ∃ result, instr g newBase entry (Gvn.mapInstructionExits move opcode) newLink = some result := by
  obtain ⟨compiled, _, old⟩ := code.instruction_at rowFound opFound
  rw [oldLink, ← args] at old
  have bounded := verified_destination_bounds checked fits (List.mem_of_getElem? rowFound)
    (List.mem_of_getElem? opFound)
  exact ⟨_, lower_motion_instruction moved arity (fun id read =>
    types _ (reference_type_reads_fit bounded old id read)) old⟩

private theorem source_terminator_maps {f g : ssa.SsaFunction} {base newBase : Nat}
    {layout : PcLayout} {link newLink : Link}
    (moved : ReferenceLinkRelocation layout f g link newLink) {entry : List ssa.ValId}
    {source : Program} (code : ReferenceFunctionCode source f base)
    (args : entry = code.entry.params.val) (oldLink : code.link = link)
    (resolved : code.resolve = fun _ => none) {move : ssa.BlockId → ssa.BlockId}
    (arity : KeepsEdgeArity f g move) {i : Nat} {row : ssa.SsaBlock}
    (rowFound : f.blocks.val[i]? = some row) :
    ∃ result, term g newBase entry (fun _ => none) (mapNormalExits move row.term) newLink = some result := by
  obtain ⟨actual, _, old⟩ := code.terminator_at rowFound
  rw [oldLink, resolved, ← args] at old
  exact lower_motion_terminator moved arity old

private theorem member_in_kept_source (positions : List (U32 × U32)) (row : Nat)
    {items : List ssa.SsaInstr} {opcode : ssa.SsaInstr}
    (kept : opcode ∈ keepInstructions positions row items) : ∃ col : Nat, items[col]? = some opcode := by
  obtain ⟨col, atCol⟩ := List.getElem?_of_mem kept
  rw [keepInstructions_compaction] at atCol
  obtain ⟨old, _, _, oldAt⟩ := Compaction.compact_preimage _ _ col atCol
  exact ⟨old, oldAt⟩

private theorem inserted_origin {f : ssa.SsaFunction} {positions : List (U32 × U32)}
    {instructions : List ssa.SsaInstr} (read : positions.mapM (instructionAt f) = some instructions)
    {opcode : ssa.SsaInstr} (included : opcode ∈ instructions) :
    ∃ (row col : Nat) (block : ssa.SsaBlock), f.blocks.val[row]? = some block ∧ block.instrs.val[col]? = some opcode := by
  have aligned := List.mapM_eq_some_iff_forall₂.mp read
  suffices locate : ∀ sites commands, List.Forall₂ (fun site opcode =>
      instructionAt f site = some opcode) sites commands →
      opcode ∈ commands → ∃ (row col : Nat) (block : ssa.SsaBlock),
        f.blocks.val[row]? = some block ∧ block.instrs.val[col]? = some opcode by
    exact locate _ _ aligned included
  intro sites commands haveAll
  induction haveAll with
  | nil => simp
  | @cons coord command rest tail found _ ih =>
    intro present
    rcases List.mem_cons.mp present with rfl | later
    · unfold instructionAt at found
      cases atRow : f.blocks.val[coord.1.val]? with
      | none => rw [atRow] at found; cases found
      | some block =>
        rw [atRow, Option.bind_some] at found
        exact ⟨coord.1.val, coord.2.val, block, atRow, found⟩
    · exact ih later

private theorem original_row_in_prefix {source result : ssa.SsaFunction}
    {positions : CandidatePositions} {ph : Usize}
    (motion : MotionShape source result positions ph) {i : Nat} {row : ssa.SsaBlock}
    (atTarget : result.blocks.val[i]? = some row) :
    ∃ original, source.blocks.val[i]? = some original ∧
      row.params = original.params ∧ row.term = original.term ∧
      row.instrs.val = keepInstructions positions.val i original.instrs.val ++
        if i = ph.val then motion.inserted else [] := by
  have inside := motion.widths ▸ (List.getElem?_eq_some_iff.mp atTarget).1
  let original := source.blocks.val[i]
  have found : source.blocks.val[i]? = some original := List.getElem?_eq_getElem inside
  obtain ⟨actual, observed, _, fields⟩ := motion.rows i original found
  have equal := Option.some.inj (atTarget.symm.trans observed)
  exact ⟨original, found, equal.symm ▸ fields⟩

private theorem unchanged_arity {source result : ssa.SsaFunction}
    {positions : CandidatePositions} {ph : Usize}
    (motion : MotionShape source result positions ph) : KeepsEdgeArity source result id := by
  intro dest row found
  obtain ⟨next, after, same⟩ := motion.target_reference_parameters found
  exact ⟨next, after, congrArg (fun params : alloc.vec.Vec ssa.ValId => params.val.length) same⟩

private theorem append_arity {source prepared result : ssa.SsaFunction}
    {positions : CandidatePositions} {header ph : Usize} {outside : List U32}
    (prep : PreparedAppend source prepared header ph outside)
    (motion : MotionShape prepared result positions ph) : KeepsEdgeArity source result id := by
  intro dest row found
  obtain ⟨original, seen, same⟩ := prep.original_target found
  obtain ⟨next, after, params⟩ := motion.target_reference_parameters seen
  exact ⟨next, after, by rw [params, same]⟩

private theorem preserves_entry {source prepared result : ssa.SsaFunction}
    {positions : CandidatePositions} {header ph : Usize} {outside : List U32} {entry : ssa.SsaBlock}
    (before : source.blocks.val.head? = some entry)
    (prep : PreparedAppend source prepared header ph outside)
    (motion : MotionShape prepared result positions ph) :
    ∃ new, result.blocks.val.head? = some new ∧ new.params = entry.params := by
  rw [List.head?_eq_getElem?] at before
  obtain ⟨original, read, same⟩ := prep.original_target (id := 0#u32) before
  obtain ⟨next, found, final⟩ := motion.target_reference_parameters (id := 0#u32) read
  exact ⟨next, by rwa [List.head?_eq_getElem?], final.trans same⟩

private theorem appended_jump_lowers {source prepared result : ssa.SsaFunction}
    {positions : CandidatePositions} {header ph : Usize} {outside : List U32}
    (prep : PreparedAppend source prepared header ph outside)
    (motion : MotionShape prepared result positions ph)
    (fits : source.blocks.val.length < 2 ^ 32)
    (base : Nat) (entry : List ssa.ValId) (link : Link) :
    ∃ outcome, term result base entry (fun _ => none) (emptyPreheader ph header prep.fresh).term link =
      some outcome := by
  have headerFits := (List.getElem?_eq_some_iff.mp prep.headerAt).1.trans fits
  let dest : ssa.BlockId := UScalar.cast .U32 header
  have found : source.blocks.val[dest.val]? = some prep.originalHeader := by
    rw [show dest.val = header.val from cast_block headerFits]
    exact prep.headerAt
  obtain ⟨row, located, arity⟩ := append_arity prep motion dest prep.originalHeader found
  change ∃ outcome, term result base entry (fun _ => none) (.Jump dest prep.fresh) link = some outcome
  have width : row.params.val.length = prep.fresh.val.length := arity.trans prep.slots.width.symm
  have travel := reference_edge_at (base := base) (entry := entry) located width
  simp only [id_eq] at travel
  simp only [term, travel]
  exact ⟨_, rfl⟩

private theorem prepared_block_sources {source prepared result : ssa.SsaFunction}
    {positions : CandidatePositions} {header ph : Usize} {outside : List U32}
    (prep : PreparedAppend source prepared header ph outside)
    (motion : MotionShape prepared result positions ph)
    (fits : source.blocks.val.length < 2 ^ 32)
    {i : Nat} {row : ssa.SsaBlock} (found : prepared.blocks.val[i]? = some row) :
    (∃ original move, source.blocks.val[i]? = some original ∧ KeepsEdgeArity source result move ∧
      row.instrs.val = original.instrs.val.map (Gvn.mapInstructionExits move) ∧
      row.term = mapNormalExits move original.term) ∨ row = emptyPreheader ph header prep.fresh := by
  cases oldAt : source.blocks.val[i]? with
  | none =>
    have after := List.getElem?_eq_none_iff.mp oldAt
    have inside := (List.getElem?_eq_some_iff.mp found).1
    rw [prep.blocks] at inside
    have atPh : i = ph.val := by rw [prep.preheaderIndex]; omega
    rw [atPh] at found
    exact .inr (Option.some.inj (found.symm.trans prep.newRow))
  | some original =>
    have fromScan := prep.rows i original oldAt
    split at fromScan
    · obtain ⟨changed, after, rewritten⟩ := fromScan
      have each := Option.some.inj (found.symm.trans after)
      subst changed
      let redirect := replaceDestination (UScalar.cast .U32 header) (UScalar.cast .U32 ph)
      refine .inl ⟨original, redirect, rfl, ?_, ?_, ?_⟩
      · intro dest block atDest
        exact motion.target_after_redirect prep fits atDest
      · have same : retargetInstruction (UScalar.cast .U32 header) (UScalar.cast .U32 ph) =
            Gvn.mapInstructionExits redirect := funext fun opcode => (instructions_redirect _ _ opcode).symm
        rw [rewritten.instructions, same]
      · rw [rewritten.term, normal_exits_redirect]
    · have same := Option.some.inj (found.symm.trans fromScan)
      subst row
      exact .inl ⟨original, id, rfl, append_arity prep motion, by
        rw [show Gvn.mapInstructionExits id = id from funext instructions_id, List.map_id], (normal_exits_id _).symm⟩

private theorem compile_reused {f g : ssa.SsaFunction} {base : Nat}
    {source : Program} (code : ReferenceFunctionCode source f base)
    {layout : PcLayout} {newLink : Link}
    (moved : ReferenceLinkRelocation layout f g code.link newLink)
    (resolve : code.resolve = fun _ => none)
    {positions : CandidatePositions} {ph : Usize}
    (motion : MotionShape f g positions ph) (types : KeepsTypePrefix f g)
    (checked : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32) :
    ∃ body, Extracted.CoreToFullSsa.function g base (fun _ => none) newLink = some body := by
  have entryAt := code.entryRead
  rw [List.head?_eq_getElem?] at entryAt
  obtain ⟨entry, found, sameParams⟩ := motion.target_reference_parameters (id := 0#u32) entryAt
  have head : g.blocks.val.head? = some entry := by rwa [List.head?_eq_getElem?]
  have args := congrArg (fun params : alloc.vec.Vec ssa.ValId => params.val) sameParams
  have arity := unchanged_arity motion
  apply Gvn.reference_function_success head
  · intro row rowMember opcode instruction
    obtain ⟨i, atRow⟩ := List.getElem?_of_mem rowMember
    obtain ⟨old, before, _, _, contents⟩ := original_row_in_prefix motion atRow
    rw [contents, List.mem_append] at instruction
    have position : ∃ (r c : Nat) (block : ssa.SsaBlock), f.blocks.val[r]? = some block ∧ block.instrs.val[c]? = some opcode := by
      rcases instruction with retained | added
      · obtain ⟨col, atCol⟩ := member_in_kept_source _ i retained
        exact ⟨i, col, old, before, atCol⟩
      · split at added
        · exact inserted_origin motion.fromSource added
        · cases added
    obtain ⟨_, _, _, oldRow, oldOpcode⟩ := position
    simpa only [instructions_id] using
      source_instruction_maps (newBase := base) moved code args rfl checked fits types arity oldRow oldOpcode
  · intro row rowMember
    obtain ⟨_, atRow⟩ := List.getElem?_of_mem rowMember
    obtain ⟨old, before, _, sameTerm, _⟩ := original_row_in_prefix motion atRow
    rw [sameTerm]
    simpa only [normal_exits_id] using
      source_terminator_maps (newBase := base) moved code args rfl resolve arity before

private theorem compile_appended {f prep g : ssa.SsaFunction} {base : Nat}
    {source : Program} (code : ReferenceFunctionCode source f base)
    {layout : PcLayout} {newLink : Link}
    (moved : ReferenceLinkRelocation layout f g code.link newLink)
    (resolve : code.resolve = fun _ => none)
    {positions : CandidatePositions} {header ph : Usize} {outside : List U32}
    (preparation : PreparedAppend f prep header ph outside) (motion : MotionShape prep g positions ph)
    (fromSource : positions.val.mapM (instructionAt f) = some motion.inserted) (types : KeepsTypePrefix f g)
    (blocksFit : f.blocks.val.length < 2 ^ 32)
    (checked : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32) :
    ∃ body, Extracted.CoreToFullSsa.function g base (fun _ => none) newLink = some body := by
  obtain ⟨entry, head, params⟩ := preserves_entry code.entryRead preparation motion
  have args := congrArg (fun params : alloc.vec.Vec ssa.ValId => params.val) params
  apply Gvn.reference_function_success head
  · intro row rowMember opcode member
    obtain ⟨i, atRow⟩ := List.getElem?_of_mem rowMember
    obtain ⟨middle, readMid, _, _, contents⟩ := original_row_in_prefix motion atRow
    rw [contents, List.mem_append] at member
    rcases member with retained | added
    · obtain ⟨col, read⟩ := member_in_kept_source _ i retained
      rcases prepared_block_sources preparation motion blocksFit readMid with old | new
      · obtain ⟨before, move, atOld, arity, opcodes, _⟩ := old
        rw [opcodes, List.getElem?_map] at read
        cases originalAt : before.instrs.val[col]? with
        | none => simp [originalAt] at read
        | some oldOpcode =>
          rw [originalAt, Option.map_some, Option.some.injEq] at read
          rw [← read]
          exact source_instruction_maps moved code args rfl checked fits types arity atOld originalAt
      · subst middle
        have noInstruction : (emptyPreheader ph header preparation.fresh).instrs.val[col]? = none := by
          simp [emptyPreheader]
        rw [noInstruction] at read
        cases read
    · split at added
      · obtain ⟨_, _, _, oldRow, oldOpcode⟩ := inserted_origin fromSource added
        simpa only [instructions_id] using source_instruction_maps (newBase := base)
          moved code args rfl checked fits types (append_arity preparation motion) oldRow oldOpcode
      · cases added
  · intro row rowMember
    obtain ⟨i, atRow⟩ := List.getElem?_of_mem rowMember
    obtain ⟨middle, readMid, _, sameTerm, _⟩ := original_row_in_prefix motion atRow
    rw [sameTerm]
    rcases prepared_block_sources preparation motion blocksFit readMid with old | new
    · obtain ⟨before, move, atOld, arity, _, retargeted⟩ := old
      rw [retargeted]
      exact source_terminator_maps moved code args rfl resolve arity atOld
    · rw [new]
      exact appended_jump_lowers preparation motion blocksFit base entry.params.val newLink

/-- The actual function emitted by a successful production round lowers
with the real linked tables. This covers both forms of preheader. -/
theorem HoistRound.reference_function_lowering {p q : ssa.SsaProgram} {fi : Usize}
    {fx fx' : opt.facts.Facts} (round : HoistRound fi p q fx fx')
    {source : Program} {base : Nat} (code : ReferenceFunctionCode source round.source base)
    {layout : PcLayout} {link : Link}
    (moved : ReferenceLinkRelocation layout round.source round.result code.link link)
    (resolve : code.resolve = fun _ => none)
    (checked : ssa.verify.verify_code round.source = ok 0#u8)
    (fits : instructionCount round.source.blocks.val < 2 ^ 32)
    (blocksFit : round.source.blocks.val.length < 2 ^ 32) :
    ∃ body, Extracted.CoreToFullSsa.function round.result base (fun _ => none) link = some body := by
  have admissible := reference_term_supported code
  have cols : ∀ row ∈ round.source.blocks.val, row.instrs.val.length ≤ 2 ^ 32 := by
    intro row member
    exact ((Gvn.block_instruction_width member).trans_lt fits).le
  obtain ⟨_, _, reused | appended⟩ := round.prepared_shape admissible
  · obtain ⟨same, _⟩ := reused
    obtain ⟨motion, _, _⟩ := round.motion_shape admissible blocksFit cols
    apply compile_reused code moved resolve (same ▸ motion) ?_ checked fits
    intro i _
    rw [motion_preserves_value_types round.move, same]
  · obtain ⟨prep⟩ := appended
    obtain ⟨motion, origin, _⟩ := round.motion_shape admissible blocksFit cols
    apply compile_appended code moved resolve prep motion origin ?_ blocksFit checked fits
    intro i old
    rw [motion_preserves_value_types round.move]
    exact prep.slots.oldTypes i old

end BeamcProofs.Opt.FullPassSound.Licm
