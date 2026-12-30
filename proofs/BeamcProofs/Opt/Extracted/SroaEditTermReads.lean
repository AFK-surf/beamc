import BeamcProofs.Opt.Extracted.SroaEditCover
/-
  The reads of the caller's terminators.

  At a terminator of the caller, the target block is the source's relocated
  with its reads substituted, and each substituted read gives the source
  read's value (`CallEdit.term_reads`). A return of a frame above an edited
  caller reads these values before it returns them.
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Specret (Values Blocks Functions)
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc programLink)
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal
open BeamcProofs.Opt.Extracted.SroaLock (RegLe callMode callTarget edges)
open BeamcProofs.Opt.Extracted.ViewLock (Related LockStep Stack)
open SinkLayout (UniqueDefs Defines)

variable {World : Type} {before after : Functions} {gi fi wid : Usize} {arity : U32} {tuple : ssa.ValId}
  (edit : CallEdit before after gi fi wid arity tuple) (p0 : ssa.SsaProgram)

section Code

variable {external : Exports} {source target : Program}
  (lowS : CoreToFullSsa.program (funIndex := none) { p0 with functions := before } external = some source)
  (lowT : CoreToFullSsa.program (funIndex := none) { p0 with functions := after } ((edit.layout p0).exports external) = some target)
include lowS lowT

omit lowT in
/-- **At a terminator of the caller, the target block is the source's
relocated and substituted, and its reads give the source reads' values.** -/
theorem CallEdit.term_reads (entries : ReferenceExternalEntries { p0 with functions := before } external)
    (code : ReferenceEditCode (edit.functionEdit p0) source target) (room : Room after)
    (ready : ScopeReady edit.caller) (recorded : Recorded edit.caller tuple arity)
    {wrapC : Continuation → Prop} {editC : Continuation → Continuation → Prop}
    (runtime : Runtime World) {s t : State World} (reached : ProgramReachable runtime source s)
    (related : Related (edit.rel p0 source) (edit.view p0 code.original.entry.params.val) wrapC editC
      (Flagged source) s t)
    {row : Nat} {blk : ssa.SsaBlock} {old : Term}
    (rowAt : edit.caller.blocks.val[row]? = some blk)
    (moduleAt : s.frame.point.modAtom = edit.module)
    (atPc : s.frame.point.pc = blockPc edit.caller (edit.base p0) row + blk.instrs.val.length)
    (lowered : CoreToFullSsa.term edit.caller (edit.base p0) code.original.entry.params.val code.original.resolve
      blk.term code.original.link = some old) :
    (target.blocks t.frame.point.modAtom)[t.frame.point.pc]? = some (rewriteBlock (edit.layout p0 edit.module)
      (rewriteReferenceOperand code.original.entry.params.val edit.aliases) (.control old)) ∧
    ∀ op ∈ controlOperands old, ∀ v,
      (rewriteReferenceOperand code.original.entry.params.val edit.aliases op).read t.frame.regs = some v →
        op.read s.frame.regs = some v := by
  obtain ⟨unique, below, inScope, termScoped, _⟩ := ready
  let entry := code.original.entry.params.val
  obtain ⟨sameModule, tpc, _⟩ := related.frame.point
  have rowInside := (List.getElem?_eq_some_iff.mp rowAt).1
  have inside : edit.InCaller p0 s.frame.point := by
    refine ⟨moduleAt, ?_, ?_⟩
    · rw [atPc]; exact (SinkLayout.position_range edit.caller (edit.base p0) rowAt le_rfl).1
    · rw [atPc]; exact (SinkLayout.position_range edit.caller (edit.base p0) rowAt le_rfl).2
  have uValid : Valid edit.caller (row, blk.instrs.val.length) := ⟨rowInside, by
    simp only; rw [(List.getElem?_eq_some_iff.mp rowAt).2]⟩
  obtain ⟨initial, args, run⟩ := edit.caller_position p0 lowS entries code reached inside
  obtain ⟨u, uValid', uPc, uReach⟩ := reference_position code.original run
  obtain rfl : u = (row, blk.instrs.val.length) := pos_pc_inj uValid' uValid (uPc.symm.trans atPc)
  obtain ⟨initialUses, collected, empty, listed, notTupleUse⟩ := (recorded blk (List.mem_of_getElem? rowAt)).terminator
  have emptyIs : initialUses = alloc.vec.Vec.new ssa.ValId := alloc.vec.Vec.ext _ _ (by rw [empty]; rfl)
  subst emptyIs
  have inScopeHere : ∀ v ∈ collected.val, PDefBefore edit.caller v (row, blk.instrs.val.length) :=
    termScoped row blk rowAt uReach collected listed
  have notSwitch : ∀ selector kind cases default args, blk.term ≠ .Switch selector kind cases default args := by
    intro selector kind cases default args same
    rw [same] at lowered
    simp [CoreToFullSsa.term] at lowered
  have usesEq := SinkLayout.opt_term_uses_eq notSwitch listed
  have viewHere : edit.EditRegs p0 entry s.frame.point.pc t.frame.regs s.frame.regs :=
    related.frame.regs.1 inside
  have readT := edit.code_term p0 code rowAt lowered
  have tAt : t.frame.point.pc = edit.layout p0 edit.module s.frame.point.pc := by rw [tpc, moduleAt]
  refine ⟨?_, fun op opIn v found => ?_⟩
  · rw [sameModule, moduleAt, tAt, atPc]
    exact readT
  · have recognized : ∀ index ∈ (controlOperands old).flatMap operandSlots,
        ∃ id : ssa.ValId, index = CoreToFullSsa.slot entry id := by
      intro index indexIn
      obtain ⟨id, _, rfl⟩ := List.mem_map.mp (lowered_terminator_read_slots lowered indexIn)
      exact ⟨id, rfl⟩
    rcases operand_of_slot opIn recognized with ⟨id, rfl⟩ | rfl | ⟨c, rfl⟩
    · have slotIn : CoreToFullSsa.slot entry id ∈ (controlOperands old).flatMap operandSlots :=
        List.mem_flatMap.mpr ⟨_, opIn, by simp [CoreToFullSsa.operand, operandSlots]⟩
      obtain ⟨id', idIn, same⟩ := List.mem_map.mp (lowered_terminator_read_slots lowered slotIn)
      obtain rfl := CoreToFullSsa.slot_injective _ same
      have usesMember : id' ∈ collected.val := by rw [usesEq]; exact idIn
      have defined := inScopeHere id' usesMember
      obtain ⟨b', p', definesV, _⟩ := id defined
      refine edit.read_id p0 entry room unique below viewHere (defines_below below definesV)
        (fun same => notTupleUse (same ▸ usesMember)) (fun i dropped => ?_) found
      refine ⟨⟨(row, blk.instrs.val.length), uValid, atPc.symm,
        edit.call_dom unique inScope dropped uReach defined⟩, ?_⟩
      obtain ⟨rowD, memberD, get⟩ := dropped
      obtain ⟨rowG, getAt⟩ := List.getElem?_of_mem memberD
      obtain ⟨colG, getInstr⟩ := List.getElem?_of_mem get
      exact (edit.tupleSite getAt getInstr).forwarded_value unique inScope code.original run uValid atPc defined
    · simp [rewriteReferenceOperand, Operand.read] at found
    · simpa [rewriteReferenceOperand, Operand.read] using found

end Code

end BeamcProofs.Opt.Extracted.Sroa
