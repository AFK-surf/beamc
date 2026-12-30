import BeamcProofs.Opt.Preserve.Facts
import BeamcProofs.Opt.FullPassSound.Dce.Liveness
import BeamcProofs.Opt.FullPassSound.Dce.Bindings
import BeamcProofs.Opt.FullPassSound.Gvn.VerifierReads
import BeamcProofs.Opt.FullPassSound.Gvn.ScopedExecution

namespace BeamcProofs.Opt.FullPassSound.Dce

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok deref_val)
open BeamcCore.Opt.InterfProofs (spec_iff_ok)
open Spec FullMachine FullSsa
open Extracted.CoreToFullSsa (Link slot)
open Extracted.InstDceLive (InstructionUse TerminatorRoot)
open Gvn (verifier_append_operands verifierInstructionUses_eq verifierTerminatorUses_eq
  lowered_instruction_read_slots lowered_terminator_read_slots vector_index_fits
  block_instruction_width instructionCount)

theorem push_all_suffix (args : Slice ssa.ValId) (out : alloc.vec.Vec ssa.ValId)
    (index : Usize) (fits : out.val.length + (args.val.drop index.val).length ≤ Usize.max) :
    ∃ final, opt.ir.push_all_loop args out index = ok final ∧
      final.val = out.val ++ args.val.drop index.val := by
  by_cases active : index < args.len
  · have inside : index.val < args.val.length := by simpa using active
    obtain ⟨item, read, itemEq⟩ := (spec_iff_ok _ _).1 (Slice.index_usize_spec args index inside)
    have room : out.val.length < Usize.max := by
      rw [List.length_drop] at fits
      omega
    obtain ⟨pushed, push, contents⟩ := (spec_iff_ok _ _).1
      (alloc.vec.Vec.push_spec out item room)
    obtain ⟨next, advance, nextAt⟩ := (spec_iff_ok _ _).1
      (UScalar.add_spec (x := index) (y := 1#usize) (by
        have bound := args.property
        change args.val.length ≤ Usize.max at bound
        rw [UScalar.max_USize_eq]
        simp only [UScalar.ofNatCore_val_eq]
        omega))
    have nextValue : next.val = index.val + 1 := by simpa using nextAt
    have stillFits : pushed.val.length + (args.val.drop next.val).length ≤ Usize.max := by
      rw [contents, nextValue]
      simp only [List.length_append, List.length_singleton, List.length_drop] at fits ⊢
      omega
    obtain ⟨final, remaining, exactList⟩ := push_all_suffix args pushed next stillFits
    refine ⟨final, ?_, ?_⟩
    · unfold opt.ir.push_all_loop at remaining ⊢
      rw [loop.eq_1]
      simpa only [opt.ir.push_all_loop.body, ite_eq_left active, read, push, advance, bind_ok] using remaining
    · rw [exactList, contents, nextValue, itemEq, List.append_assoc, List.singleton_append,
        ← List.drop_eq_getElem_cons inside]
  · refine ⟨out, ?_, ?_⟩
    · unfold opt.ir.push_all_loop
      rw [loop.eq_1]
      simp only [opt.ir.push_all_loop.body, ite_eq_right active, bind_ok]
    · have passed : args.val.length ≤ index.val := by simpa using active
      simp [List.drop_eq_nil_of_le passed]
termination_by args.val.length - index.val
decreasing_by omega

private theorem same_vector_append {before args after : alloc.vec.Vec ssa.ValId}
    (verified : alloc.vec.Vec.extend_from_slice ssa.ValId.Insts.CoreCloneClone before args.deref = ok after) :
    opt.ir.push_all args.deref before = ok after := by
  have exact := verifier_append_operands verified
  have fits := after.slice.property
  change after.val.length ≤ Usize.max at fits
  rw [exact, List.length_append] at fits
  obtain ⟨result, run, contents⟩ := push_all_suffix args.deref before 0#usize
    (by simpa only [UScalar.ofNatCore_val_eq, List.drop_zero, deref_val] using fits)
  have equal : result = after := by
    apply alloc.vec.Vec.ext
    simpa only [UScalar.ofNatCore_val_eq, List.drop_zero, deref_val, exact] using contents
  simpa only [equal] using run

/-- Both production enumerators visit the same operands. The bounded vector
append in the verifier justifies the optimizer's element-by-element append. -/
theorem production_instruction_uses {instruction : ssa.SsaInstr}
    {values : alloc.vec.Vec ssa.ValId}
    (verified : ssa.verify.instr_uses instruction (alloc.vec.Vec.new ssa.ValId) = ok values) :
    opt.ir.instr_uses instruction (alloc.vec.Vec.new ssa.ValId) = ok values := by
  cases instruction <;> simp only [ssa.verify.instr_uses, opt.ir.instr_uses] at verified ⊢
  case' RecvWait timeout _ => cases timeout
  all_goals
    repeat' first
      | exact verified
      | exact same_vector_append verified
      | change Std.bind _ _ = _ at verified
        rw [bind_eq_ok] at verified
        obtain ⟨_, write, verified⟩ := verified
        rw [write, bind_ok]

theorem production_exit_uses {term : ssa.SsaTerm}
    {values : alloc.vec.Vec ssa.ValId}
    (terminal : BeamcProofs.Ssa.termTargets term = [])
    (verified : ssa.verify.term_uses term (alloc.vec.Vec.new ssa.ValId) = ok values) :
    opt.ir.term_uses term (alloc.vec.Vec.new ssa.ValId) = ok values := by
  cases term <;> simp [BeamcProofs.Ssa.termTargets] at terminal
  all_goals simp only [ssa.verify.term_uses, opt.ir.term_uses] at verified ⊢
  all_goals
    repeat' first
      | exact verified
      | exact same_vector_append verified
      | change Std.bind _ _ = _ at verified
        rw [bind_eq_ok] at verified
        obtain ⟨_, write, verified⟩ := verified
        rw [write, bind_ok]

private theorem verifier_reads {source : ssa.SsaFunction}
    (verified : BeamcProofs.Opt.Preserve.VerifiedFacts source) {row : Nat} {block : ssa.SsaBlock}
    (atRow : source.blocks.val[row]? = some block) :
    (∃ uses, ssa.verify.term_uses block.term (alloc.vec.Vec.new ssa.ValId) = ok uses) ∧
    (∀ {column : Nat} {instruction : ssa.SsaInstr}, block.instrs.val[column]? = some instruction →
      ∃ uses, ssa.verify.instr_uses instruction (alloc.vec.Vec.new ssa.ValId) = ok uses) := by
  obtain ⟨_, _, _, _, _, checked⟩ := verified.dom
  have inside := (List.getElem?_eq_some_iff.mp atRow).1
  let r : Usize := UScalar.ofNatCore row (vector_index_fits inside)
  have rValue : r.val = row := UScalar.ofNatCore_val_eq ..
  have rInside : r.val < source.blocks.val.length := rValue.symm ▸ inside
  have rAt : source.blocks.val[r.val]? = some block := rValue.symm ▸ atRow
  have found : source.blocks.val[r.val] = block := (List.getElem?_eq_some_iff.mp rAt).2
  have checks := checked r rInside
  rw [found] at checks
  obtain ⟨uses, _, collected, _, _⟩ := checks.1
  refine ⟨⟨uses, collected⟩, ?_⟩
  intro column instruction atInstr
  have inBlock := (List.getElem?_eq_some_iff.mp atInstr).1
  let c : Usize := UScalar.ofNatCore column (vector_index_fits inBlock)
  have cValue : c.val = column := UScalar.ofNatCore_val_eq ..
  have cInside : c.val < block.instrs.val.length := cValue.symm ▸ inBlock
  have cAt : block.instrs.val[c.val]? = some instruction := cValue.symm ▸ atInstr
  have current : block.instrs.val[c.val] = instruction := (List.getElem?_eq_some_iff.mp cAt).2
  obtain ⟨uses, _, _, _, collected, _, _, _, _⟩ := checks.2 c cInside
  rw [current] at collected
  exact ⟨uses, collected⟩

theorem retained_instruction_reads {source target : ssa.SsaFunction}
    (selection : Selection source target)
    (verified : BeamcProofs.Opt.Preserve.VerifiedFacts source)
    (definitions : ProductionDefinitions source selection.defs)
    (fit : source.blocks.val.length ≤ 2 ^ 32)
    (size : instructionCount source.blocks.val < 2 ^ 32)
    {row column base : Nat} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {entry : List ssa.ValId} {link : Link} {actual : Block}
    (atRow : source.blocks.val[row]? = some block)
    (atInstr : block.instrs.val[column]? = some instruction)
    (retained : selection.keep row column = true)
    (lowered : Extracted.CoreToFullSsa.instr source base entry instruction link = some actual) :
    ∀ index ∈ (Compaction.blockOperands actual).flatMap operandSlots, liveSlot selection.live entry index = true := by
  obtain ⟨uses, found⟩ := (verifier_reads verified atRow).2 atInstr
  have rowFits : row < 2 ^ UScalarTy.U32.numBits :=
    (List.getElem?_eq_some_iff.mp atRow).1.trans_le fit
  have colFits : column < 2 ^ UScalarTy.U32.numBits := by
    have lower := (List.getElem?_eq_some_iff.mp atInstr).1
    have upper := block_instruction_width (List.mem_of_getElem? atRow)
    exact lower.trans (upper.trans_lt size)
  let r : U32 := UScalar.ofNatCore row rowFits
  let c : U32 := UScalar.ofNatCore column colFits
  have rValue : r.val = row := UScalar.ofNatCore_val_eq ..
  have cValue : c.val = column := UScalar.ofNatCore_val_eq ..
  intro index member
  rw [lowered_instruction_read_slots lowered, ← verifierInstructionUses_eq found] at member
  obtain ⟨value, belongs, rfl⟩ := List.mem_map.mp member
  rw [liveSlot_value]
  have usesValue : InstructionUse instruction value.val :=
    ⟨uses, production_instruction_uses found, value, belongs, rfl⟩
  exact selection.retained_reads_live definitions (row := r) (column := c)
    (by rwa [rValue]) (by rwa [cValue]) (by rwa [rValue, cValue]) usesValue

theorem retained_exit_reads {source target : ssa.SsaFunction}
    (selection : Selection source target) (verified : BeamcProofs.Opt.Preserve.VerifiedFacts source)
    {row base : Nat} {block : ssa.SsaBlock} {entry : List ssa.ValId} {link : Link}
    {resolve : ssa.FuncId → Option Nat} {actual : Term}
    (atRow : source.blocks.val[row]? = some block)
    (exit : BeamcProofs.Ssa.termTargets block.term = [])
    (lowered : Extracted.CoreToFullSsa.term source base entry resolve block.term link = some actual) :
    ∀ index ∈ (controlOperands actual).flatMap operandSlots, liveSlot selection.live entry index = true := by
  obtain ⟨uses, found⟩ := (verifier_reads verified atRow).1
  intro index member
  have candidate := lowered_terminator_read_slots lowered member
  rw [← verifierTerminatorUses_eq lowered found] at candidate
  obtain ⟨value, belongs, rfl⟩ := List.mem_map.mp candidate
  rw [liveSlot_value]
  have computed := production_exit_uses exit found
  have root : TerminatorRoot block.term value.val := by
    cases term : block.term <;> simp [term, BeamcProofs.Ssa.termTargets] at exit
    all_goals exact ⟨uses, by simpa only [term] using computed, value, belongs, rfl⟩
  exact selection.terminator_root_live (List.mem_of_getElem? atRow) root

end BeamcProofs.Opt.FullPassSound.Dce
