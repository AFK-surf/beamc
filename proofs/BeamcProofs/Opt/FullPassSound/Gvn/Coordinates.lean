import BeamcProofs.Opt.FullPassSound.Gvn.ScopedExecution

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Extracted
open Extracted.CoreToFullSsa (blockPc operand slot)
open Compaction (blockOperands)

inductive ReferenceInstructionAt {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) (pc : Nat) : Block → Prop where
  | instruction (row column : Nat) (block : ssa.SsaBlock) (source : ssa.SsaInstr) (actual : Block) :
      f.blocks.val[row]? = some block →
      block.instrs.val[column]? = some source →
      pc = blockPc f base row + column →
      CoreToFullSsa.instr f base code.entry.params.val source code.link = some actual →
      ReferenceInstructionAt code pc actual
  | terminator (row : Nat) (block : ssa.SsaBlock) (term : Term) :
      f.blocks.val[row]? = some block →
      pc = blockPc f base row + block.instrs.val.length →
      CoreToFullSsa.term f base code.entry.params.val code.resolve block.term code.link = some term →
      ReferenceInstructionAt code pc (.control term)

theorem ReferenceFunctionCode.instruction_location {program : Program} {f : ssa.SsaFunction}
    {base pc : Nat} (code : ReferenceFunctionCode program f base)
    (inside : code.cfg.contains pc) :
    ∃ block, (program.blocks f.mod_atom.val)[pc]? = some block ∧ ReferenceInstructionAt code pc block := by
  change base ≤ pc ∧ pc < base + code.compiled.size at inside
  have offset : pc - base < code.compiled.size := by omega
  let block := code.compiled[pc - base]'offset
  have read : code.compiled[pc - base]? = some block := Array.getElem?_eq_getElem offset
  have readAt := code.codeRead (pc - base) offset
  rw [show base + (pc - base) = pc by omega, read] at readAt
  obtain ⟨before, after, b, index, layout, count, here⟩ :=
    lowered_function_position code.entryRead code.lowered read
  have row : f.blocks.val[before.length]? = some b := by
    rw [layout, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
  refine ⟨block, readAt, ?_⟩
  rcases here with ⟨instruction, found, lowered⟩ | ⟨term, last, same, lowered⟩
  · exact .instruction _ _ _ _ _ row found (by omega) lowered
  · rw [same]
    exact .terminator _ _ _ row (by omega) lowered

theorem ReferenceFunctionCode.eq_of_link {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {a b : ReferenceFunctionCode program f base} (resolver : a.resolve = b.resolve)
    (link : a.link = b.link) :
    a = b := by
  have body : a.compiled = b.compiled := Option.some.inj (a.lowered.symm.trans
    (show CoreToFullSsa.function f base a.resolve a.link = some b.compiled by
      rw [resolver, link]
      exact b.lowered))
  have entry : a.entry = b.entry := Option.some.inj (a.entryRead.symm.trans b.entryRead)
  cases a
  cases b
  cases body
  cases entry
  cases resolver
  cases link
  rfl

end BeamcProofs.Opt.FullPassSound.Gvn
