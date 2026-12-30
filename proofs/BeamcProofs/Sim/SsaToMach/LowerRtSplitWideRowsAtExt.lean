/-
L1 Ext port: rows of a linked `programExt` by block and row, and the full-form row of a plain
primitive.
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideRowsAt
import BeamcProofs.Opt.Extracted.CoreToFullSsaExtCode
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideSites

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.RowsAtExt

open Aeneas Aeneas.Std Result BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Spec BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal

/-- **Row `k` of block `b` of a placed function, read through the linked `programExt`.** -/
theorem row_at {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {q : ssa.SsaProgram} {external : FullMachine.Exports} {P : FullSsa.Program}
    (run : programExt q external funIndex = some P) {h : ssa.SsaFunction} {base : Nat}
    (inProg : h ∈ q.functions.val) (placed : ModuleFunctionAt q h base)
    {eb blk : ssa.SsaBlock} {b k : Nat} {ins : ssa.SsaInstr}
    (heb : h.blocks.val.head? = some eb) (hblk : h.blocks.val[b]? = some blk)
    (hins : blk.instrs.val[k]? = some ins) :
    ∃ x, instrExt (.ofProgram q) h base eb.params.val ins (programLink q funIndex)
        (resumeAt h base eb.params.val blk k) = some x ∧
      (P.blocks h.mod_atom.val)[blockPc h base b + k]? = some x := by
  obtain ⟨code, link, names⟩ := programExt_function_code run inProg placed
  obtain ⟨x, at_, tr⟩ := code.instruction_at hblk hins
  have e : code.entry = eb := Option.some.inj (code.entryRead.symm.trans heb)
  rw [link, names, e] at tr
  exact ⟨x, tr, at_⟩

/-- The terminator row of block `b` of a placed function. -/
theorem term_at {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {q : ssa.SsaProgram} {external : FullMachine.Exports} {P : FullSsa.Program}
    (run : programExt q external funIndex = some P) {h : ssa.SsaFunction} {base : Nat}
    (inProg : h ∈ q.functions.val) (placed : ModuleFunctionAt q h base)
    {eb blk : ssa.SsaBlock} {b : Nat}
    (heb : h.blocks.val.head? = some eb) (hblk : h.blocks.val[b]? = some blk) :
    ∃ x, termBlockExt h base eb.params.val blk.term (programLink q funIndex)
        (blockPc h base b + blk.instrs.val.length) = some x ∧
      (P.blocks h.mod_atom.val)[blockPc h base b + blk.instrs.val.length]? = some x := by
  obtain ⟨code, link, names⟩ := programExt_function_code run inProg placed
  obtain ⟨x, at_, tr⟩ := code.terminator_at hblk
  have e : code.entry = eb := Option.some.inj (code.entryRead.symm.trans heb)
  rw [link, e] at tr
  exact ⟨x, tr, at_⟩

/-- **A plain primitive keeps its reference row**: no exception edge into a handler block. -/
theorem instrExt_prim {ctx : ExtCtx} {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : Link} {resume : Option Edge} {i : ssa.SsaInstr} {b : PrimBlock}
    (hce : callEdge i = none) (run : instr f base entry i link = some (.prim b))
    (noHandler : (rawFailure i).bind (exceptionTarget f base) = none) :
    instrExt ctx f base entry i link resume = some (.prim b) := by
  unfold instrExt
  rw [hce]
  dsimp only
  rw [run]
  dsimp only
  unfold primitiveBlock
  rw [noHandler]
  rfl

/-- **A translated wide row has its failure continuation**: the four wide operations reach a
continuation on every successful path of `instrExt`. -/
theorem instrExt_cont {ctx : ExtCtx} {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : Link} {resume : Option Edge} {rd ra : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp}
    {fl : Option ssa.BlockId} {x : Block}
    (hop : op = .MapPutAssoc ∨ op = .MapPutExact ∨ (∃ a b c, op = .UpdateRecord a b c) ∨
      op = .MapGetElements)
    (h : instrExt ctx f base entry (.Prim rd op ra fl) link resume = some x) :
    ∃ fb, continuation f base fl = some fb := by
  have notBif : ∀ a b c, op ≠ .Bif a b c := by
    rcases hop with rfl | rfl | ⟨_, _, _, rfl⟩ | rfl <;> intro a b c e <;> cases e
  cases hc : continuation f base fl with
  | some fb => exact ⟨fb, rfl⟩
  | none =>
    exfalso
    have hi : instr f base entry (.Prim rd op ra fl) link = none := by
      cases hi : instr f base entry (.Prim rd op ra fl) link with
      | none => rfl
      | some b =>
        obtain ⟨fb, h'⟩ := Sites.continuation_of_instr notBif hi
        rw [hc] at h'; cases h'
    rcases hop with rfl | rfl | ⟨a, b, c, rfl⟩ | rfl <;>
      simp [instrExt, callEdge, hi, hc] at h

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.RowsAtExt
