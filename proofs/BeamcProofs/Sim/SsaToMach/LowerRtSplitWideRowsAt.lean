/-
L1 (stage 101, Route B): rows of a linked program by block and row.
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideProgram
import BeamcProofs.Opt.Extracted.TcoBridge

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.RowsAt

open Aeneas Aeneas.Std Result BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Spec BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal

/-- **Row `k` of block `b` of a placed function, read through the linked program.** -/
theorem row_at {q : ssa.SsaProgram} {external : FullMachine.Exports} {P : FullSsa.Program}
    (run : program (funIndex := none) q external = some P) {h : ssa.SsaFunction} {base : Nat}
    (inProg : h ∈ q.functions.val) (placed : ModuleFunctionAt q h base)
    {eb blk : ssa.SsaBlock} {b k : Nat} {ins : ssa.SsaInstr}
    (heb : h.blocks.val.head? = some eb) (hblk : h.blocks.val[b]? = some blk)
    (hins : blk.instrs.val[k]? = some ins) :
    ∃ x, instr h base eb.params.val ins (programLink (funIndex := none) q) = some x ∧
      (P.blocks h.mod_atom.val)[blockPc h base b + k]? = some x := by
  rw [program_eq_with] at run
  obtain ⟨rows, lowered, read⟩ := programWith_function_at referenceMember_sized run inProg placed
  obtain ⟨x, hoff, hx, hat, hle⟩ :=
    BeamcProofs.Opt.Extracted.TcoConcrete.TcoEnv.function_block_instr_at lowered heb hblk hins
  refine ⟨x, hx, ?_⟩
  have := read _ hoff
  rw [show base + (blockPc h base b - base + k) = blockPc h base b + k by omega] at this
  rw [this, Array.getElem?_eq_getElem hoff, hat]

/-- The terminator of block `b` of a placed function. -/
theorem term_at {q : ssa.SsaProgram} {external : FullMachine.Exports} {P : FullSsa.Program}
    (run : program (funIndex := none) q external = some P) {h : ssa.SsaFunction} {base : Nat}
    (inProg : h ∈ q.functions.val) (placed : ModuleFunctionAt q h base)
    {eb blk : ssa.SsaBlock} {b : Nat}
    (heb : h.blocks.val.head? = some eb) (hblk : h.blocks.val[b]? = some blk) :
    ∃ tm, term h base eb.params.val (fun _ => none) blk.term (programLink (funIndex := none) q) = some tm ∧
      (P.blocks h.mod_atom.val)[blockPc h base b + blk.instrs.val.length]? = some (.control tm) := by
  rw [program_eq_with] at run
  obtain ⟨rows, lowered, read⟩ := programWith_function_at referenceMember_sized run inProg placed
  obtain ⟨tm, hoff, htm, hat, hle⟩ :=
    BeamcProofs.Opt.Extracted.TcoConcrete.TcoEnv.function_block_term_at lowered heb hblk
  refine ⟨tm, htm, ?_⟩
  have := read _ hoff
  rw [show base + (blockPc h base b - base + blk.instrs.val.length) =
    blockPc h base b + blk.instrs.val.length by omega] at this
  rw [this, Array.getElem?_eq_getElem hoff, hat]

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.RowsAt
