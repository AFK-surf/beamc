import BeamcProofs.Opt.FullPassSound.Fold.PeepholeLinked
import BeamcProofs.Opt.FullPassSound.Fold.ConstantTransfer
import BeamcProofs.Opt.FullPassSound.Fold.ReferenceRules

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted
open CoreToFullSsa (blockPc operand slot)

variable {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts}
  {run : PeepholeExecution input output fi initial final}
  {source target : Program} {external : Exports} {coordinates : PeepholeCoordinates run}

/-- Each raw integer emitted for an integer operand or literal-unbox
replacement is an actual constant at its chunk offset. -/
theorem LinkedPeephole.raw_integer_at (linked : LinkedPeephole run coordinates source target external)
    {row column offset : Nat} {block : ssa.SsaBlock} {chunk : List ssa.SsaInstr}
    {dst : ssa.ValId} {number : I64}
    (found : run.original.blocks.val[row]? = some block)
    (piece : (coordinates.chunks row)[column]? = some chunk)
    (literal : chunk[offset]? = some (.ConstSmall dst number))
    (typed : run.updated.val_types.val[dst.val]? = some .I64) :
    (target.blocks run.updated.mod_atom.val)[blockPc run.updated run.replacement.referenceBase row +
        coordinates.column row column + offset]? =
      some (.prim ⟨.move, [.constant (.i64 (Int64.ofInt number.val))],
        [slot linked.original.entry.params.val dst], none⟩) := by
  obtain ⟨rewritten, compiled, same, loaded, lowers⟩ := linked.emitted_reference_code found piece literal
  change ok (ssa.SsaInstr.ConstSmall dst number) = ok rewritten at same
  cases Result.ok_injective same
  have expected : CoreToFullSsa.instr run.updated run.replacement.referenceBase linked.original.entry.params.val
      (.ConstSmall dst number) linked.updated.link =
        some (.prim ⟨.move, [.constant (.i64 (Int64.ofInt number.val))],
          [slot linked.original.entry.params.val dst], none⟩) := by
    unfold CoreToFullSsa.instr
    change (match run.updated.val_types.val[dst.val]? with
      | some .Term => some (FullVal.int number.val)
      | some .I64 => some (FullVal.i64 (Int64.ofInt number.val))
      | some .Bool => if number.val = 0 then some (.bool false) else if number.val = 1 then some (.bool true) else none
      | _ => none).bind _ = _
    rw [typed]
    rfl
  have actual := lowers.symm.trans expected
  exact loaded.trans actual

/-- The original UnboxI64 of a fixnum and the actual emitted raw
constant have the same result and both take their success continuation. -/
theorem LinkedPeephole.integer_literal_steps
    (linked : LinkedPeephole run coordinates source target external)
    {row column : Nat} {block : ssa.SsaBlock} {dst src : ssa.ValId}
    {fail : ssa.BlockId} {number : I64} {word : U64}
    (found : run.original.blocks.val[row]? = some block)
    (instruction : block.instrs.val[column]? = some (.UnboxI64 dst src fail))
    (piece : (coordinates.chunks row)[column]? = some [.ConstSmall dst number])
    (typed : run.original.val_types.val[dst.val]? = some .I64)
    (encoding : abi.encode_small number = ok (some word))
    (runtime : Runtime World) (s t : State World)
    (sourceMod : s.currentModule = run.original.mod_atom.val)
    (targetMod : t.currentModule = run.updated.mod_atom.val)
    (sourcePosition : s.frame.point.pc = blockPc run.original run.replacement.referenceBase row + column)
    (targetPosition : t.frame.point.pc =
      blockPc run.updated run.replacement.referenceBase row + coordinates.column row column)
    (reads : (operand linked.original.entry.params.val src).read s.frame.regs = some (.int number.val)) :
    let result := FullVal.i64 (Int64.ofInt number.val)
    let register := slot linked.original.entry.params.val dst
    FullSsa.step runtime source s = .next [] (s.advance.withRegs (s.frame.regs.write register result)) ∧
      FullSsa.step runtime target t = .next [] (t.advance.withRegs (t.frame.regs.write register result)) := by
  obtain ⟨actual, atSource, compiled⟩ := linked.original.instruction_at found instruction
  simp only [CoreToFullSsa.instr] at compiled
  obtain ⟨exit, _, chosen⟩ := Option.bind_eq_some_iff.mp compiled
  cases Option.some.inj chosen
  have extendedType : run.updated.val_types.val[dst.val]? = some .I64 := by
    obtain ⟨tail, types⟩ := run.function_frame.2.1
    rw [← types, List.getElem?_append_left (List.getElem?_eq_some_iff.mp typed).1, typed]
  have atTarget := linked.raw_integer_at found piece
    (show [ssa.SsaInstr.ConstSmall dst number][0]? = some (.ConstSmall dst number) from rfl)
    extendedType
  dsimp only
  constructor
  · rw [FullSsa.step, sourceMod, sourcePosition, atSource]
    change execPrim runtime s _ = _
    have arguments : [operand linked.original.entry.params.val src].mapM (Operand.read s.frame.regs) =
        some [.int number.val] := by simp [reads]
    have range := small_literal_fits encoding
    have evaluated : Prim.eval runtime s.currentModule s.process .unboxI64 [.int number.val] =
        .values [.i64 (Int64.ofInt number.val)] s.process [] := by
      change (if fixMin ≤ number.val ∧ number.val ≤ fixMax then _ else _) = _
      rw [ite_eq_left range]
    simp only [execPrim, arguments, evaluated]
    rfl
  · rw [FullSsa.step, targetMod, targetPosition, ← Nat.add_zero
      (blockPc run.updated run.replacement.referenceBase row + coordinates.column row column), atTarget]
    rfl

end BeamcProofs.Opt.FullPassSound.Fold
