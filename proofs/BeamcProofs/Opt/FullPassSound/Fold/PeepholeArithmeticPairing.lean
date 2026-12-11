import BeamcProofs.Opt.FullPassSound.Fold.PeepholeArithmeticExecution
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeLinked
import BeamcProofs.Opt.FullPassSound.Gvn.Substitution

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open Spec FullMachine FullSsa Extracted
open CoreToFullSsa (blockPc operand slot)
open Gvn (production_operand_replacement replacementId)

private theorem arithmetic_rewrite {aliases : Slice ssa.ValId} {op : I64Op}
    {dst lhs rhs : ssa.ValId} {final : ssa.SsaInstr}
    (applied : opt.ir.instr_subst_uses (arithmeticInstruction op dst lhs rhs) aliases = ok final) :
    final = arithmeticInstruction op dst (replacementId aliases lhs) (replacementId aliases rhs) := by
  cases op <;> simp only [arithmeticInstruction, opt.ir.instr_subst_uses, bind_eq_ok] at applied ⊢
  all_goals
    obtain ⟨left, atLeft, right, atRight, encoded⟩ := applied
    cases Result.ok_injective encoded
    rw [production_operand_replacement atLeft, production_operand_replacement atRight]

private theorem raw_arithmetic_lowering {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {op : I64Op} {dst lhs rhs : ssa.ValId}
    (typed : f.val_types.val[dst.val]? = some .I64) :
    CoreToFullSsa.instr f base entry (arithmeticInstruction op dst lhs rhs) link =
      some (.prim ⟨.wrapI64 op, [operand entry lhs, operand entry rhs], [slot entry dst], none⟩) := by
  cases op <;>
    change some (Block.prim ⟨(if (match f.val_types.val[dst.val]? with
      | some .I64 => true | _ => false) = true then _ else _), _, _, _⟩) = _
  all_goals rw [typed]; rfl

variable {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts}
  {run : PeepholeExecution input output fi initial final}
  {source target : Program} {external : Exports} {coordinates : PeepholeCoordinates run}

/-- Read the exact raw arithmetic and its box from a specialized chunk,
including the operand substitution performed after the scan. -/
theorem LinkedPeephole.arithmetic_chunk_code
    (linked : LinkedPeephole run coordinates source target external)
    {row column offset : Nat} {block : ssa.SsaBlock} {chunk : List ssa.SsaInstr}
    {op : I64Op} {dst raw lhs rhs : ssa.ValId}
    (rowAt : run.original.blocks.val[row]? = some block)
    (piece : (coordinates.chunks row)[column]? = some chunk)
    (arithmetic : chunk[offset]? = some (arithmeticInstruction op raw lhs rhs))
    (box : chunk[offset + 1]? = some (.BoxI64 dst raw))
    (typed : run.updated.val_types.val[raw.val]? = some .I64)
    (fixed : replacementId run.resolved raw = raw) :
    let entry := linked.original.entry.params.val
    let pc := blockPc run.updated run.replacement.referenceBase row + coordinates.column row column + offset
    (target.blocks run.updated.mod_atom.val)[pc]? = some (.prim ⟨.wrapI64 op,
      [operand entry (replacementId run.resolved lhs), operand entry (replacementId run.resolved rhs)],
      [slot entry raw], none⟩) ∧
    (target.blocks run.updated.mod_atom.val)[pc + 1]? =
      some (.prim ⟨.boxI64, [operand entry raw], [slot entry dst], none⟩) := by
  obtain ⟨rawInstr, rawCode, applied, atRaw, lowerRaw⟩ := linked.emitted_reference_code rowAt piece arithmetic
  rw [arithmetic_rewrite applied, raw_arithmetic_lowering typed] at lowerRaw
  obtain ⟨boxInstr, boxCode, applied, atBox, lowerBox⟩ := linked.emitted_reference_code rowAt piece box
  simp only [opt.ir.instr_subst_uses, bind_eq_ok] at applied
  obtain ⟨rawOperand, atOperand, emitted⟩ := applied
  cases Result.ok_injective emitted
  rw [production_operand_replacement atOperand, fixed] at lowerBox
  change some (.prim ⟨.boxI64, [operand linked.original.entry.params.val raw],
    [slot linked.original.entry.params.val dst], none⟩) = some boxCode at lowerBox
  exact ⟨atRaw.trans lowerRaw.symm, by simpa only [Nat.add_assoc] using atBox.trans lowerBox.symm⟩

/-- Pair one real boxed arithmetic instruction with its two-instruction
raw-and-box expansion. The writes on every original register coincide. -/
theorem specialized_arithmetic_pairing (runtime : Runtime World)
    (source target : Program) (s t : State World) (op : I64Op) (left right : Int64)
    (boxedLeft boxedRight rawLeft rawRight : Operand) {slots fresh dst : Nat}
    {al ah bl bh low high : I64}
    (range : opt.facts.arith_interval (i64ArithmeticCode op) (al, ah) (bl, bh) =
      ok (some (low, high)))
    (leftRange : al.val ≤ left.toInt ∧ left.toInt ≤ ah.val)
    (rightRange : bl.val ≤ right.toInt ∧ right.toInt ≤ bh.val)
    (oldLeft : boxedLeft.read s.frame.regs = some (.int left.toInt))
    (oldRight : boxedRight.read s.frame.regs = some (.int right.toInt))
    (newLeft : rawLeft.read t.frame.regs = some (.i64 left))
    (newRight : rawRight.read t.frame.regs = some (.i64 right))
    (sourceCode : (source.blocks s.currentModule)[s.frame.point.pc]? =
      some (.prim ⟨boxedArithmetic op, [boxedLeft, boxedRight], [dst], none⟩))
    (rawCode : (target.blocks t.currentModule)[t.frame.point.pc]? =
      some (.prim ⟨.wrapI64 op, [rawLeft, rawRight], [fresh], none⟩))
    (boxCode : (target.blocks t.currentModule)[t.frame.point.pc + 1]? =
      some (.prim ⟨.boxI64, [.param (fresh + 1)], [dst], none⟩))
    (freshSlot : slots ≤ fresh) (oldDestination : dst < slots)
    (agreement : ∀ slot < slots, t.frame.regs slot = s.frame.regs slot) :
    ∃ (s' t' : State World) (raw : Int64),
      step runtime source s = .next [] s' ∧
      Segment (step runtime target) t 2 [] t' ∧
      t'.frame.regs fresh = some (.i64 raw) ∧
      s'.frame.regs dst = some (.int raw.toInt) ∧
      (∀ slot < slots, t'.frame.regs slot = s'.frame.regs slot) ∧
      (∀ slot, slot ≠ fresh → slot ≠ dst → t'.frame.regs slot = t.frame.regs slot) := by
  obtain ⟨value, represented, steps⟩ := specialized_arithmetic_segment runtime target t op left right
    rawLeft rawRight fresh dst range leftRange rightRange newLeft newRight rawCode boxCode
  let result := FullVal.int (op.eval left.toInt right.toInt)
  let s' := s.advance.withRegs (s.frame.regs.write dst result)
  let t' := t.advance.advance.withRegs ((t.frame.regs.write fresh (.i64 value)).write dst result)
  refine ⟨s', t', value, ?_, steps, ?_, ?_, ?_, ?_⟩
  · dsimp only [s']
    rw [step, sourceCode]
    change execPrim runtime s _ = _
    have reads : [boxedLeft, boxedRight].mapM (Operand.read s.frame.regs) =
        some [.int left.toInt, .int right.toInt] := by simp [oldLeft, oldRight]
    change execPrim runtime s ⟨boxedArithmetic op, [boxedLeft, boxedRight], [dst], none⟩ = _
    simp only [execPrim, reads, boxed_arithmetic_eval _ _ _ _ _ _ (intFits_int64_op op left right)]
    rfl
  · change (t.frame.regs.write fresh (.i64 value)).write dst result fresh = _
    have separate : dst ≠ fresh := by omega
    simp only [RegFile.write, ite_eq_right separate, ite_true]
  · change s.frame.regs.write dst result dst = _
    simp only [RegFile.write, ite_true, result, represented]
  · intro slot old
    change (t.frame.regs.write fresh (.i64 value)).write dst result slot =
      s.frame.regs.write dst result slot
    have separate : slot ≠ fresh := by omega
    by_cases same : slot = dst
    · simp [RegFile.write, same]
    · simpa only [RegFile.write, ite_eq_right (Ne.symm same), ite_eq_right (Ne.symm separate)] using agreement slot old

  · intro slot notFresh notDestination
    change (t.frame.regs.write fresh (.i64 value)).write dst result slot = _
    simp only [RegFile.write, ite_eq_right (Ne.symm notFresh), ite_eq_right (Ne.symm notDestination)]

end BeamcProofs.Opt.FullPassSound.Fold
