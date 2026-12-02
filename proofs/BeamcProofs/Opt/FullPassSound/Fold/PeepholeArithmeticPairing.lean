import BeamcProofs.Opt.FullPassSound.Fold.PeepholeArithmeticExecution

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa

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
      some (.prim ⟨.checkedI64 op, [rawLeft, rawRight], [fresh], none⟩))
    (boxCode : (target.blocks t.currentModule)[t.frame.point.pc + 1]? =
      some (.prim ⟨.boxI64, [.param (fresh + 1)], [dst], none⟩))
    (freshSlot : slots ≤ fresh)
    (agreement : ∀ slot < slots, t.frame.regs slot = s.frame.regs slot) :
    ∃ s' t',
      step runtime source s = .next [] s' ∧
      Segment (step runtime target) t 2 [] t' ∧
      (∀ slot < slots, t'.frame.regs slot = s'.frame.regs slot) := by
  obtain ⟨value, steps⟩ := specialized_arithmetic_segment runtime target t op left right
    rawLeft rawRight fresh dst range leftRange rightRange newLeft newRight rawCode boxCode
  let result := FullVal.int (op.eval left.toInt right.toInt)
  let s' := s.advance.withRegs (s.frame.regs.write dst result)
  let t' := t.advance.advance.withRegs ((t.frame.regs.write fresh (.i64 value)).write dst result)
  refine ⟨s', t', ?_, steps, ?_⟩
  · dsimp only [s']
    rw [step, sourceCode]
    change execPrim runtime s _ = _
    have reads : [boxedLeft, boxedRight].mapM (Operand.read s.frame.regs) =
        some [.int left.toInt, .int right.toInt] := by simp [oldLeft, oldRight]
    change execPrim runtime s ⟨boxedArithmetic op, [boxedLeft, boxedRight], [dst], none⟩ = _
    simp only [execPrim, reads, boxed_arithmetic_eval]
    rfl
  · intro slot old
    change (t.frame.regs.write fresh (.i64 value)).write dst result slot =
      s.frame.regs.write dst result slot
    have separate : slot ≠ fresh := by omega
    by_cases same : slot = dst
    · simp [RegFile.write, same]
    · simpa only [RegFile.write, ite_eq_right (Ne.symm same), ite_eq_right (Ne.symm separate)] using agreement slot old

end BeamcProofs.Opt.FullPassSound.Fold
