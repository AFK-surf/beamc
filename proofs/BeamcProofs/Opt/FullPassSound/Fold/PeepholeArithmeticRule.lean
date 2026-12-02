import BeamcProofs.Opt.FullPassSound.Fold.PeepholeArithmetic
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeOperand

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open Spec (I64Op)

def arithmeticInstruction : I64Op → ssa.ValId → ssa.ValId → ssa.ValId → ssa.SsaInstr
  | .add, dst, lhs, rhs => .Add dst lhs rhs none
  | .sub, dst, lhs, rhs => .Sub dst lhs rhs none
  | .mul, dst, lhs, rhs => .Mul dst lhs rhs none

/-- When the actual production range and operand conversions succeed, the
emitted suffix in the real Peephole body is the raw operation and its box.
The preceding conversions account for any inserted operand constants. -/
theorem peephole_arithmetic_emission {op : I64Op} {f middle converted updated : ssa.SsaFunction}
    {facts middleFacts convertedFacts updatedFacts : opt.facts.Facts} {fi : Usize}
    {initial final : opt.fold.PeepholeState} {lits : Slice ssa.LitNode}
    {dst lhs rhs left right x y : ssa.ValId} {a b c d low high : I64}
    {firstOrigins secondOrigins : alloc.vec.Vec opt.fold.Origin}
    {out firstCode secondCode result : alloc.vec.Vec ssa.SsaInstr}
    (remapped : opt.ir.instr_subst_uses (arithmeticInstruction op dst lhs rhs) initial.subst.deref =
      ok (arithmeticInstruction op dst left right))
    (typed : opt.fold.ty f dst = ok .Term)
    (leftFact : opt.facts.Facts.val facts fi left = ok (.SmallInt a b))
    (rightFact : opt.facts.Facts.val facts fi right = ok (.SmallInt c d))
    (interval : opt.facts.arith_interval (i64ArithmeticCode op) (a, b) (c, d) = ok (some (low, high)))
    (operands : ∃ ox oy,
      opt.fold.origin initial.origins.deref left = ok ox ∧
      opt.fold.origin initial.origins.deref right = ok oy ∧
      opt.fold.arith_origin_available ox = ok true ∧ opt.fold.arith_origin_available oy = ok true)
    (leftOperand : opt.fold.int_operand f facts fi initial.origins out left =
      ok (some x, middle, middleFacts, firstOrigins, firstCode))
    (rightOperand : opt.fold.int_operand middle middleFacts fi firstOrigins firstCode right =
      ok (some y, converted, convertedFacts, secondOrigins, secondCode))
    (run : opt.fold.peephole_instr f facts fi lits (arithmeticInstruction op dst lhs rhs) initial out =
      ok (updated, updatedFacts, final, result)) :
    ∃ rb temp stored,
      opt.facts.arith_proven_small (i64ArithmeticCode op) (.SmallInt a b) (.SmallInt c d) = ok rb ∧
      opt.rewrite.new_val converted convertedFacts fi .I64 (rb.getD .Any) = ok (temp, updated, updatedFacts) ∧
      opt.fold.set_origin secondOrigins temp .Unknown = ok stored ∧
      opt.fold.set_origin stored dst (.Boxed temp) = ok final.origins ∧ final.subst = initial.subst ∧
      result.val = secondCode.val ++ [arithmeticInstruction op temp x y, .BoxI64 dst temp] := by
  obtain ⟨ox, oy, leftOrigin, rightOrigin, oxKnown, oyKnown⟩ := operands
  simp only [opt.fold.peephole_instr, remapped, bind_ok] at run
  have intLeft : opt.fold.is_int facts fi left = ok true := by
    simp [opt.fold.is_int, leftFact, FactsProofs.int_range_eq, bind_ok, core.option.Option.is_some]
  have intRight : opt.fold.is_int facts fi right = ok true := by
    simp [opt.fold.is_int, rightFact, FactsProofs.int_range_eq, bind_ok, core.option.Option.is_some]
  have tx : ssa.ValType.Insts.CoreCmpPartialEqValType.eq .Term .Term = ok true := by
    simp [ssa.ValType.Insts.CoreCmpPartialEqValType.eq]
  cases op <;> simp only [i64ArithmeticCode] at interval
  all_goals simp [arithmeticInstruction, i64ArithmeticCode, opt.fold.arith_op, typed,
    tx, intLeft, intRight, leftFact, rightFact, FactsProofs.int_range_eq, bind_ok,
    interval, core.option.Option.is_some, leftOrigin, rightOrigin, oxKnown, oyKnown,
    leftOperand, rightOperand] at run ⊢
  all_goals
    rw [bind_eq_ok] at run
    obtain ⟨rb, found, run⟩ := run
    cases rb
    all_goals
      simp only [bind_ok] at run
      rw [bind_eq_ok] at run
      obtain ⟨⟨temp, fn, newFacts⟩, allocated, run⟩ := run
      rw [bind_eq_ok] at run
      obtain ⟨⟨nextFn, nextFacts, nextIns, nextCode, nextOrigins⟩, path, run⟩ := run
      change Std.bind (alloc.vec.Vec.push secondCode _) _ = _ at path
      rw [bind_eq_ok] at path
      obtain ⟨written, appendRaw, path⟩ := path
      rw [bind_eq_ok] at path
      obtain ⟨stored, storedTemp, path⟩ := path
      rw [bind_eq_ok] at path
      obtain ⟨origins, storedBox, path⟩ := path
      cases Result.ok_injective path
      change Std.bind (ok (fn, newFacts, ssa.SsaInstr.BoxI64 dst temp, nextCode,
        initial.subst, nextOrigins, true)) _ = _ at run
      rw [bind_ok] at run
      change Std.bind (alloc.vec.Vec.push nextCode (.BoxI64 dst temp)) _ = _ at run
      rw [bind_eq_ok] at run
      obtain ⟨out, appendBox, run⟩ := run
      cases Result.ok_injective run
      refine ⟨_, found, temp, allocated, stored, storedTemp, storedBox, rfl, ?_⟩
      rw [push_ok _ _ _ appendBox, push_ok _ _ _ appendRaw, List.append_assoc]
      rfl

/-- The production arithmetic expansion has at most four instructions:
up to two operand constants, the arithmetic instruction, and the box. -/
theorem peephole_arithmetic_chunk {op : I64Op} {dst left right temp : ssa.ValId}
    {f middle converted : ssa.SsaFunction} {facts middleFacts convertedFacts : opt.facts.Facts}
    {fi : Usize} {initial firstOrigins secondOrigins : alloc.vec.Vec opt.fold.Origin}
    {original intermediateCode convertedCode result : alloc.vec.Vec ssa.SsaInstr}
    {lhs rhs : ssa.ValId}
    (leftConversion : PeepholeIntegerOperand f facts fi initial original lhs (some left)
      middle middleFacts firstOrigins intermediateCode)
    (rightConversion : PeepholeIntegerOperand middle middleFacts fi firstOrigins intermediateCode rhs
      (some right) converted convertedFacts secondOrigins convertedCode)
    (emitted : result.val = convertedCode.val ++ [arithmeticInstruction op temp left right, .BoxI64 dst temp]) :
    ∃ code, result.val = original.val ++ code ∧ code.length ≤ 4 := by
  obtain ⟨_, a, aEq, aLen⟩ := leftConversion.function_fields
  obtain ⟨_, b, bEq, bLen⟩ := rightConversion.function_fields
  refine ⟨a ++ b ++ [arithmeticInstruction op temp left right, .BoxI64 dst temp], ?_, ?_⟩
  · rw [emitted, bEq, aEq, ← List.append_assoc, ← List.append_assoc]
  · simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
    omega

end BeamcProofs.Opt.FullPassSound.Fold
