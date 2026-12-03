import BeamcProofs.Opt.Extracted.UnboxScalarEmit

namespace BeamcProofs.Opt.Extracted.UnboxScalar

open Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open ProgramSimulation ForwardRewrite
open Lean

local macro "unfold_bridge " field:ident : tactic =>
  let actual := mkIdent (mkPrivateNameCore `BeamcProofs.Opt.Extracted.CoreToFullSsa
    (`BeamcProofs.Opt.Extracted.CoreToFullSsa ++ field.getId))
  `(tactic| unfold $actual:ident)

variable {World : Type}

def binaryInstruction (op : I64Op) (dst lhs rhs : ssa.ValId) : ssa.SsaInstr :=
  match op with
  | .add => .Add dst lhs rhs none
  | .sub => .Sub dst lhs rhs none
  | .mul => .Mul dst lhs rhs none

theorem arithmeticRow_eq (op : U8) (dst lhs rhs : ssa.ValId) :
    arithmeticRow op dst lhs rhs = binaryInstruction (SpecLoop.arithmeticOp op) dst lhs rhs := by
  by_cases add : op = 0#u8
  · simp [arithmeticRow, SpecLoop.arithmeticOp, binaryInstruction, add]
  · by_cases sub : op = 1#u8 <;> simp [arithmeticRow, SpecLoop.arithmeticOp, binaryInstruction, add, sub]

theorem raw_arithmetic_projection {f : ssa.SsaFunction} (base : Nat) (entry : List ssa.ValId)
    (link : CoreToFullSsa.Link) (op : I64Op) {dst lhs rhs : ssa.ValId}
    (typed : f.val_types.val[dst.val]? = some .I64) :
    CoreToFullSsa.instr f base entry (binaryInstruction op dst lhs rhs) link =
      some (.prim ⟨.checkedI64 op, [CoreToFullSsa.operand entry lhs, CoreToFullSsa.operand entry rhs],
        [CoreToFullSsa.slot entry dst], none⟩) := by
  cases op <;>
    change some (Block.prim ⟨(if (match f.val_types.val[dst.val]? with
      | some .I64 => true | _ => false) = true then _ else _), _, _, none⟩) = _ <;>
    rw [typed] <;> rfl

theorem boxed_arithmetic_projection {f : ssa.SsaFunction} (base : Nat) (entry : List ssa.ValId)
    (link : CoreToFullSsa.Link) (op : I64Op) {dst lhs rhs : ssa.ValId}
    (typed : f.val_types.val[dst.val]? = some .Term) :
    CoreToFullSsa.instr f base entry (binaryInstruction op dst lhs rhs) link =
      some (.prim ⟨SpecLoop.boxedOp op, [CoreToFullSsa.operand entry lhs, CoreToFullSsa.operand entry rhs],
        [CoreToFullSsa.slot entry dst], none⟩) := by
  cases op <;>
    change some (Block.prim ⟨(if (match f.val_types.val[dst.val]? with
      | some .I64 => true | _ => false) = true then _ else _), _, _, none⟩) = _ <;>
    rw [typed] <;> rfl

theorem raw_const_projection {f : ssa.SsaFunction} (base : Nat) (entry : List ssa.ValId)
    (link : CoreToFullSsa.Link) {dst : ssa.ValId} (n : I64)
    (typed : f.val_types.val[dst.val]? = some .I64) :
    CoreToFullSsa.instr f base entry (.ConstSmall dst n) link =
      some (.prim ⟨.move, [.constant (.i64 (Int64.ofInt n.val))], [CoreToFullSsa.slot entry dst], none⟩) := by
  simp only [CoreToFullSsa.instr]
  unfold_bridge smallValue
  unfold_bridge valueType
  rw [typed]
  rfl

theorem boxed_arithmetic_step {runtime : Runtime World} {program : Program} {s : State World}
    {op : I64Op} {lhs rhs : Operand} {dst : Nat} {a b : Int64}
    (code : CoreToFullSsa.codeAt program s =
      some (.prim ⟨SpecLoop.boxedOp op, [lhs, rhs], [dst], none⟩))
    (left : lhs.read s.frame.regs = some (.int a.toInt)) (right : rhs.read s.frame.regs = some (.int b.toInt)) :
    Specret.ReplayStep runtime program s (s.advance.withRegs
      (s.frame.regs.write dst (.int (op.eval a.toInt b.toInt)))) :=
  Specret.ReplayStep.primitive (args := [.int a.toInt, .int b.toInt])
    (values := [.int (op.eval a.toInt b.toInt)]) code (by simp [left, right])
    (SpecLoop.boxed_arithmetic _ _ _ _ _ _) rfl

theorem match_pure {runtime : Runtime World} {source target : Program}
    {s t s' t' : State World} {related : State World → State World → Prop}
    (left : Specret.ReplayStep runtime source s s')
    (right : Specret.ReplayStep runtime target t t') (joined : related s' t') :
    MatchStep (step runtime source) related s (step runtime target t) := by
  obtain ⟨a, sourceStep, sourceHidden⟩ := left.transition
  obtain ⟨b, targetStep, targetHidden⟩ := right.transition
  rw [targetStep]
  exact ⟨a, s', by simpa only [List.append_nil] using Steps.next sourceStep (.refl s'),
    sourceHidden.trans targetHidden.symm, joined⟩

/-- An accepted arithmetic step can be replayed silently in the raw register
file. When its box executes, the original boxed arithmetic produces the
same integer, using the interval justified by the actual selection. -/
theorem box_selected_result {runtime : Runtime World} {source target : Program}
    {s t : State World} {related : State World → State World → Prop}
    {facts : opt.facts.Facts} {fi : Usize} {op : U8} {left right : ssa.ValId}
    (checked : ArithmeticFacts facts fi op left right) {a b : Int64}
    (leftLower : checked.leftRange.1.val ≤ a.toInt) (leftUpper : a.toInt ≤ checked.leftRange.2.val)
    (rightLower : checked.rightRange.1.val ≤ b.toInt) (rightUpper : b.toInt ≤ checked.rightRange.2.val)
    {lhs rhs operand : Operand} {srcSlot dstSlot : Nat}
    (sourceCode : CoreToFullSsa.codeAt source s =
      some (.prim ⟨SpecLoop.boxedOp (SpecLoop.arithmeticOp op), [lhs, rhs], [srcSlot], none⟩))
    (targetCode : CoreToFullSsa.codeAt target t = some (.prim ⟨.boxI64, [operand], [dstSlot], none⟩))
    (readLeft : lhs.read s.frame.regs = some (.int a.toInt))
    (readRight : rhs.read s.frame.regs = some (.int b.toInt))
    (readResult : operand.read t.frame.regs =
      some (.i64 (Int64.ofInt ((SpecLoop.arithmeticOp op).eval a.toInt b.toInt))))
    (joined : let result := .int ((SpecLoop.arithmeticOp op).eval a.toInt b.toInt)
      related (s.advance.withRegs (s.frame.regs.write srcSlot result))
        (t.advance.withRegs (t.frame.regs.write dstSlot result))) :
    MatchStep (step runtime source) related s (step runtime target t) := by
  have bounds := checked.bounds leftLower leftUpper rightLower rightUpper
  have strict : -(2 ^ 63 : Int) ≤ (SpecLoop.arithmeticOp op).eval a.toInt b.toInt ∧
      (SpecLoop.arithmeticOp op).eval a.toInt b.toInt < 2 ^ 63 := by
    rw [Int64.toInt_minValue, Int64.toInt_maxValue] at bounds
    change -(2 ^ 63 : Int) ≤ _ ∧ _ ≤ 2 ^ 63 - 1 at bounds
    omega
  have boxed := SpecLoop.box_step (runtime := runtime) targetCode readResult
  rw [Int64.toInt_ofInt_of_le strict.1 strict.2] at boxed
  exact match_pure (boxed_arithmetic_step sourceCode readLeft readRight) boxed joined

end BeamcProofs.Opt.Extracted.UnboxScalar
