import BeamcProofs.Spec.FullSsaSpec

/-! # TYPETEST-OPERAND, SSA half (P4): the SSA type tests answer as `TypeTest.check`

The source half (#1843) made `TypeTest.check` total on an operand that is not a term
(`FullVal.typeTestOperand`: a raw `.bool` / `.i64` / `.f64`, a match context, a raw stacktrace):
every test but `nativeRecord` / `recordAccessible` / `testArity` answers `false` there
(`TypeTest.nonTermAnswer`). The SSA type tests (`ExtPrim.isAtom` / `isTuple` / `isMap` /
`isCons` / `isNil`, `Prim.isFloat`) answer on every value, and on every value — a term or not —
their answer is `TypeTest.check`'s for the matching test. So the two semantics agree on every
operand, terms and non-terms alike, and no exclusion of raw register values is needed for the
type tests.

The term consumers (`Comparison.test` / `FullVal.exactEq` / `compareTerm`, `FullPrim.lean`) are one
function on both sides: `ExtPrim.comparison` and `ExtPrim.reference` call the source's own. A raw
register value can reach a type test or `Prim.Cmp` (wf fixes only result types), and there both
sides apply the same function to the same value and give the same answer; whether production
answers alike on raw words is the SSA-to-Mach checker's (`W_TYPE_SET` holds for represented term
words, `ReprRules/TypeShape.lean`). So with these lemmas no SSA half of TYPETEST-OPERAND remains
(the row is removed).
-/

namespace BeamcProofs.Spec.FullSsa

open FullMachine

variable {World : Type}

theorem check_atom (v : FullVal) :
    TypeTest.check .atom [v] = some (match v with | .atom _ => true | _ => false) := by
  cases v <;> first | rfl | simp [TypeTest.check, TypeTest.nonTermAnswer, FullVal.typeTestOperand]

theorem check_tuple (v : FullVal) :
    TypeTest.check .tuple [v] = some (match v with | .tuple _ => true | _ => false) := by
  cases v <;> first | rfl | simp [TypeTest.check, TypeTest.nonTermAnswer, FullVal.typeTestOperand]

theorem check_map (v : FullVal) :
    TypeTest.check .map [v] = some (match v with | .map _ => true | _ => false) := by
  cases v <;> first | rfl | simp [TypeTest.check, TypeTest.nonTermAnswer, FullVal.typeTestOperand]

theorem check_nonEmptyList (v : FullVal) :
    TypeTest.check .nonEmptyList [v] = some (match v with | .cons _ _ => true | _ => false) := by
  cases v <;> first | rfl | simp [TypeTest.check, TypeTest.nonTermAnswer, FullVal.typeTestOperand]

theorem check_nil (v : FullVal) :
    TypeTest.check .nil [v] = some (match v with | .nil => true | _ => false) := by
  cases v <;> first | rfl | simp [TypeTest.check, TypeTest.nonTermAnswer, FullVal.typeTestOperand]

theorem check_float (v : FullVal) :
    TypeTest.check .float [v] = some (match v with | .floatBits _ => true | _ => false) := by
  cases v <;> first | rfl | simp [TypeTest.check, TypeTest.nonTermAnswer, FullVal.typeTestOperand]

/-- **`ExtPrim.isAtom` answers as `TypeTest.check .atom`**, on every operand. -/
theorem isAtom_check (runtime : Runtime World) (caller : Nat) (process : Process World)
    (v : FullVal) : ∃ b, ExtPrim.eval runtime caller process .isAtom [v] =
      .values [.bool b] process ∧ TypeTest.check .atom [v] = some b :=
  ⟨_, rfl, check_atom v⟩

/-- **`ExtPrim.isTuple` answers as `TypeTest.check .tuple`**, on every operand. -/
theorem isTuple_check (runtime : Runtime World) (caller : Nat) (process : Process World)
    (v : FullVal) : ∃ b, ExtPrim.eval runtime caller process .isTuple [v] =
      .values [.bool b] process ∧ TypeTest.check .tuple [v] = some b :=
  ⟨_, rfl, check_tuple v⟩

/-- **`ExtPrim.isMap` answers as `TypeTest.check .map`**, on every operand. -/
theorem isMap_check (runtime : Runtime World) (caller : Nat) (process : Process World)
    (v : FullVal) : ∃ b, ExtPrim.eval runtime caller process .isMap [v] =
      .values [.bool b] process ∧ TypeTest.check .map [v] = some b :=
  ⟨_, rfl, check_map v⟩

/-- **`ExtPrim.isCons` answers as `TypeTest.check .nonEmptyList`**, on every operand. -/
theorem isCons_check (runtime : Runtime World) (caller : Nat) (process : Process World)
    (v : FullVal) : ∃ b, ExtPrim.eval runtime caller process .isCons [v] =
      .values [.bool b] process ∧ TypeTest.check .nonEmptyList [v] = some b :=
  ⟨_, rfl, check_nonEmptyList v⟩

/-- **`ExtPrim.isNil` answers as `TypeTest.check .nil`**, on every operand. -/
theorem isNil_check (runtime : Runtime World) (caller : Nat) (process : Process World)
    (v : FullVal) : ∃ b, ExtPrim.eval runtime caller process .isNil [v] =
      .values [.bool b] process ∧ TypeTest.check .nil [v] = some b :=
  ⟨_, rfl, check_nil v⟩

/-- **`Prim.isFloat` answers as `TypeTest.check .float`**, on every operand (boxed or raw
result, `FullVal.ofBool boxed`). -/
theorem isFloat_check (runtime : Runtime World) (caller : Nat) (process : Process World)
    (boxed : Bool) (v : FullVal) : ∃ b, Prim.eval runtime caller process (.isFloat boxed) [v] =
      .values [FullVal.ofBool boxed b] process ∧ TypeTest.check .float [v] = some b := by
  refine ⟨match v with | .floatBits _ => true | _ => false, ?_, check_float v⟩
  cases v <;> rfl

end BeamcProofs.Spec.FullSsa
