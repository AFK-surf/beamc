import BeamcProofs.Opt.FullPassSound.Fold.Instructions
import BeamcProofs.Opt.FullPassSound.Fold.ReferenceRules

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok cast_usize)
open Spec Extracted

/-- Keep the operand facts checked by the actual materializer. Raw arithmetic
has a separate result-type test. Only guarded arithmetic can reach the
materializer after the overflow check has been discharged. -/
inductive MaterializationGuard (f : ssa.SsaFunction) (fi : Usize) (facts : opt.facts.Facts) :
    ssa.SsaInstr → Prop
  | box {dst src} : MaterializationGuard f fi facts (.BoxI64 dst src)
  | unbox {dst src exit} : opt.fold.is_int facts fi src = ok true →
      MaterializationGuard f fi facts (.UnboxI64 dst src exit)
  | comparison {dst lhs rhs} (equality : Bool) :
      MaterializationGuard f fi facts (if equality then .CmpEq dst lhs rhs else .CmpLt dst lhs rhs)
  | arithmetic {dst lhs rhs} (op : I64Op) :
      f.val_types.val[dst.val]? = some .I64 ∨
        (opt.fold.is_int facts fi lhs = ok true ∧ opt.fold.is_int facts fi rhs = ok true) →
      MaterializationGuard f fi facts (arithmeticInstruction op dst lhs rhs none)

private theorem materialization_arithmetic_test {f : ssa.SsaFunction} {fi : Usize}
    {facts : opt.facts.Facts} {dst lhs rhs found : ssa.ValId} {op : I64Op}
    (tested : (do
      let ty ← opt.fold.ty f dst
      let raw ← match ty with
        | .Term => ok false
        | .I64 => ok true
        | .F64 => ok false
        | .Bool => ok false
        | .RawHeapPtr => ok false
      let enabled ← if raw then ok true else do
        let left ← opt.fold.is_int facts fi lhs
        if left then opt.fold.is_int facts fi rhs else ok false
      ok (some dst, enabled) : Result (Option ssa.ValId × Bool)) = ok (some found, true)) :
    MaterializationGuard f fi facts (arithmeticInstruction op dst lhs rhs none) := by
  rw [bind_eq_ok] at tested
  obtain ⟨ty, selected, tested⟩ := tested
  have atDst : f.val_types.val[dst.val]? = some ty := by
    simp only [opt.fold.ty, lift, bind_ok] at selected
    simpa only [cast_usize] using vector_index.mp selected
  refine .arithmetic op ?_
  cases ty
  case I64 => exact .inl atDst
  all_goals
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, bind_eq_ok] at tested
    obtain ⟨enabled, ⟨allowedLeft, first, second⟩, finish⟩ := tested
    have enabledTrue : enabled = true := (Prod.mk.inj (Result.ok_injective finish)).2
    rw [enabledTrue] at second
    cases allowedLeft
    · cases Result.ok_injective second
    · exact .inr ⟨first, second⟩

/-- Every emitted constant comes from an instruction whose concrete scan
returned an enabled guard. -/
theorem materialization_guard {f : ssa.SsaFunction} {fi : Usize} {facts : opt.facts.Facts}
    {instruction constant : ssa.SsaInstr}
    (materialized : opt.fold.materialize_constant f fi facts instruction = ok (some constant)) :
    MaterializationGuard f fi facts instruction := by
  unfold opt.fold.materialize_constant at materialized
  rw [bind_eq_ok] at materialized
  obtain ⟨⟨destination, enabled⟩, checked, produced⟩ := materialized
  cases enabled
  · cases Result.ok_injective produced
  cases destination with
  | none => cases Result.ok_injective produced
  | some destination =>
    cases instruction <;> try solve | cases Result.ok_injective checked
    case BoxI64 => exact .box
    case UnboxI64 dst src exit =>
      change Std.bind (opt.fold.is_int facts fi src) (fun allowed => ok (some dst, allowed)) =
        ok (some destination, true) at checked
      rw [bind_eq_ok] at checked
      obtain ⟨allowed, isInt, checked⟩ := checked
      have yes := (Prod.mk.inj (Result.ok_injective checked)).2
      exact .unbox (yes ▸ isInt)
    case CmpEq => exact .comparison true
    case CmpLt => exact .comparison false
    case' Add dst lhs rhs exit =>
      cases exit <;> try solve | cases Result.ok_injective checked
      exact materialization_arithmetic_test (op := .add) checked
    case' Sub dst lhs rhs exit =>
      cases exit <;> try solve | cases Result.ok_injective checked
      exact materialization_arithmetic_test (op := .sub) checked
    case' Mul dst lhs rhs exit =>
      cases exit <;> try solve | cases Result.ok_injective checked
      exact materialization_arithmetic_test (op := .mul) checked

/-- The actual Fold composition either checks the original instruction or
checks it after production has proved its overflow edge unnecessary. -/
theorem fold_materialization_guard {f : ssa.SsaFunction} {fi : Usize} {facts : opt.facts.Facts}
    {instruction constant : ssa.SsaInstr} {dst : ssa.ValId} {fact : witness.ValFact}
    (folded : opt.fold.fold_instr f fi facts instruction = ok (some constant))
    (literal : ConstantFromFact dst fact constant) :
    ∃ checked, (checked = instruction ∨ ClearedOverflow fi facts instruction checked) ∧
      MaterializationGuard f fi facts checked := by
  unfold opt.fold.fold_instr at folded
  rw [bind_eq_ok] at folded
  obtain ⟨candidate, safe, folded⟩ := folded
  cases candidate with
  | none => exact ⟨instruction, .inl rfl, materialization_guard folded⟩
  | some checked =>
    have removed := without_overflow_sound safe
    change Std.bind (opt.fold.materialize_constant f fi facts checked) _ = _ at folded
    rw [bind_eq_ok] at folded
    obtain ⟨candidate, emitted, folded⟩ := folded
    cases candidate with
    | some result =>
      cases Option.some.inj (Result.ok_injective folded)
      exact ⟨checked, .inr removed, materialization_guard emitted⟩
    | none =>
      have same : checked = constant := Option.some.inj (Result.ok_injective folded)
      subst constant
      cases removed <;> cases literal

end BeamcProofs.Opt.FullPassSound.Fold
