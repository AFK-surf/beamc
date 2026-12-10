import BeamcProofs.Opt.FullPassSound.Fold.EdgeUse
import BeamcProofs.Opt.FullPassSound.Gvn.ScopedExecution

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted
open Extracted.CoreToFullSsa (blockPc operand slot)
open Gvn

private theorem i64_eq_of_toInt_eq {left right : Int64} (same : left.toInt = right.toInt) :
    left = right := by
  simpa only [Int64.ofInt_toInt] using congrArg Int64.ofInt same

def comparisonOp (equality boxed : Bool) : Prim :=
  if boxed then
    if equality then .cmpI64EqTerm else .cmpI64LtTerm
  else if equality then .cmpI64Eq else .cmpI64Lt

local elab "coreLowering%" helper:ident : term => do
  let moduleName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))

theorem lower_integer_comparison {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {dst lhs rhs : ssa.ValId} {equality : Bool} {link : CoreToFullSsa.Link} {actual : Block}
    (compiled : CoreToFullSsa.instr f base entry (if equality then .CmpEq dst lhs rhs else .CmpLt dst lhs rhs)
      link = some actual) :
    ∃ boxed, actual = .prim ⟨comparisonOp equality boxed, [operand entry lhs, operand entry rhs],
      [slot entry dst], none⟩ := by
  cases equality <;> simp only [CoreToFullSsa.instr, Bool.false_eq_true, ↓reduceIte] at compiled
  all_goals split at compiled
  all_goals try solve | cases compiled
  all_goals
    cases ty : (coreLowering% valueType) f dst with
    | none => simp [ty, CoreToFullSsa.intComparison] at compiled
    | some result =>
      cases result <;> simp only [ty, CoreToFullSsa.intComparison, Bool.false_eq_true, ↓reduceIte,
        Option.map_some, Option.map_none, reduceCtorEq] at compiled
      all_goals first
        | exact ⟨true, (Option.some.inj compiled).symm⟩
        | exact ⟨false, (Option.some.inj compiled).symm⟩

/-- The comparison that produced the branch bit can be evaluated on the
operand values still present at the branch point. -/
theorem cached_comparison_values {runtime : Runtime World} {caller : Nat} {regs : RegFile}
    {condition : Nat} {left right : Operand} {equality boxed taken : Bool}
    (available : Available runtime caller regs condition (comparisonOp equality boxed) [left, right])
    (conditionRead : regs condition = some (.bool taken)) :
    ∃ x y : Int64, left.read regs = some (.i64 x) ∧ right.read regs = some (.i64 y) ∧
      taken = if equality then decide (x.toInt = y.toInt) else decide (x.toInt < y.toInt) := by
  obtain ⟨inputs, value, process, read, recorded, executed⟩ := available.result
  have result := Option.some.inj (recorded.symm.trans conditionRead)
  subst value
  cases observedLeft : left.read regs with
  | none =>
    simp [observedLeft] at read
  | some a =>
    cases observedRight : right.read regs with
    | none =>
      simp [observedLeft, observedRight] at read
    | some b =>
      have readInputs : inputs = [a, b] := by simpa [observedLeft, observedRight] using read.symm
      subst inputs
      cases boxed <;> cases equality <;> cases a <;> try solve | cases executed
      all_goals
        cases b <;> try solve | cases executed
      case false.false.i64.i64 x y =>
        have bit : decide (x < y) = taken := by simpa [comparisonOp, Prim.eval] using executed
        exact ⟨x, y, rfl, rfl, bit.symm⟩
      case false.true.i64.i64 x y =>
        have bit : (x == y) = taken := by simpa [comparisonOp, Prim.eval] using executed
        refine ⟨x, y, rfl, rfl, ?_⟩
        by_cases same : x = y
        · subst y
          simpa using bit.symm
        · have unequal : x.toInt ≠ y.toInt := fun h => same (i64_eq_of_toInt_eq h)
          have absent : (x == y) = false := by
            cases test : x == y
            · rfl
            · exact False.elim (same (beq_iff_eq.mp test))
          rw [absent] at bit
          simpa [unequal] using bit.symm

/-- Use the verifier's actual write site for the condition to retain the
operands of its original comparison at this terminator. -/
theorem comparison_at_branch {program : Program} {f : ssa.SsaFunction}
    {base : Nat} {repRow repIndex : U32} {block : ssa.SsaBlock}
    {condition : ssa.ValId} {source : ssa.SsaInstr} {body : PrimBlock}
    {runtime : Runtime World} {process : Process World} {args : List FullVal}
    {callers : List Continuation} {state : State World}
    (code : ReferenceFunctionCode program f base)
    (accepted : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments f = ok g → g.slist.val.length < 2 ^ 32)
    (rowAt : f.blocks.val[repRow.val]? = some block)
    (sourceAt : block.instrs.val[repIndex.val]? = some source)
    (lowered : CoreToFullSsa.instr f base code.entry.params.val source code.link = some (.prim body))
    (writes : condition ∈ verifierDestinations source)
    (stored : body.replacements = [slot code.entry.params.val condition])
    (quiet : body.op.valueNumberable = true)
    (reads : ReadsVerifierOperands source code.entry.params.val body.args)
    (scope : ReferenceValueInScope code condition state.frame.point.pc)
    (history : ReferenceRun code.cfg runtime program process args callers state) :
    Available runtime state.currentModule state.frame.regs (slot code.entry.params.val condition)
      body.op body.args := by
  obtain ⟨writer, actualWriter, dominates⟩ := scope
  have continuation := ReferenceWriteSite.instruction (base := base) rowAt sourceAt writes
  have atWriter := actualWriter.unique (verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify accepted) fits) continuation
  have later := instruction_continuation_after_base (base := base) (index := repIndex.val)
    (List.getElem?_eq_some_iff.mp rowAt).1
  rw [atWriter] at dominates
  exact code.cached_at_dominated_use (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify accepted) fits edgesFit rowAt sourceAt lowered writes stored quiet reads
    (dominates.resolve_left (Nat.ne_of_lt later).symm) history

end BeamcProofs.Opt.FullPassSound.Fold
