import BeamcProofs.Opt.Extracted.FactStackRuntime
import BeamcProofs.Opt.FullPassSound.Fold.ReferenceNumericTransfers
import BeamcProofs.Opt.FullPassSound.TypedWf

set_option Elab.async false
set_option maxHeartbeats 3000000

/-!
# `RuntimeReplayInputs.transfers` from the checks the pipeline already runs

`ReferenceTransferInput` has four fields. Two follow from facts already checked:

* `small`: `wf` accepts `ConstSmall dst _` only when `dst` is `Term` or `I64` (`wf.rs:392`;
  `RowTyped`, `wfTyped_of_check_program`).
* `checked`: a `Term` destination of an arithmetic row with a failure edge is lowered to
  `fixnumChecked` (`CoreToFullSsa.arith`), whose only successful result is a fixnum; the value
  read at any reachable state in scope of `dst` is the one its definition wrote
  (`reference_slot_write`).

The other two (`tupleFits`, `literalFits`: tuple arities below `2 ^ 32`) are not checked by `wf`
today; they stay as the premise `TupleAritiesFit` until `check_program` checks them.
-/

namespace BeamcProofs.Opt.Extracted.FactSoundness

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.Opt.FullPassSound (ProgramReachable)
open BeamcProofs.Opt.FullPassSound.Fold
open BeamcProofs.Opt.FullPassSound.Gvn
open Spec FullMachine FullSsa Extracted

local elab "coreLowering%" helper:ident : term => do
  let namespaceName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore namespaceName (namespaceName.append helper.getId))

/-- `is_term` answers `true` exactly on `Term`-typed values. -/
theorem is_term_type {f : ssa.SsaFunction} {v : ssa.ValId}
    (h : opt.facts.is_term f v = ok true) : f.val_types.val[v.val]? = some .Term := by
  unfold opt.facts.is_term at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  dsimp only at h
  split at h
  · obtain ⟨vt, hvt, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨range, value⟩ := vidx_ok _ _ _ hvt
    have index : i.val = v.val := by
      have cast : UScalar.cast .Usize v = i := Result.ok_injective hi
      rw [← cast]
      exact BeamcProofs.Ssa.cast_usize v
    rw [← index, List.getElem?_eq_getElem range, ← value]
    cases vt <;> simp_all
  · simp at h

/-- The tuple arities `ReferenceTransferInput` needs and `wf` does not check yet. -/
structure TupleAritiesFit (p : ssa.SsaProgram) : Prop where
  tuples : ∀ {fi : Usize} {f : ssa.SsaFunction}, p.functions.val[fi.val]? = some f →
    ∀ {row column : Nat} {block : ssa.SsaBlock} {dst : ssa.ValId}
      {elements : alloc.vec.Vec ssa.ValId} {needsCheck : Bool}, f.blocks.val[row]? = some block →
      block.instrs.val[column]? = some (.MakeTuple dst elements needsCheck) → elements.val.length < 2 ^ 32
  literals : ∀ {id : Nat} {elements : alloc.vec.Vec U32}, p.literals.val[id]? = some (.Tuple elements) →
    elements.val.length < 2 ^ 32

variable {World : Type} {program : Program} {runtime : Runtime World}

/-- `small`: `wf`'s `ConstSmall` row rule. -/
theorem const_small_type {p : ssa.SsaProgram} {fi : Usize} {f : ssa.SsaFunction}
    (structural : opt.wf.check_program p = ok (.Ok ())) (stored : p.functions.val[fi.val]? = some f)
    {row column : Nat} {block : ssa.SsaBlock} {dst : ssa.ValId} {n : I64}
    (atRow : f.blocks.val[row]? = some block)
    (atInstruction : block.instrs.val[column]? = some (.ConstSmall dst n)) :
    f.val_types.val[dst.val]? = some .Term ∨ f.val_types.val[dst.val]? = some .I64 := by
  have typed := ((SsaSym.wfTyped_of_check_program structural stored).2 row block atRow).1
    (.ConstSmall dst n) (List.mem_of_getElem? atInstruction)
  obtain ⟨t, intLike, has⟩ := typed
  rcases intLike with rfl | rfl
  · exact .inl has
  · exact .inr has

/-- `checked`: a successful checked `Term` arithmetic definition wrote a fixnum, and every value
of its destination in scope is that write. -/
theorem checked_term_fixnum {f : ssa.SsaFunction} {base : Nat} {code : ReferenceFunctionCode program f base}
    {fi : Usize} (verified : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    {row column : Nat} {block : ssa.SsaBlock} {dst lhs rhs : ssa.ValId} {op : I64Op}
    {exit : ssa.BlockId} {value : FullVal} (atRow : f.blocks.val[row]? = some block)
    (atInstruction : block.instrs.val[column]? = some (arithmeticInstruction op dst lhs rhs (some exit)))
    (term : opt.facts.is_term f dst = ok true)
    (realized : ReferenceSlotValues code runtime fi fi.val dst.val value) :
    ∃ z, factValue value = .int z ∧ fixMin ≤ z ∧ z ≤ fixMax := by
  obtain ⟨actual, _, lowered⟩ := code.instruction_at atRow atInstruction
  obtain ⟨fail, rfl⟩ := reference_arithmetic_body lowered
  have defines : dst ∈ verifierDestinations (arithmeticInstruction op dst lhs rhs (some exit)) := by
    cases op <;> exact List.mem_cons_self
  obtain ⟨before, _, _, _, operands, process, trace, _, _, _, reads, eval⟩ :=
    reference_slot_write (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) fits atRow
      atInstruction defines lowered rfl realized
  have rawFalse : (coreLowering% isI64) f dst = false := by
    show (match f.val_types.val[dst.val]? with | some .I64 => true | _ => false) = false
    rw [is_term_type term]
  simp only [rawFalse] at eval reads
  cases first : (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand code.entry.params.val lhs).read before.frame.regs with
  | none => simp [first] at reads
  | some a =>
    cases second : (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand code.entry.params.val rhs).read before.frame.regs with
    | none => simp [first, second] at reads
    | some b =>
      have arguments : operands = [a, b] := by simpa [first, second] using reads.symm
      subst arguments
      change Prim.eval runtime before.currentModule before.process (.fixnumChecked op) [a, b] =
        .values [value] process trace at eval
      rw [Prim.eval_fixnumChecked] at eval
      cases fast : fixnumArith op a b with
      | none => simp [fast] at eval
      | some result =>
        simp only [fast] at eval
        obtain ⟨x, y, rfl, rfl, rfl, -, -, -, -, lo, hi⟩ := fixnumArith_some fast
        cases eval
        exact ⟨_, rfl, lo, hi⟩

/-- **`transfers` without a trusted premise beyond tuple arities.** -/
theorem referenceTransferInput_of_checks {p : ssa.SsaProgram} {fi : Usize} {f : ssa.SsaFunction}
    {base : Nat} {code : ReferenceFunctionCode program f base}
    (structural : opt.wf.check_program p = ok (.Ok ())) (bounds : FactReadScope.IndexBounds p)
    (verified : ssa.verify.verify_code f = ok 0#u8) (arities : TupleAritiesFit p)
    (stored : p.functions.val[fi.val]? = some f) : ReferenceTransferInput code runtime fi p where
  small atRow atInstruction := const_small_type structural stored atRow atInstruction
  checked atRow atInstruction term realized :=
    checked_term_fixnum verified (bounds.instructions f (List.mem_of_getElem? stored)) atRow atInstruction
      term realized
  tupleFits atRow atInstruction := arities.tuples stored atRow atInstruction
  literalFits atLiteral := arities.literals atLiteral

/-- `RuntimeReplayInputs` with `transfers` discharged: what remains is per-function verification,
edge width, tuple arities, BIF destinations and boxed Float tests. -/
theorem RuntimeReplayInputs.of_checks {p : ssa.SsaProgram} {w : Slice witness.FuncFactsWitness}
    {facts : opt.facts.Facts}
    (structural : opt.wf.check_program p = ok (.Ok ())) (bounds : FactReadScope.IndexBounds p)
    (arities : TupleAritiesFit p)
    (verified : ∀ {fi : Usize} {f}, p.functions.val[fi.val]? = some f → ssa.verify.verify_code f = ok 0#u8)
    (edges : ∀ {fi : Usize} {f}, p.functions.val[fi.val]? = some f →
      ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (builtins : ∀ {fi : Usize} {f base} {code : ReferenceFunctionCode program f base},
      p.functions.val[fi.val]? = some f → BifDestinationFacts code runtime fi)
    (float : ∀ {run : opt.facts.CheckRun} {fi : Usize} {f base} {code : ReferenceFunctionCode program f base}
      {table : alloc.vec.Vec witness.ValFact}, CheckerRun p w run facts →
      p.functions.val[fi.val]? = some f → run.facts.vals.val[fi.val]? = some table →
      ∀ {row column : Nat} {block : ssa.SsaBlock} {dsts args fail},
        f.blocks.val[row]? = some block →
        block.instrs.val[column]? = some (.Prim dsts (.TypeTest .Float) args fail) →
        FloatTestOperandIsBoxed code runtime row column args table) :
    RuntimeReplayInputs p w facts runtime program where
  verified := verified
  edges := edges
  transfers stored := referenceTransferInput_of_checks structural bounds (verified stored) arities stored
  builtins := builtins
  float := float

end BeamcProofs.Opt.Extracted.FactSoundness
