import BeamcProofs.Opt.FullPassSound.Fold.FactUpdates
import BeamcProofs.Opt.FullPassSound.Gvn.ActivationHistory
import BeamcProofs.Opt.FactsCheck.Base

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (operand)
open FactsProofs (gamma)

/-- The runtime meaning of a source value is its value in a reachable
activation at a verified dominated read. -/
def ReferenceSlotValues {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) (runtime : Runtime World) (fi : Usize) :
    Nat → Nat → FullVal → Prop :=
  fun function index value => function = fi.val ∧
    ∃ (id : ssa.ValId) (initial : Process World) (args : List FullVal)
      (callers : List Continuation) (state : State World),
      id.val = index ∧ ProgramReachable runtime program state ∧
      ReachableReferenceRun code.cfg runtime program initial args callers state ∧
      ReferenceValueInScope code id state.frame.point.pc ∧
      (operand code.entry.params.val id).read state.frame.regs = some value

/-- Reading the actual table gives the certified fact for the reference
value. The production default for a missing table slot has no restriction. -/
theorem reference_slot_fact {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {runtime : Runtime World}
    {fi : Usize} {facts : opt.facts.Facts} {table : alloc.vec.Vec witness.ValFact}
    (known : ValueFacts (ReferenceSlotValues code runtime fi) facts.vals)
    (stored : facts.vals.val[fi.val]? = some table)
    {state : State World} {initial : Process World} {args : List FullVal}
    {callers : List Continuation}
    (reachable : ProgramReachable runtime program state)
    (history : ReachableReferenceRun code.cfg runtime program initial args callers state)
    {id : ssa.ValId} (scope : ReferenceValueInScope code id state.frame.point.pc)
    {value : FullVal} (read : (operand code.entry.params.val id).read state.frame.regs = some value)
    {fact : witness.ValFact}
    (gets : opt.facts.get table.deref id = ok fact) :
    gamma fact (factValue value) := by
  rw [FactsCheckProofs.get_eq, FactsCheckProofs.deref_val, FactsCheckProofs.getP,
    List.getD_eq_getElem?_getD] at gets
  have valueAt : ReferenceSlotValues code runtime fi fi.val id.val value :=
    ⟨rfl, id, initial, args, callers, state, rfl, reachable, history, scope, read⟩
  cases target : table.val[id.val]? with
  | none =>
    rw [target] at gets
    cases Result.ok_injective gets
    trivial
  | some found =>
    rw [target] at gets
    cases Result.ok_injective gets
    exact known stored target valueAt

end BeamcProofs.Opt.FullPassSound.Fold
