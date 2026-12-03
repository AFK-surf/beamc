import BeamcProofs.Opt.FullPassSound.Fold.ConstantTransfer
import BeamcProofs.Opt.FullPassSound.Fold.ArithmeticTransfer

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open Spec
open FactsProofs (gamma)

theorem transfer_box_i64 {realized : Nat → Nat → FullVal → Prop} {fi : Usize}
    {f : ssa.SsaFunction} {lits : Slice ssa.LitNode} {vals : Slice witness.ValFact}
    {rets : Slice (alloc.vec.Vec witness.ValFact)} {dst src : ssa.ValId}
    {destinations : alloc.vec.Vec ssa.ValId} {results : alloc.vec.Vec witness.ValFact}
    (defines : opt.ir.instr_defs (.BoxI64 dst src) (alloc.vec.Vec.new ssa.ValId) = ok destinations)
    (learns : opt.facts.transfer f lits (.BoxI64 dst src) vals rets
      (alloc.vec.Vec.new witness.ValFact) = ok results)
    (correct : ∀ {fact value}, opt.facts.get vals src = ok fact →
      realized fi.val dst.val value → gamma fact (factValue value)) :
    TransferFacts realized fi destinations results := by
  simp only [opt.facts.transfer] at learns
  rw [bind_eq_ok] at learns
  obtain ⟨sourceFact, fromSlot, learns⟩ := learns
  simp only [FactsProofs.int_range_eq, bind_ok] at learns
  cases sourceFact <;> first
    | exact singleton_transfer_facts defines learns (fun _ _ => trivial)
    | exact singleton_transfer_facts defines learns (fun _ seen => correct fromSlot seen)

/-- Reference unboxing succeeds only on an integer in the exact fixnum
domain, and its raw result has the same mathematical value. -/
theorem reference_unbox_int_fact (runtime : Runtime World) (caller : Nat) (process : Process World)
    {input output : FullVal} {resultProcess : Process World} {trace : Trace}
    (success : Prim.eval runtime caller process .unboxI64 [input] = .values [output] resultProcess trace) :
    factValue output = factValue input ∧
      ∃ n, factValue output = .int n ∧ fixMin ≤ n ∧ n ≤ fixMax := by
  cases input <;> try (cases success)
  case int value =>
    change (if fixMin ≤ value ∧ value ≤ fixMax
      then PrimOutcome.values [.i64 (Int64.ofInt value)] process []
      else .failed ⟨.error, .atom atomBadarg, .nil⟩ process []) = _ at success
    split at success
    · rename_i within
      obtain ⟨listEq, _, _⟩ := PrimOutcome.values.inj success
      have exactValue := (List.cons.inj listEq).1
      subst output
      have bounds : -(2 ^ 63 : Int) ≤ value ∧ value < 2 ^ 63 := by
        unfold fixMin fixMax at within
        omega
      have normalized := Int64.toInt_ofInt_of_le bounds.1 bounds.2
      simp only [factValue, normalized]
      exact ⟨trivial, value, rfl, within⟩
    · cases success

theorem transfer_unbox_i64 {realized : Nat → Nat → FullVal → Prop} {fi : Usize}
    {f : ssa.SsaFunction} {lits : Slice ssa.LitNode} {vals : Slice witness.ValFact}
    {rets : Slice (alloc.vec.Vec witness.ValFact)} {dst src : ssa.ValId} {fail : ssa.BlockId}
    {destinations : alloc.vec.Vec ssa.ValId} {results : alloc.vec.Vec witness.ValFact}
    (defines : opt.ir.instr_defs (.UnboxI64 dst src fail) (alloc.vec.Vec.new ssa.ValId) = ok destinations)
    (learns : opt.facts.transfer f lits (.UnboxI64 dst src fail) vals rets
      (alloc.vec.Vec.new witness.ValFact) = ok results)
    (correct : ∀ {fact value}, opt.facts.get vals src = ok fact →
      realized fi.val dst.val value → gamma fact (factValue value))
    (fits : ∀ value, realized fi.val dst.val value →
      ∃ n, factValue value = .int n ∧ fixMin ≤ n ∧ n ≤ fixMax) :
    TransferFacts realized fi destinations results := by
  simp only [opt.facts.transfer] at learns
  rw [bind_eq_ok] at learns
  obtain ⟨sourceFact, fromSlot, learns⟩ := learns
  simp only [FactsProofs.int_range_eq, bind_ok] at learns
  have defaultResult (learns : (do
      let output ← opt.facts.FIX_RANGE
      alloc.vec.Vec.push (alloc.vec.Vec.new witness.ValFact) output) = ok results) :
      TransferFacts realized fi destinations results := by
    rw [bind_eq_ok] at learns
    obtain ⟨written, read, push⟩ := learns
    refine singleton_transfer_facts defines push fun value seen => ?_
    obtain ⟨n, equal, range⟩ := fits value seen
    rw [equal]
    exact fix_range_valid read range
  cases sourceFact
  all_goals simp [core.option.Option.is_some] at learns
  all_goals first
    | apply defaultResult
      exact learns
    | apply singleton_transfer_facts defines learns
      intro value seen
      exact correct fromSlot seen

end BeamcProofs.Opt.FullPassSound.Fold
