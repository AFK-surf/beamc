import BeamcProofs.Opt.FullPassSound.Fold.CheckedEntryFacts
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeScopedWrite

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (operand slot)
open Licm (SourcePoint)

variable {program : Program} {f : ssa.SsaFunction} {base : Nat}
  {code : ReferenceFunctionCode program f base} {runtime : Runtime World}

/-- Actual entry arguments and every actual definition initialize the slots
read under the verifier's dominance relation. -/
theorem scoped_read_defined {state : State World} {process : Process World}
    {args : List FullVal} {callers : List Continuation}
    (count : args.length = code.entry.params.val.length)
    (rowsFit : f.blocks.val.length < 2 ^ 32)
    (history : ReferenceRun code.cfg runtime program process args callers state)
    {id : ssa.ValId} (scope : ReferenceValueInScope code id state.frame.point.pc) :
    ∃ value, (operand code.entry.params.val id).read state.frame.regs = some value := by
  have defined {current : State World}
      (run : ReferenceRun code.cfg runtime program process args callers current) :
      ∃ point : SourcePoint f, point.pc base = current.frame.point.pc ∧
      ∀ {id : ssa.ValId}, ReferenceValueInScope code id current.frame.point.pc →
        ∃ value, (operand code.entry.params.val id).read current.frame.regs = some value := by
    induction run with
    | entry =>
      have entryAt : f.blocks.val[0]? = some code.entry := by
        simpa only [List.head?_eq_getElem?] using code.entryRead
      refine ⟨⟨0#u32, code.entry, entryAt, 0, Nat.zero_le _⟩, rfl, ?_⟩
      intro id scope
      have member := reference_entry_parameter scope
      change ∃ value, args[slot code.entry.params.val id]? = some value
      unfold slot
      cases found : code.entry.params.val.idxOf? id with
      | none => exact (List.idxOf?_eq_none_iff.mp found member).elim
      | some index =>
        have inside := (List.idxOf?_eq_some_iff.mp found).1
        have atArgument : index < args.length := by rwa [count]
        exact ⟨args[index], List.getElem?_eq_getElem atArgument⟩
    | @take before after writes prior transfer edge ih =>
      obtain ⟨point, atBefore, previous⟩ := ih
      have follows : code.cfg.edge (point.pc base) after.frame.point.pc writes := atBefore.symm ▸ edge
      obtain ⟨next, atAfter, _⟩ := Licm.ReferenceFunctionCode.source_transfer code point follows
      refine ⟨next, atAfter, ?_⟩
      intro id scope
      rcases scope_before_or_written edge scope with earlier | writer
      · by_cases wrote : slot code.entry.params.val id ∈ writes
        · exact transfer.registers.registers.defined _ wrote
        · obtain ⟨value, read⟩ := previous earlier
          exact ⟨value, (transfer.registers.registers.unchanged _ wrote).trans read⟩
      · exact transfer.registers.registers.defined _ (reference_edge_writes_definition code rowsFit point follows writer)
  obtain ⟨_, _, all⟩ := defined history
  exact all scope

end BeamcProofs.Opt.FullPassSound.Fold
