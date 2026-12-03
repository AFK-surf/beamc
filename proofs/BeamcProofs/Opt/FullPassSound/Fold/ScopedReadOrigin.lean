import BeamcProofs.Opt.FullPassSound.Fold.ScopedFacts

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (operand slot)

variable {program : Program} {f : ssa.SsaFunction} {base : Nat}
  {code : ReferenceFunctionCode program f base} {runtime : Runtime World}

theorem ReferenceWriteSite.in_scope {id : ssa.ValId} {pc : Nat}
    (site : ReferenceWriteSite f base id pc) : ReferenceValueInScope code id pc := by
  refine ⟨pc, site, ?_⟩
  by_cases entry : pc = base
  · exact .inl entry
  · apply Or.inr
    intro skips
    cases skips with
    | refl => exact entry rfl
    | tail _ edge => exact edge.2 rfl

/-- Follow a dominated read back to a reachable state at its actual
definition. The current read does not itself need to be an SSA use. -/
theorem scoped_read_at_definition
    {state : State World} {process : Process World} {args : List FullVal} {callers : List Continuation}
    {id : ssa.ValId} {value : FullVal}
    (history : ReachableReferenceRun code.cfg runtime program process args callers state)
    (reached : ProgramReachable runtime program state)
    (scope : ReferenceValueInScope code id state.frame.point.pc)
    (read : (operand code.entry.params.val id).read state.frame.regs = some value) :
    ∃ writer : State World, ProgramReachable runtime program writer ∧
      ReachableReferenceRun code.cfg runtime program process args callers writer ∧
      ReferenceWriteSite f base id writer.frame.point.pc ∧
      (operand code.entry.params.val id).read writer.frame.regs = some value := by
  induction history with
  | entry =>
    obtain ⟨pc, found, dominates⟩ := scope
    change DominatesFrom (CfgSuccessor code.cfg) base pc base at dominates
    rcases dominates with same | impossible
    · exact ⟨_, reached, .entry, same ▸ found, read⟩
    · exact (impossible .refl).elim
  | @take before after writes prior beforeReached transfer observed edge ih =>
    rcases scope_before_or_written edge scope with previous | defined
    · by_cases wrote : slot code.entry.params.val id ∈ writes
      · obtain ⟨stored, equal, found⟩ := code.write_site
          (prior.run.functionRun.inFunction code.closed) edge wrote
        cases CoreToFullSsa.slot_injective code.entry.params.val equal
        exact ⟨after, reached, prior.take beforeReached transfer observed edge, found, read⟩
      · apply ih beforeReached previous
        change after.frame.regs (slot code.entry.params.val id) = some value at read
        exact (transfer.registers.registers.unchanged _ wrote).symm.trans read
    · exact ⟨after, reached, prior.take beforeReached transfer observed edge, defined, read⟩

end BeamcProofs.Opt.FullPassSound.Fold
