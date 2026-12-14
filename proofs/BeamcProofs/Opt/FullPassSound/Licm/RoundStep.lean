import BeamcProofs.Opt.FullPassSound.Licm.AppendedFlow
import BeamcProofs.Opt.FullPassSound.Licm.ReusedFlow

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Gvn

variable {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts}
  {round : HoistRound fi p q fx fx'} {source target : Program} {external : Exports}
  {linked : LinkedHoistRound round source target external}

structure RoundConditions (insertion : LinkedInsertion linked) (runtime : Runtime World) : Prop where
  checked : ssa.verify.verify_code round.source = ok 0#u8
  instructionsFit : instructionCount round.source.blocks.val < 2 ^ 32
  rowsFit : round.source.blocks.val.length < 2 ^ 32
  orderFits : round.graph.rpo.val.length < 2 ^ 32
  segmentsFit : ∀ graph, ssa.verify.build_segments round.source = ok graph →
    graph.slist.val.length < 2 ^ 32
  graphNonempty : 0 < round.graph.succs.val.length
  graphFits : round.graph.succs.val.length ≤ opt.cfg.NONE.val
  typeFits : round.result.val_types.val.length ≤ 2 ^ 32
  externalEntries : ReferenceExternalEntries p external
  quiet : SilentInsertion runtime target round.result.mod_atom.val insertion.start insertion.bodies

/-- One paired source step can precede the bounded, quiet target suffix
that completes an appended preheader. -/
inductive RoundStep (insertion : LinkedInsertion linked) (runtime : Runtime World)
    (old new : State World) : Prop where
  | stuck :
      FullSsa.step runtime source old = .stuck →
      FullSsa.step runtime target new = .stuck →
      RoundStep insertion runtime old new
  | done {oldTrace newTrace : Trace} {last : Final} :
      FullSsa.step runtime source old = .done oldTrace last →
      FullSsa.step runtime target new = .done newTrace last →
      eraseInternalEvents oldTrace = eraseInternalEvents newTrace →
      RoundStep insertion runtime old new
  | next {oldTrace newTrace rest : Trace} {oldAfter middle newAfter : State World} {n : Nat} :
      FullSsa.step runtime source old = .next oldTrace oldAfter →
      FullSsa.step runtime target new = .next newTrace middle →
      eraseInternalEvents oldTrace = eraseInternalEvents newTrace →
      Segment (FullSsa.step runtime target) middle n rest newAfter →
      n ≤ insertion.bodies.length + 1 →
      eraseInternalEvents rest = [] →
      PairedRound insertion runtime oldAfter (withBudget newAfter oldAfter.process.reds) →
      RoundStep insertion runtime old new
  | blocked {oldTrace newTrace : Trace} {oldAfter newAfter : State World} :
      FullSsa.step runtime source old = .blocked oldTrace oldAfter →
      FullSsa.step runtime target new = .blocked newTrace newAfter →
      eraseInternalEvents oldTrace = eraseInternalEvents newTrace →
      PairedRound insertion runtime oldAfter (withBudget newAfter oldAfter.process.reds) →
      RoundStep insertion runtime old new

theorem RoundStep.of_matched {insertion : LinkedInsertion linked} {runtime : Runtime World}
    {old new : State World}
    (steps : MatchedMachineResult (PairedRound insertion runtime)
      (FullSsa.step runtime source old) (FullSsa.step runtime target (withBudget new old.process.reds))) :
    RoundStep insertion runtime old new := by
  have projection := observed_step_budget linked.lowerTarget runtime new old.process.reds
  unfold observedStep at projection
  generalize oldEq : FullSsa.step runtime source old = oldResult at steps
  generalize newEq : FullSsa.step runtime target (withBudget new old.process.reds) = newResult at steps projection
  generalize exactTarget : FullSsa.step runtime target new = actualResult at projection
  cases steps with
  | stuck =>
    cases actualResult <;> cases projection
    exact RoundStep.stuck oldEq exactTarget
  | done trace outcome =>
    cases actualResult with
    | done observed final =>
      obtain ⟨visible, rfl⟩ := TracedStep.done.inj projection
      exact .done oldEq exactTarget visible
    | next | blocked | stuck => cases projection
  | next pair =>
    cases actualResult with
    | next observed finish =>
      obtain ⟨visible, controls⟩ := TracedStep.next.inj projection
      exact .next oldEq exactTarget visible (.nil _) (Nat.zero_le _) rfl
        (pair.change_target_budget controls.symm)
    | blocked | done | stuck => cases projection
  | blocked pair =>
    cases actualResult with
    | blocked observed finish =>
      obtain ⟨visible, controls⟩ := TracedStep.blocked.inj projection
      exact .blocked oldEq exactTarget visible (pair.change_target_budget controls.symm)
    | next | done | stuck => cases projection

end BeamcProofs.Opt.FullPassSound.Licm
