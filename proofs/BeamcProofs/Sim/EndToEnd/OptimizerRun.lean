import BeamcCore.Opt.Stages
import BeamcProofs.Opt.Extracted.ForwardRewrite
import BeamcProofs.Sim.EndToEnd.TraceSelection

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Sim.EndToEnd

open Aeneas.Std Result
open BeamcProofs.Spec
open FullMachine (State)
open Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append eraseInternalEvents_eraseYields)
open Opt.Extracted

inductive SelectedTermination {S : Type} (group : S → Trace → S → Prop)
    (stops : S → Trace → Final → Prop) : S → Trace → Final → Prop where
  | finish {s trace final} : stops s trace final → SelectedTermination group stops s trace final
  | step {s t first rest final} : group s first t → SelectedTermination group stops t rest final →
      SelectedTermination group stops s (first ++ rest) final

/-- Replay the terminating instruction groups in the reference machine,
preserving the exact return or exit and the language-level events. -/
theorem TraceSelection.terminates {World : Type} {isa : Mach.LTS} {abi : EventABI isa.St World}
    {runtime : Runtime World} {reds : RedsBackend isa.St} {costs machStep}
    (selected : TraceSelection isa abi runtime reds costs machStep)
    {native : EventState isa.St World} {trace : Trace} {final : Final}
    (run : SelectedTermination selected.group selected.stops native trace final)
    {start : State World} (initial : selected.represents start native) :
    ∃ fuel events, TracedStep.run machStep fuel start = (events, some (.inl final)) ∧
      eraseInternalEvents events = eraseInternalEvents trace := by
  induction run generalizing start with
  | finish stops =>
    obtain ⟨events, returned, same⟩ := selected.finish _ _ _ _ initial stops
    have observes := congrArg eraseInternalEvents same
    rw [eraseInternalEvents_eraseYields, eraseInternalEvents_eraseYields] at observes
    exact ⟨1, events, by simp only [TracedStep.run, returned], observes.symm⟩
  | step group _ ih =>
    obtain ⟨next, first, advanced, related, same⟩ := selected.step _ _ _ _ initial group
    obtain ⟨fuel, rest, finished, agrees⟩ := ih related
    have head := congrArg eraseInternalEvents same
    rw [eraseInternalEvents_eraseYields, eraseInternalEvents_eraseYields] at head
    exact ⟨fuel + 1, first ++ rest, by simp only [TracedStep.run, advanced, finished],
      by rw [eraseInternalEvents_append, eraseInternalEvents_append, ← head, agrees]⟩

/-- Success of either public extracted optimizer entry point. -/
inductive OptimizerResult (p : BeamcCore.Opt.ssa.SsaProgram) (plan : BeamcCore.Opt.witness.ProgramWitness)
    (q : BeamcCore.Opt.ssa.SsaProgram) : Prop where
  | plain : BeamcCore.Opt.opt.optimize_program p plan = ok (.Ok q) → OptimizerResult p plan q
  | withStats {stats : BeamcCore.Opt.opt.OptStats} :
      BeamcCore.Opt.opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)) → OptimizerResult p plan q

/-- A certificate is tied to one successful production invocation, both of
its checked CoreSSA projections, and the actual states at those entries.
The frontend may assign different PCs and slots than the optimizer projection. -/
structure VerifiedOptimizerRun {World : Type} (runtime : Runtime World)
    (p : BeamcCore.Opt.ssa.SsaProgram) (plan : BeamcCore.Opt.witness.ProgramWitness)
    (q : BeamcCore.Opt.ssa.SsaProgram) (source target : FullSsa.Program) (start finish : State World) :
    Prop where
  run : OptimizerResult p plan q
  linked : ∃ (externalBefore externalAfter : FullMachine.Exports) (input : FullSsa.Program) (entry : State World),
    CoreToFullSsa.program (funIndex := none) p externalBefore = some input ∧
    CoreToFullSsa.program (funIndex := none) q externalAfter = some target ∧
    ForwardRewrite.Refines runtime source input start entry ∧
    ForwardRewrite.Refines runtime input target entry finish

theorem VerifiedOptimizerRun.refines {World : Type} {runtime : Runtime World}
    {p plan q source target} {start finish : State World}
    (checked : VerifiedOptimizerRun runtime p plan q source target start finish) :
    ForwardRewrite.Refines runtime source target start finish := by
  obtain ⟨_, _, _, _, _, _, frontend, optimized⟩ := checked.linked
  exact frontend.trans optimized

end BeamcProofs.Sim.EndToEnd
