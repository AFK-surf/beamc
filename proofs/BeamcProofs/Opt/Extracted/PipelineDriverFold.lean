import BeamcProofs.Opt.Extracted.PipelineDriverProjection
import BeamcProofs.Opt.Extracted.FactStackRuntime
import BeamcProofs.Opt.FullPassSound.Fold.InstalledReplayInput

namespace BeamcProofs.Opt.Extracted.Pipeline

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open FullPassSound.Fold FullPassSound.Gvn

variable {World : Type} {runtime : Runtime World}
variable {p q : ssa.SsaProgram} {i : Usize} {facts next : opt.facts.Facts} {useExec : Bool}

/-- The exact Fold row sweep is linked at both endpoints. The replay consumes
concrete instruction and operand facts, and the driver's initial states
must be an entry pair for that same linked edit. -/
structure FoldSite (ctx : DriverProjection World) (runtime : Runtime World)
    (run : FoldExecution p q i facts next useExec) where
  lowered : LinkedFold run (ctx.program p) (ctx.program q)
  replay : FoldReplayInput lowered runtime
  builtins : BifDestinationFacts lowered.code.original runtime i
  entry : RelatedExecution lowered.linked runtime (ctx.initial p) (ctx.initial q)

theorem FoldSite.refines {ctx : DriverProjection World}
    {run : FoldExecution p q i facts next useExec} (site : FoldSite ctx runtime run) :
    Between runtime ctx.program ctx.initial p q :=
  refines_of_simulation
    (site.lowered.linked.simulationOfReplay
      (site.lowered.replay_of_rules (site.replay.facts site.builtins).rules)) site.entry

theorem fold_function_refines {ctx : DriverProjection World}
    (ran : opt.fold.fold_function p i facts useExec = ok (q, next))
    (site : ∀ run : FoldExecution p q i facts next useExec, Nonempty (FoldSite ctx runtime run)) :
    Between runtime ctx.program ctx.initial p q := by
  obtain ⟨actual⟩ := fold_execution ran
  obtain ⟨covered⟩ := site actual
  exact covered.refines

/-- The actual program-wide checker supplies the return and value premises of
Fold on the linked input, including reads in internally called activations. -/
theorem checked_fold_values {run : FoldExecution p q i facts next useExec}
    {source target : Program} (linked : LinkedFold run source target)
    {witnesses : Slice witness.FuncFactsWitness}
    (bounds : FactReadScope.IndexBounds p)
    (structural : opt.wf.check_program p = ok (.Ok ()))
    (checked : opt.facts.check p witnesses = ok facts)
    (closed : FoldExternalEntries p linked.linked.external)
    (checks : FactSoundness.RuntimeReplayInputs p witnesses facts runtime source) :
    CallDestinationFacts linked.code.original runtime i facts.rets ∧
      ValueFacts (ReferenceSlotValues linked.code.original runtime i) facts.vals :=
  FactSoundness.runtime_program_facts bounds structural checked linked.linked.sourceTranslation closed
    checks linked.edit.sourceAt linked.edit.selected_locations.1 linked.code.originalResolve
    linked.code.originalLink

/-- A stage that consumes the checker output can build its Fold site from
the actual checked runtime value and return rows. Subsequent stages may use
the installed-facts replay for their updated tables. -/
theorem FoldSite.of_checked {ctx : DriverProjection World}
    {run : FoldExecution p q i facts next useExec} {witnesses : Slice witness.FuncFactsWitness}
    (lowered : LinkedFold run (ctx.program p) (ctx.program q))
    (bounds : FactReadScope.IndexBounds p)
    (structural : opt.wf.check_program p = ok (.Ok ()))
    (checked : opt.facts.check p witnesses = ok facts)
    (closed : FoldExternalEntries p lowered.linked.external)
    (checks : FactSoundness.RuntimeReplayInputs p witnesses facts runtime (ctx.program p))
    (replay : CallDestinationFacts lowered.code.original runtime i facts.rets →
      ValueFacts (ReferenceSlotValues lowered.code.original runtime i) facts.vals →
      FoldReplayInput lowered runtime)
    (builtins : BifDestinationFacts lowered.code.original runtime i)
    (entry : RelatedExecution lowered.linked runtime (ctx.initial p) (ctx.initial q)) :
    Nonempty (FoldSite ctx runtime run) := by
  obtain ⟨returns, values⟩ := checked_fold_values lowered bounds structural checked closed checks
  exact ⟨⟨lowered, replay returns values, builtins, entry⟩⟩

end BeamcProofs.Opt.Extracted.Pipeline
