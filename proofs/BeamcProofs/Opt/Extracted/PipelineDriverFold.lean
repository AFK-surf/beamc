import BeamcProofs.Opt.Extracted.PipelineDriverProjection
import BeamcProofs.Opt.Extracted.FactStackRuntime
import BeamcProofs.Opt.FullPassSound.Fold.InstalledLocalReplay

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
  replay : ProductionFoldReplay lowered runtime
  builtins : BifDestinationFacts lowered.code.original runtime i
  entry : RelatedExecution lowered.linked runtime (ctx.initial p) (ctx.initial q)

theorem FoldSite.refines {ctx : DriverProjection World}
    {run : FoldExecution p q i facts next useExec} (site : FoldSite ctx runtime run) :
    Between runtime ctx.program ctx.initial p q :=
  refines_of_simulation
    (site.lowered.linked.simulationOfReplay
      (site.lowered.replay_of_rules ((site.replay.replay site.builtins).facts site.builtins).rules)) site.entry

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

/-- The successful checker run supplies stable installed rows. The Fold input
must be reached from those rows by installed cleanup or by the actual local
fixpoint. The replay theorem derives reads and facts from those runs. -/
theorem FoldSite.of_checked {ctx : DriverProjection World}
    {run : FoldExecution p q i facts next useExec} {witnesses : Slice witness.FuncFactsWitness}
    {checkedFacts : opt.facts.Facts}
    (lowered : LinkedFold run (ctx.program p) (ctx.program q))
    (bounds : FactReadScope.IndexBounds p)
    (structural : opt.wf.check_program p = ok (.Ok ()))
    (checked : opt.facts.check p witnesses = ok checkedFacts)
    (closed : FoldExternalEntries p lowered.linked.external)
    (checks : FactSoundness.RuntimeReplayInputs p witnesses checkedFacts runtime (ctx.program p))
    (prepare : ∀ execution : opt.facts.CheckRun, FactSoundness.CheckerRun p witnesses execution checkedFacts →
      FoldInitialTable lowered runtime execution.facts)
    (localChecks : FoldReplayLocalChecks lowered runtime)
    (entryShapes : FoldEntryShapes p)
    (orderFit : ∀ cfg, opt.cfg.build lowered.edit.original = ok cfg → cfg.rpo.val.length < 2 ^ 32)
    (float : FoldFloatTestsAreBoxed lowered.code.original runtime p i facts)
    (smallLiterals : EncodableSmallLiterals lowered.edit.original)
    (entry : RelatedExecution lowered.linked runtime (ctx.initial p) (ctx.initial q)) :
    Nonempty (FoldSite ctx runtime run) := by
  have stored : p.functions.val[i.val]? = some lowered.edit.original := lowered.original.symm ▸ run.sourceAt
  obtain ⟨_, _, _, _, _, _, _, graph, _⟩ := (WellFormed.program_function_checks structural stored).definitions
  obtain ⟨execution, trace, installed, _, _, _, _⟩ :=
    FactSoundness.installed_checker_facts bounds structural checked
  exact ⟨⟨lowered, {
    externalEntries := closed
    indexed := FactSoundness.program_function_indices bounds structural
    installed := ⟨execution.facts, installed, prepare execution trace, checks.installed_checks bounds structural trace⟩
    localChecks
    entryShapes
    rowsFit := production_block_count_fits graph
    orderFit
    transfers := checks.transfers stored
    float
    smallLiterals
  }, checks.builtins stored, entry⟩⟩

end BeamcProofs.Opt.Extracted.Pipeline
