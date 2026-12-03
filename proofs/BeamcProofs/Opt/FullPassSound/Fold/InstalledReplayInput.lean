import BeamcProofs.Opt.FullPassSound.Fold.InstalledMachine
import BeamcProofs.Opt.FullPassSound.Fold.InstalledReads
import BeamcProofs.Opt.FullPassSound.Fold.InstalledCleanup
import BeamcProofs.Opt.FullPassSound.Fold.ProgramPass

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn

variable {input output : ssa.SsaProgram} {fi : Usize}
  {initial final : opt.facts.Facts} {useExec : Bool}
  {run : FoldExecution input output fi initial final useExec} {source target : Program}

theorem LinkedFold.installed_values {linked : LinkedFold run source target}
    {runtime : Runtime World} {round : opt.facts.Facts}
    (installed : StableInstalledFacts input round)
    (closed : FoldExternalEntries input linked.linked.external)
    (indexed : ∀ {index : Nat} {f : ssa.SsaFunction}, input.functions.val[index]? = some f → f.id.val = index)
    (checks : ∀ {state} (active : InstalledActivation input round runtime source state), InstalledReplayChecks active) :
    ValueFacts (ReferenceSlotValues linked.code.original runtime fi) round.vals :=
  installed_reference_value_facts linked.edit.sourceAt linked.edit.selected_locations.1
    linked.code.originalResolve linked.code.originalLink indexed (fun reached => by
      obtain ⟨running⟩ := installed_execution_reachable linked.linked.sourceTranslation closed indexed
        installed checks reached
      exact ⟨running.active⟩)

/-- The stable production checker supplies the initial read facts and
the executable bitmap. Dead-fact cleanup can only weaken the table. -/
theorem FoldReplayInput.of_installed_facts {linked : LinkedFold run source target}
    {runtime : Runtime World} {round : opt.facts.Facts}
    (installed : StableInstalledFacts input round)
    (cleanup : InstalledCleanup input round initial)
    (closed : FoldExternalEntries input linked.linked.external)
    (indexed : ∀ {index : Nat} {f : ssa.SsaFunction}, input.functions.val[index]? = some f → f.id.val = index)
    (checks : ∀ {state} (active : InstalledActivation input round runtime source state), InstalledReplayChecks active)
    (localChecks : FoldReplayLocalChecks linked runtime)
    (entryShapes : FoldEntryShapes input)
    (rowsFit : linked.edit.original.blocks.val.length < 2 ^ 32)
    (orderFit : ∀ cfg, opt.cfg.build linked.edit.original = ok cfg → cfg.rpo.val.length < 2 ^ 32)
    (transfers : ReferenceTransferInput linked.code.original runtime fi input)
    (float : FoldFloatTestsAreBoxed linked.code.original runtime input fi initial)
    (smallLiterals : EncodableSmallLiterals linked.edit.original) :
    FoldReplayInput linked runtime := by
  have active {state : State World} (reached : ProgramReachable runtime source state) :
      Nonempty (InstalledActivation input round runtime source state) := by
    obtain ⟨running⟩ := installed_execution_reachable linked.linked.sourceTranslation closed indexed
      installed checks reached
    exact ⟨running.active⟩
  have returned : CallDestinationFacts linked.code.original runtime fi round.rets :=
    installed_reference_return_facts linked.edit.selected_locations.1 linked.code.originalResolve
      linked.code.originalLink localChecks.verified localChecks.codeFit active
  exact ⟨closed, ⟨localChecks, linked.live_of_installed_activations installed cleanup.executable
    rowsFit.le indexed active⟩,
    ReferenceReadsDefined.of_installed linked.edit.selected_locations.1 linked.code.originalResolve
      linked.code.originalLink entryShapes rowsFit active, rowsFit, orderFit, transfers, float, cleanup.returns.symm ▸ returned,
    cleanup.values (linked.installed_values installed closed indexed checks),
    cleanup.well_formed ⟨installed.valsFit, installed.retsFit⟩, smallLiterals,
    RawOverflowHasUnknownFact.of_installed linked.edit.sourceAt linked.edit.selected_locations.1
      linked.code.originalResolve linked.code.originalLink indexed active cleanup⟩

end BeamcProofs.Opt.FullPassSound.Fold
