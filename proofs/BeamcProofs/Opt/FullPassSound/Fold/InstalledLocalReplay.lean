import BeamcProofs.Opt.FullPassSound.Fold.InstalledReplayInput
import BeamcProofs.Opt.FullPassSound.Fold.LocalCandidateRanges

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open BeamcProofs.Ssa (bind_eq_ok)

variable {input output : ssa.SsaProgram} {fi : Usize}
  {initial final : opt.facts.Facts} {useExec : Bool}
  {run : FoldExecution input output fi initial final useExec} {source target : Program}

private theorem local_fixpoint_rejected {program : ssa.SsaProgram} {index : Usize} {f : ssa.SsaFunction}
    {before after : opt.facts.Facts} (located : program.functions.val[index.val]? = some f)
    (solved : opt.fold.local_fixpoint program index before = ok (false, after)) : after = before := by
  unfold opt.fold.local_fixpoint at solved
  rw [vector_index.mpr located, bind_ok] at solved
  change (if f.blocks.len = 0#usize then _ else _) = _ at solved
  split at solved
  · cases Result.ok_injective solved
    rfl
  · simp only [bind_eq_ok] at solved
    obtain ⟨cfg, _, defs, _, seeds, _, known, _, counts, _, bits, _, ⟨added, marked⟩, _, solved⟩ := solved
    change Std.bind (opt.fold.local_fixpoint_loop0 index before f.blocks seeds known 0#usize) _ = _ at solved
    simp only [bind_eq_ok] at solved
    obtain ⟨⟨seeded, alreadyKnown⟩, _, solved⟩ := solved
    change Std.bind (opt.fold.local_thresholds f) _ = _ at solved
    simp only [bind_eq_ok] at solved
    obtain ⟨_, _, ⟨candidateInput, candidate, finalKnown⟩, ran, solved⟩ := solved
    change Std.bind (opt.fold.local_fixpoint_loop2 f.val_types.len candidate finalKnown 0#usize) _ = _ at solved
    simp only [bind_eq_ok] at solved
    obtain ⟨_, _, _, _, solved⟩ := solved
    split at solved
    · rw [bind_eq_ok] at solved
      obtain ⟨_, _, impossible⟩ := solved
      cases Result.ok_injective impossible
    · cases Result.ok_injective solved
      exact (local_solver_keeps_entry (f := f) (id := 0#u32) (seed := .Any) (track := False)
        trivial False.elim ran).1

/-- The approved boxed-float condition for a candidate accepted by the
production local checker. -/
def LocalCandidateFloatTests (linked : LinkedFold run source target) (runtime : Runtime World)
    (installed : opt.facts.Facts) : Prop :=
  ∀ {candidate : alloc.vec.Vec witness.ValFact} {defs : alloc.vec.Vec opt.cfg.DefSite},
    opt.cfg.def_sites linked.edit.original = ok defs →
    opt.fold.local_inductive linked.edit.original input.literals.deref defs.deref
      candidate.deref installed.rets.deref = ok true →
    ∀ {row column : Nat} {block : ssa.SsaBlock} {dsts args fail},
      linked.edit.original.blocks.val[row]? = some block →
      block.instrs.val[column]? = some (.Prim dsts (.TypeTest .Float) args fail) →
      FloatTestOperandIsBoxed linked.code.original runtime row column args candidate

/-- Start the scalar Fold replay from the installed checker and exact
local solver. Bitmap reset may change executable rows before the solver
starts. Fold runs with bitmap pruning disabled in this mode. -/
theorem FoldReplayInput.of_installed_local_fixpoint {linked : LinkedFold run source target}
    {runtime : Runtime World} {round cleaned solverInput : opt.facts.Facts} {adopted : Bool}
    (installed : StableInstalledFacts input round)
    (cleanup : InstalledCleanup input round cleaned)
    (resetValues : solverInput.vals = cleaned.vals)
    (resetReturns : solverInput.rets = cleaned.rets)
    (solved : opt.fold.local_fixpoint input fi solverInput = ok (adopted, initial))
    (disabled : useExec = false)
    (closed : FoldExternalEntries input linked.linked.external)
    (indexed : ∀ {index : Nat} {f : ssa.SsaFunction}, input.functions.val[index]? = some f → f.id.val = index)
    (checks : ∀ {state} (active : InstalledActivation input round runtime source state), InstalledReplayChecks active)
    (localChecks : FoldReplayLocalChecks linked runtime)
    (entryShapes : FoldEntryShapes input)
    (rowsFit : linked.edit.original.blocks.val.length < 2 ^ 32)
    (orderFit : ∀ cfg, opt.cfg.build linked.edit.original = ok cfg → cfg.rpo.val.length < 2 ^ 32)
    (transfers : ReferenceTransferInput linked.code.original runtime fi input)
    (float : FoldFloatTestsAreBoxed linked.code.original runtime input fi initial)
    (candidateFloat : LocalCandidateFloatTests linked runtime solverInput)
    (builtins : BifDestinationFacts linked.code.original runtime fi)
    (smallLiterals : EncodableSmallLiterals linked.edit.original) :
    FoldReplayInput linked runtime := by
  have active {state : State World} (reached : ProgramReachable runtime source state) :
      Nonempty (InstalledActivation input round runtime source state) := by
    obtain ⟨running⟩ := installed_execution_reachable linked.linked.sourceTranslation closed indexed
      installed checks reached
    exact ⟨running.active⟩
  have readsDefined : ReferenceReadsDefined linked.code.original runtime :=
    ReferenceReadsDefined.of_installed linked.edit.selected_locations.1
      linked.code.originalResolve linked.code.originalLink entryShapes rowsFit active
  have returned : CallDestinationFacts linked.code.original runtime fi solverInput.rets :=
    (resetReturns.trans cleanup.returns).symm ▸
      installed_reference_return_facts linked.edit.selected_locations.1 linked.code.originalResolve
        linked.code.originalLink localChecks.verified localChecks.codeFit active
  have known : ValueFacts (ReferenceSlotValues linked.code.original runtime fi) solverInput.vals :=
    resetValues.symm ▸ cleanup.values (linked.installed_values installed closed indexed checks)
  have cleanedRanges := cleanup.well_formed ⟨installed.valsFit, installed.retsFit⟩
  have inputRanges : FactsWellFormed solverInput :=
    ⟨resetValues.symm ▸ cleanedRanges.1, resetReturns.symm ▸ cleanedRanges.2⟩
  have ranges := production_local_fixpoint_ranges linked.code.original
    (linked.original.symm ▸ run.sourceAt) smallLiterals inputRanges solved
  have unknownCleaned : RawOverflowHasUnknownFact linked.code.original runtime fi cleaned :=
    RawOverflowHasUnknownFact.of_installed linked.edit.sourceAt linked.edit.selected_locations.1
      linked.code.originalResolve linked.code.originalLink indexed active cleanup
  have unknownInput : RawOverflowHasUnknownFact linked.code.original runtime fi solverInput := by
    intro state process args callers site op dst lhs rhs left right reached history atPc atInstruction
      leftScope rightScope leftRead rightRead fails
    unfold storedValueFact
    rw [resetValues]
    exact unknownCleaned reached history atPc atInstruction leftScope rightScope leftRead rightRead fails
  cases adopted
  · have same := local_fixpoint_rejected (linked.original.symm ▸ run.sourceAt) solved
    exact ⟨closed, ⟨localChecks, linked.live_without_pruning disabled⟩, readsDefined, rowsFit, orderFit, transfers, float,
      same.symm ▸ returned, same.symm ▸ known, ranges, smallLiterals, same.symm ▸ unknownInput⟩
  · exact FoldReplayInput.of_local_fixpoint solved disabled known
      (fun _ read => fact_lookup_ranges inputRanges.1 read)
      candidateFloat closed localChecks readsDefined rowsFit orderFit transfers float builtins returned ranges inputRanges smallLiterals unknownInput

/-- The table consumed by an actual Fold execution is either the cleaned
installed table or the result of the local solver with bitmap pruning disabled. -/
inductive FoldInitialTable (linked : LinkedFold run source target) (runtime : Runtime World)
    (round : opt.facts.Facts) : Prop where
  | installed : InstalledCleanup input round initial → FoldInitialTable linked runtime round
  | localFixpoint {cleaned solverInput : opt.facts.Facts} {adopted : Bool} :
      InstalledCleanup input round cleaned →
      solverInput.vals = cleaned.vals →
      solverInput.rets = cleaned.rets →
      opt.fold.local_fixpoint input fi solverInput = ok (adopted, initial) →
      useExec = false →
      LocalCandidateFloatTests linked runtime solverInput →
      FoldInitialTable linked runtime round

/-- Explicit checker output and static or production-domain conditions
required by the linked Fold pass. Value facts, callee returns, and live
rows are proved from the actual reachable execution. -/
structure ProductionFoldReplay (linked : LinkedFold run source target) (runtime : Runtime World) : Prop where
  externalEntries : FoldExternalEntries input linked.linked.external
  indexed : ∀ {index : Nat} {f : ssa.SsaFunction}, input.functions.val[index]? = some f → f.id.val = index
  installed : ∃ round, StableInstalledFacts input round ∧ FoldInitialTable linked runtime round ∧
    ∀ {state} (active : InstalledActivation input round runtime source state), InstalledReplayChecks active
  localChecks : FoldReplayLocalChecks linked runtime
  entryShapes : FoldEntryShapes input
  rowsFit : linked.edit.original.blocks.val.length < 2 ^ 32
  orderFit : ∀ cfg, opt.cfg.build linked.edit.original = ok cfg → cfg.rpo.val.length < 2 ^ 32
  transfers : ReferenceTransferInput linked.code.original runtime fi input
  float : FoldFloatTestsAreBoxed linked.code.original runtime input fi initial
  smallLiterals : EncodableSmallLiterals linked.edit.original

theorem ProductionFoldReplay.replay {linked : LinkedFold run source target} {runtime : Runtime World}
    (domain : ProductionFoldReplay linked runtime)
    (builtins : BifDestinationFacts linked.code.original runtime fi) : FoldReplayInput linked runtime := by
  obtain ⟨_, installed, prepared, checks⟩ := domain.installed
  cases prepared with
  | installed cleanup =>
    exact FoldReplayInput.of_installed_facts installed cleanup domain.externalEntries domain.indexed
      checks domain.localChecks domain.entryShapes domain.rowsFit domain.orderFit domain.transfers domain.float domain.smallLiterals
  | localFixpoint cleanup values returns solved disabled candidate =>
    exact FoldReplayInput.of_installed_local_fixpoint installed cleanup values returns solved disabled
      domain.externalEntries domain.indexed checks domain.localChecks domain.entryShapes domain.rowsFit domain.orderFit
      domain.transfers domain.float candidate builtins domain.smallLiterals

end BeamcProofs.Opt.FullPassSound.Fold
