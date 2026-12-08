import BeamcProofs.Opt.FullPassSound.All12.Decode
import BeamcProofs.Opt.Extracted.FactStackRuntime
import BeamcProofs.Opt.FullPassSound.All12.EmittedIsa
import BeamcProofs.Opt.FullPassSound.All12.RealOptimizeProgram

/-! # Checked-Facts Production Bridge (`All12/CheckedFactsBridge.lean`)

Wires the full-stack production fact-checker soundness theorem
`BeamcProofs.Opt.Extracted.FactSoundness.runtime_program_facts` and
`FactSoundness.runtime_stack_sound` (from `Opt/Extracted/FactStackRuntime.lean`)
directly into the `All12` end-to-end pipeline:

- Discharges `ValueFacts`, `CallDestinationFacts`, `FactsWellFormed`,
  `ReferenceReadsDefined`, `LiveRows`, and `RawOverflowHasUnknownFact` directly
  from real `opt.wf.check_program` + `opt.facts.check` runs with **zero**
  external `ValueFacts` or `StableInstalledFacts` hypotheses.
- Provides `ProductionOptStage` / `ProductionPipeline` /
  `GvnLicmFoldPeepholeDcePipeline` combinators for `opt.fold.fold_function`
  (both direct checked facts and `opt.fold.local_fixpoint` scalar prepass),
  `opt.fold.peephole`, and `opt.optimize_program_with_stats`.
- Composes directly with `beam_bytes_after_production_pipeline_to_a64_charging`
  and `beam_bytes_after_production_pipeline_to_x86_charging` to deliver
  end-to-end `.beam`-to-emitted-machine-code `ObservableTraceRefines`,
  `VisiblePrefix`, `PreemptionCertificate`, and AArch64 (`x27`) / x86-64 (`r14`)
  soft-realtime preemption bounds.
-/

namespace BeamcProofs.Opt.FullPassSound.CheckedFactsBridge

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open Frontend Spec FullMachine FullSsa Extracted
open BeamcProofs.Opt.Extracted.FactSoundness
open BeamcProofs.Opt.FullPassSound.Fold
open BeamcProofs.Opt.FullPassSound.Gvn
open Sim (EventABI EventReductionRun EventState redsNat
  a64LTS a64RedsBackend x86LTS x86RedsBackend)
open Sim.BeamToSsa (byteTraces byteInfinite decodeToFullSsa)
open Sim.BeamToSsa.FullTrace (compile)
open Sim.EndToEnd (TraceSelection SelectedTrace)

/-! ## Section 1: Generic Checked-Facts Fact-Table & Replay Bridges -/

/-- Value-row weakening (`FactValidation.WeakenedValues`) preserves
`FactRowsWellFormed`: every slot either keeps its checked well-formed fact or
is weakened to `.Any`. -/
theorem weakened_fact_rows_well_formed {before after : opt.facts.Facts}
    (weak : FactValidation.WeakenedValues before after)
    (fit : FactRowsWellFormed before.vals) :
    FactRowsWellFormed after.vals := by
  intro fi id row fact stored claim
  have current : FactValidation.valueClaim after.vals fi id = some fact := by
    simp only [FactValidation.valueClaim, stored, Option.bind_some, claim]
  rcases weak.2 fi id with same | any
  · rw [current] at same
    unfold FactValidation.valueClaim at same
    cases prevRow : before.vals.val[fi]? with
    | none => simp [prevRow] at same
    | some previous =>
      have prevClaim : previous.val[id]? = some fact := by
        simpa only [prevRow, Option.bind_some] using same.symm
      exact fit prevRow prevClaim
  · cases Option.some.inj (current.symm.trans any)
    trivial

/-- Value-row weakening preserves unknown (`none` or `.Any`) stored facts. -/
theorem weakened_keeps_unknown {before after : opt.facts.Facts}
    (weak : FactValidation.WeakenedValues before after)
    {fi : Usize} {dst : ssa.ValId}
    (unknown : (storedValueFact before fi dst).getD .Any = .Any) :
    (storedValueFact after fi dst).getD .Any = .Any := by
  rcases weak.2 fi.val dst.val with same | any
  · change (FactValidation.valueClaim after.vals fi.val dst.val).getD .Any = .Any
    rw [same]
    exact unknown
  · change (FactValidation.valueClaim after.vals fi.val dst.val).getD .Any = .Any
    rw [any]
    rfl

/-- Any production `opt.wf.check_program` + `opt.facts.check` output has
well-formed value and return fact tables (`FactsWellFormed`). -/
theorem checked_facts_well_formed {p : ssa.SsaProgram} {w : Slice witness.FuncFactsWitness}
    {facts : opt.facts.Facts}
    (bounds : FactReadScope.IndexBounds p)
    (structural : opt.wf.check_program p = ok (.Ok ()))
    (checked : opt.facts.check p w = ok facts) :
    FactsWellFormed facts := by
  obtain ⟨run, _, installed, _, _, retsEq, weak⟩ :=
    installed_checker_facts bounds structural checked
  exact ⟨weakened_fact_rows_well_formed weak installed.valsFit, retsEq.symm ▸ installed.retsFit⟩

/-- Any production `opt.wf.check_program` + `opt.facts.check` output satisfies
`RawOverflowHasUnknownFact` on every linked function, directly from
`runtime_stack_sound` without any `InstalledCleanup` or `ValueFacts`
hypothesis. -/
theorem checked_raw_overflow_unknown {World : Type} {p : ssa.SsaProgram}
    {w : Slice witness.FuncFactsWitness} {facts : opt.facts.Facts}
    {external : Exports} {program : FullSsa.Program} {runtime : Runtime World}
    (bounds : FactReadScope.IndexBounds p)
    (structural : opt.wf.check_program p = ok (.Ok ()))
    (checked : opt.facts.check p w = ok facts)
    (built : CoreToFullSsa.program p external = some program)
    (closed : FoldExternalEntries p external)
    (checks : RuntimeReplayInputs p w facts runtime program)
    {fi : Usize} {f : ssa.SsaFunction} {base : Nat} {code : ReferenceFunctionCode program f base}
    (located : p.functions.val[fi.val]? = some f)
    (placed : InstalledCodePlacement p f base)
    (resolver : code.resolve = fun _ => none)
    (link : code.link = CoreToFullSsa.programLink p) :
    RawOverflowHasUnknownFact code runtime fi facts := by
  obtain ⟨run, _, _, _, _, _, weak, stack⟩ :=
    runtime_stack_sound bounds structural checked built closed checks
  have indexed : ∀ {index : Nat} {fn : ssa.SsaFunction},
      p.functions.val[index]? = some fn → fn.id.val = index :=
    fun h => program_function_indices bounds structural h
  intro state process args callers site op dst lhs rhs left right reached history pc atInstruction
    leftScope rightScope leftRead rightRead fails
  apply weakened_keeps_unknown weak
  obtain ⟨execution⟩ := stack reached
  have active := execution.active
  obtain ⟨sameFunction, sameBase⟩ := active.same_interval placed history
  subst f
  subst base
  have sameCode := ReferenceFunctionCode.eq_of_link (active.codeResolve.trans resolver.symm)
    (active.codeLink.trans link.symm)
  subst code
  have sameIndex : active.fi = fi :=
    UScalar.eq_of_val_eq ((indexed active.source).symm.trans (indexed located))
  rw [← sameIndex]
  exact active.raw_overflow_unknown pc atInstruction leftScope rightScope leftRead rightRead fails

/-- Construct `PeepholeSourceFacts` directly from real `opt.wf.check_program` +
`opt.facts.check` via `FactSoundness.runtime_program_facts`, with **zero**
external `ValueFacts` hypothesis. -/
theorem checked_peephole_source_facts {World : Type}
    {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts}
    {w : Slice witness.FuncFactsWitness}
    {run : PeepholeExecution input output fi initial final}
    {coordinates : PeepholeCoordinates run}
    {source target : FullSsa.Program} {external : Exports}
    {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World}
    (bounds : FactReadScope.IndexBounds input)
    (structural : opt.wf.check_program input = ok (.Ok ()))
    (checked : opt.facts.check input w = ok initial)
    (closed : FoldExternalEntries input external)
    (checks : RuntimeReplayInputs input w initial runtime source)
    (table : PeepholeFactRowMatches run.original initial fi) :
    PeepholeSourceFacts linked runtime := by
  have ⟨_, values⟩ := runtime_program_facts bounds structural checked linked.sourceTranslation
    closed checks run.originalAt run.replacement.selected_locations.1 linked.originalResolve linked.originalLink
  have ranges : FactRowsWellFormed initial.vals :=
    (checked_facts_well_formed bounds structural checked).1
  exact ⟨values, ranges, table⟩

/-- Construct `FoldReplayInput` directly from real `opt.wf.check_program` +
`opt.facts.check` via `FactSoundness.runtime_stack_sound` and
`FactSoundness.runtime_program_facts`, with **zero** external `ValueFacts`,
`CallDestinationFacts`, `StableInstalledFacts`, or `InstalledCleanup`
hypotheses. -/
theorem checked_fold_replay_input {World : Type}
    {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts}
    {useExec : Bool} {w : Slice witness.FuncFactsWitness}
    {run : FoldExecution input output fi initial final useExec}
    {source target : FullSsa.Program}
    {linked : LinkedFold run source target}
    {runtime : Runtime World}
    (bounds : FactReadScope.IndexBounds input)
    (structural : opt.wf.check_program input = ok (.Ok ()))
    (checked : opt.facts.check input w = ok initial)
    (closed : FoldExternalEntries input linked.linked.external)
    (checks : RuntimeReplayInputs input w initial runtime source)
    (localChecks : FoldReplayLocalChecks linked runtime)
    (entryShapes : FoldEntryShapes input)
    (rowsFit : linked.edit.original.blocks.val.length < 2 ^ 32)
    (orderFit : ∀ cfg, opt.cfg.build linked.edit.original = ok cfg → cfg.rpo.val.length < 2 ^ 32)
    (transfers : ReferenceTransferInput linked.code.original runtime fi input)
    (float : FoldFloatTestsAreBoxed linked.code.original runtime input fi initial)
    (smallLiterals : EncodableSmallLiterals linked.edit.original) :
    FoldReplayInput linked runtime := by
  obtain ⟨checkRun, _, installed, execEq, _, _, _, stack⟩ :=
    runtime_stack_sound bounds structural checked linked.linked.sourceTranslation closed checks
  have active {state : State World} (reached : ProgramReachable runtime source state) :
      Nonempty (InstalledActivation input checkRun.facts runtime source state) := by
    obtain ⟨execution⟩ := stack reached
    exact ⟨execution.active⟩
  have indexed : ∀ {index : Nat} {fn : ssa.SsaFunction},
      input.functions.val[index]? = some fn → fn.id.val = index :=
    fun h => program_function_indices bounds structural h
  have ⟨returned, known⟩ :=
    runtime_program_facts bounds structural checked linked.linked.sourceTranslation closed checks
      linked.edit.sourceAt linked.edit.selected_locations.1 linked.code.originalResolve linked.code.originalLink
  have readsDefined : ReferenceReadsDefined linked.code.original runtime :=
    ReferenceReadsDefined.of_installed linked.edit.selected_locations.1
      linked.code.originalResolve linked.code.originalLink entryShapes rowsFit active
  have live :=
    linked.live_of_installed_activations installed execEq rowsFit.le indexed active
  have ranges : FactsWellFormed initial :=
    checked_facts_well_formed bounds structural checked
  have unknownOnOverflow : RawOverflowHasUnknownFact linked.code.original runtime fi initial :=
    checked_raw_overflow_unknown bounds structural checked linked.linked.sourceTranslation closed checks
      linked.edit.sourceAt linked.edit.selected_locations.1 linked.code.originalResolve linked.code.originalLink
  exact ⟨closed, ⟨localChecks, live⟩, readsDefined, rowsFit, orderFit, transfers, float,
    returned, known, ranges, smallLiterals, unknownOnOverflow⟩

/-- Construct `FoldReplayInput` for the production scalar prepass path
(`opt.wf.check_program` + `opt.facts.check` followed by optional bitmap reset
and `opt.fold.local_fixpoint`, with `useExec = false`), with **zero** external
`ValueFacts`, `CallDestinationFacts`, `StableInstalledFacts`, or
`InstalledCleanup` hypotheses. -/
theorem checked_fold_replay_input_of_local_fixpoint {World : Type}
    {input output : ssa.SsaProgram} {fi : Usize}
    {checkedFacts solverInput initial final : opt.facts.Facts}
    {useExec adopted : Bool} {w : Slice witness.FuncFactsWitness}
    {run : FoldExecution input output fi initial final useExec}
    {source target : FullSsa.Program}
    {linked : LinkedFold run source target}
    {runtime : Runtime World}
    (bounds : FactReadScope.IndexBounds input)
    (structural : opt.wf.check_program input = ok (.Ok ()))
    (checked : opt.facts.check input w = ok checkedFacts)
    (resetValues : solverInput.vals = checkedFacts.vals)
    (resetReturns : solverInput.rets = checkedFacts.rets)
    (solved : opt.fold.local_fixpoint input fi solverInput = ok (adopted, initial))
    (disabled : useExec = false)
    (closed : FoldExternalEntries input linked.linked.external)
    (checks : RuntimeReplayInputs input w checkedFacts runtime source)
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
  obtain ⟨checkRun, _, _, _, _, _, _, stack⟩ :=
    runtime_stack_sound bounds structural checked linked.linked.sourceTranslation closed checks
  have active {state : State World} (reached : ProgramReachable runtime source state) :
      Nonempty (InstalledActivation input checkRun.facts runtime source state) := by
    obtain ⟨execution⟩ := stack reached
    exact ⟨execution.active⟩
  have ⟨returnedChecked, knownChecked⟩ :=
    runtime_program_facts bounds structural checked linked.linked.sourceTranslation closed checks
      linked.edit.sourceAt linked.edit.selected_locations.1 linked.code.originalResolve linked.code.originalLink
  have returned : CallDestinationFacts linked.code.original runtime fi solverInput.rets :=
    resetReturns.symm ▸ returnedChecked
  have known : ValueFacts (ReferenceSlotValues linked.code.original runtime fi) solverInput.vals :=
    resetValues.symm ▸ knownChecked
  have readsDefined : ReferenceReadsDefined linked.code.original runtime :=
    ReferenceReadsDefined.of_installed linked.edit.selected_locations.1
      linked.code.originalResolve linked.code.originalLink entryShapes rowsFit active
  have checkedRanges := checked_facts_well_formed bounds structural checked
  have inputRanges : FactsWellFormed solverInput :=
    ⟨resetValues.symm ▸ checkedRanges.1, resetReturns.symm ▸ checkedRanges.2⟩
  have ranges : FactsWellFormed initial :=
    production_local_fixpoint_ranges linked.code.original
      (linked.original.symm ▸ run.sourceAt) smallLiterals inputRanges solved
  have unknownChecked : RawOverflowHasUnknownFact linked.code.original runtime fi checkedFacts :=
    checked_raw_overflow_unknown bounds structural checked linked.linked.sourceTranslation closed checks
      linked.edit.sourceAt linked.edit.selected_locations.1 linked.code.originalResolve linked.code.originalLink
  have unknownInput : RawOverflowHasUnknownFact linked.code.original runtime fi solverInput := by
    intro state process args callers site op dst lhs rhs left right reached history atPc atInstruction
      leftScope rightScope leftRead rightRead fails
    unfold storedValueFact
    rw [resetValues]
    exact unknownChecked reached history atPc atInstruction leftScope rightScope leftRead rightRead fails
  cases adopted
  · have same : initial = solverInput := by
      -- `local_fixpoint` returns `solverInput` unchanged when `adopted = false`.
      unfold opt.fold.local_fixpoint at solved
      rw [vector_index.mpr (linked.original.symm ▸ run.sourceAt), bind_ok] at solved
      change (if linked.edit.original.blocks.len = 0#usize then _ else _) = _ at solved
      split at solved
      · cases Result.ok_injective solved
        rfl
      · simp only [BeamcProofs.Ssa.bind_eq_ok] at solved
        obtain ⟨cfg, _, defs, _, seeds, _, knownVec, _, counts, _, bits, _, ⟨added, marked⟩, _, solved⟩ := solved
        change Std.bind (opt.fold.local_fixpoint_loop0 fi solverInput linked.edit.original.blocks seeds knownVec 0#usize) _ = _ at solved
        simp only [BeamcProofs.Ssa.bind_eq_ok] at solved
        obtain ⟨⟨seeded, alreadyKnown⟩, _, solved⟩ := solved
        change Std.bind (opt.fold.local_thresholds linked.edit.original) _ = _ at solved
        simp only [BeamcProofs.Ssa.bind_eq_ok] at solved
        obtain ⟨_, _, ⟨candidateInput, candidate, finalKnown⟩, ran, solved⟩ := solved
        change Std.bind (opt.fold.local_fixpoint_loop2 linked.edit.original.val_types.len candidate finalKnown 0#usize) _ = _ at solved
        simp only [BeamcProofs.Ssa.bind_eq_ok] at solved
        obtain ⟨_, _, _, _, solved⟩ := solved
        split at solved
        · rw [BeamcProofs.Ssa.bind_eq_ok] at solved
          obtain ⟨_, _, impossible⟩ := solved
          cases Result.ok_injective impossible
        · cases Result.ok_injective solved
          exact (local_solver_keeps_entry (f := linked.edit.original) (id := 0#u32) (seed := .Any) (track := False)
            trivial False.elim ran).1
    exact ⟨closed, ⟨localChecks, linked.live_without_pruning disabled⟩, readsDefined, rowsFit, orderFit,
      transfers, float, same.symm ▸ returned, same.symm ▸ known, ranges, smallLiterals, same.symm ▸ unknownInput⟩
  · exact FoldReplayInput.of_local_fixpoint solved disabled known
      (fun _ read => fact_lookup_ranges inputRanges.1 read)
      candidateFloat closed localChecks readsDefined rowsFit orderFit transfers float builtins returned
      ranges inputRanges smallLiterals unknownInput

/-! ## Section 2: Zero-`ValueFacts` `ProductionOptStage` & Pipeline Combinators -/

/-- Lift a real `opt.fold.fold_function` run backed by real
`opt.wf.check_program` + `opt.facts.check` directly into a `ProductionOptStage`
(and `FoldReplayFacts` for downstream Peephole), with **zero** external
`ValueFacts` or `StableInstalledFacts` hypotheses. -/
theorem production_fold_stage_of_checked_facts
    {input output : ssa.SsaProgram} {fi : Usize}
    {w : Slice witness.FuncFactsWitness} {initial final : opt.facts.Facts} {useExec : Bool}
    {external : Exports} {source : FullSsa.Program}
    (bounds : FactReadScope.IndexBounds input)
    (structural : opt.wf.check_program input = ok (.Ok ()))
    (checked : opt.facts.check input w = ok initial)
    (executed : opt.fold.fold_function input fi initial useExec = ok (output, final))
    (before : CoreToFullSsa.program input external = some source)
    (entries : ReferenceExternalEntries input external)
    (closed : ∀ {ext}, CoreToFullSsa.program input ext = some source → FoldExternalEntries input ext)
    (declarations : Dce.checkClosureDeclarations input output = true)
    (lowered : ∀ edit : FunctionEdit input output fi, ∃ target,
      CoreToFullSsa.program output (edit.pcLayout.exports external) = some target)
    (imports : ∀ (run : FoldExecution input output fi initial final useExec)
      (target : FullSsa.Program) (linked : LinkedFold run source target) {W : Type} (runtime : Runtime W),
      BuiltinFactImports input.atom_table.deref linked.code.original runtime)
    (runtimeChecks : ∀ {W : Type} (runtime : Runtime W),
      BuiltinReturns input.atom_table.deref runtime →
      RuntimeReplayInputs input w initial runtime source)
    (localChecks : ∀ (run : FoldExecution input output fi initial final useExec)
      (target : FullSsa.Program) (linked : LinkedFold run source target) {W : Type} (runtime : Runtime W),
      FoldReplayLocalChecks linked runtime)
    (entryShapes : FoldEntryShapes input)
    (rowsFit : ∀ (run : FoldExecution input output fi initial final useExec)
      (target : FullSsa.Program) (linked : LinkedFold run source target),
      linked.edit.original.blocks.val.length < 2 ^ 32)
    (orderFit : ∀ (run : FoldExecution input output fi initial final useExec)
      (target : FullSsa.Program) (linked : LinkedFold run source target) cfg,
      opt.cfg.build linked.edit.original = ok cfg → cfg.rpo.val.length < 2 ^ 32)
    (transfers : ∀ (run : FoldExecution input output fi initial final useExec)
      (target : FullSsa.Program) (linked : LinkedFold run source target) {W : Type} (runtime : Runtime W),
      ReferenceTransferInput linked.code.original runtime fi input)
    (float : ∀ (run : FoldExecution input output fi initial final useExec)
      (target : FullSsa.Program) (linked : LinkedFold run source target) {W : Type} (runtime : Runtime W),
      FoldFloatTestsAreBoxed linked.code.original runtime input fi initial)
    (smallLiterals : ∀ (run : FoldExecution input output fi initial final useExec)
      (target : FullSsa.Program) (linked : LinkedFold run source target),
      EncodableSmallLiterals linked.edit.original) :
    ∃ (exports : Exports) (target : FullSsa.Program)
      (_ : ProductionOptStage (BuiltinReturns input.atom_table.deref) source target)
      (run : FoldExecution input output fi initial final useExec)
      (linked : LinkedFold run source target),
      ReferenceExternalEntries output exports ∧
      CoreToFullSsa.program output exports = some target ∧
      ∀ {W : Type} (runtime : Runtime W), BuiltinReturns input.atom_table.deref runtime →
        FoldReplayFacts linked runtime := by
  obtain ⟨exports, target, pass, run, linked, reloc, after, hApply, facts⟩ :=
    production_fold_program_pass executed before entries declarations lowered imports
      (fun run target linked {_} runtime valid =>
        checked_fold_replay_input bounds structural checked
          (closed linked.linked.sourceTranslation) (runtimeChecks runtime valid)
          (localChecks run target linked runtime) entryShapes (rowsFit run target linked)
          (orderFit run target linked) (transfers run target linked runtime)
          (float run target linked runtime) (smallLiterals run target linked))
  refine ⟨exports, target, ?_, run, linked, reloc, after, facts⟩
  simpa only [hApply] using ProductionOptStage.ofProgramPassUnder pass source

/-- Lift a real `opt.fold.peephole` run backed directly by real
`opt.wf.check_program` + `opt.facts.check` into a `ProductionOptStage`, with
**zero** external `ValueFacts` hypothesis. -/
theorem production_peephole_stage_of_checked_facts
    {contract : ProgramPassContract}
    {input output : ssa.SsaProgram} {fi : Usize}
    {w : Slice witness.FuncFactsWitness} {initial final : opt.facts.Facts}
    {external : Exports} {source : FullSsa.Program}
    (bounds : FactReadScope.IndexBounds input)
    (structural : opt.wf.check_program input = ok (.Ok ()))
    (checked : opt.facts.check input w = ok initial)
    (executed : opt.fold.peephole input fi initial = ok (output, final))
    (before : CoreToFullSsa.program input external = some source)
    (entries : ReferenceExternalEntries input external)
    (closed : ∀ {ext}, CoreToFullSsa.program input ext = some source → FoldExternalEntries input ext)
    (declarations : Dce.checkClosureDeclarations input output = true)
    (lowered : ∀ (run : PeepholeExecution input output fi initial final) (coordinates : PeepholeCoordinates run),
      ∃ target, CoreToFullSsa.program output (coordinates.layout.exports external) = some target)
    (table : ∀ (run : PeepholeExecution input output fi initial final),
      PeepholeFactRowMatches run.original initial fi)
    (replayChecks : ∀ (run : PeepholeExecution input output fi initial final)
      (coordinates : PeepholeCoordinates run) (target : FullSsa.Program)
      (linked : LinkedPeephole run coordinates source target external),
      PeepholeReplayChecks linked)
    (runtimeChecks : ∀ {W : Type} (runtime : Runtime W),
      contract runtime → RuntimeReplayInputs input w initial runtime source) :
    ∃ (exports : Exports) (target : FullSsa.Program),
      ReferenceExternalEntries output exports ∧
      CoreToFullSsa.program output exports = some target ∧
      ProductionOptStage contract source target := by
  obtain ⟨exports, target, pass, reloc, after, hApply⟩ :=
    production_peephole_program_pass (contract := contract) executed before entries declarations lowered
      (fun run coordinates target linked {_} runtime valid =>
        ⟨replayChecks run coordinates target linked,
          checked_peephole_source_facts bounds structural checked (closed linked.sourceTranslation)
            (runtimeChecks runtime valid) (table run)⟩)
  refine ⟨exports, target, reloc, after, ?_⟩
  simpa only [hApply] using ProductionOptStage.ofProgramPassUnder pass source

/-- Upgrade `production_gvn_licm_fold_peephole_dce_pipeline` to consume real
`opt.wf.check_program afterLicm = ok (.Ok ())` +
`opt.facts.check afterLicm w = ok licmFacts` directly via
`FactSoundness.runtime_program_facts` and `FactSoundness.runtime_stack_sound`
— **zero** external `ValueFacts`, `CallDestinationFacts`, `StableInstalledFacts`,
or `InstalledCleanup` hypotheses. -/
theorem production_gvn_licm_fold_peephole_dce_of_checked_facts
    {input afterGvn afterLicm afterFold afterPeephole optimized : ssa.SsaProgram}
    {gvnIndex licmIndex foldIndex dceIndex : Usize} {removed moved : U32}
    {w : Slice witness.FuncFactsWitness}
    {fx licmFacts foldFacts peepholeFacts : opt.facts.Facts} {useExec : Bool}
    {gvn : GvnExecution input afterGvn gvnIndex removed} {source gvnTarget : FullSsa.Program}
    (linked : LinkedGvn gvn source gvnTarget) (gvnDomain : GvnInputDomain gvn)
    (licmExecuted : opt.licm.licm afterGvn licmIndex fx = ok (moved, afterLicm, licmFacts))
    (licmDomain : Licm.CheckedHoistRounds licmIndex afterGvn fx (Licm.production_licm_rounds licmExecuted))
    (bounds : FactReadScope.IndexBounds afterLicm)
    (structural : opt.wf.check_program afterLicm = ok (.Ok ()))
    (checked : opt.facts.check afterLicm w = ok licmFacts)
    (foldExecuted : opt.fold.fold_function afterLicm foldIndex licmFacts useExec =
      ok (afterFold, foldFacts))
    (foldClosures : Dce.checkClosureDeclarations afterLicm afterFold = true)
    (foldLowering : ∀ {external program} (edit : FunctionEdit afterLicm afterFold foldIndex),
      CoreToFullSsa.program afterLicm external = some program →
      ∃ target, CoreToFullSsa.program afterFold (edit.pcLayout.exports external) = some target)
    (foldClosed : ∀ {external program},
      CoreToFullSsa.program afterLicm external = some program →
      FoldExternalEntries afterLicm external)
    (foldRuntimeChecks : ∀ {external program} {W : Type} (runtime : Runtime W),
      CoreToFullSsa.program afterLicm external = some program →
      BuiltinReturns afterLicm.atom_table.deref runtime →
      RuntimeReplayInputs afterLicm w licmFacts runtime program)
    (foldBuiltinImports : ∀ {before after} (run : FoldExecution afterLicm afterFold foldIndex licmFacts foldFacts useExec)
      (lowered : LinkedFold run before after) {W : Type} (runtime : Runtime W),
      BuiltinFactImports afterLicm.atom_table.deref lowered.code.original runtime)
    (foldLocalChecks : ∀ {before after} (run : FoldExecution afterLicm afterFold foldIndex licmFacts foldFacts useExec)
      (lowered : LinkedFold run before after) {W : Type} (runtime : Runtime W),
      FoldReplayLocalChecks lowered runtime)
    (foldEntryShapes : FoldEntryShapes afterLicm)
    (foldRowsFit : ∀ {before after} (run : FoldExecution afterLicm afterFold foldIndex licmFacts foldFacts useExec)
      (lowered : LinkedFold run before after),
      lowered.edit.original.blocks.val.length < 2 ^ 32)
    (foldOrderFit : ∀ {before after} (run : FoldExecution afterLicm afterFold foldIndex licmFacts foldFacts useExec)
      (lowered : LinkedFold run before after) cfg,
      opt.cfg.build lowered.edit.original = ok cfg → cfg.rpo.val.length < 2 ^ 32)
    (foldTransfers : ∀ {before after} (run : FoldExecution afterLicm afterFold foldIndex licmFacts foldFacts useExec)
      (lowered : LinkedFold run before after) {W : Type} (runtime : Runtime W),
      ReferenceTransferInput lowered.code.original runtime foldIndex afterLicm)
    (foldFloat : ∀ {before after} (run : FoldExecution afterLicm afterFold foldIndex licmFacts foldFacts useExec)
      (lowered : LinkedFold run before after) {W : Type} (runtime : Runtime W),
      FoldFloatTestsAreBoxed lowered.code.original runtime afterLicm foldIndex licmFacts)
    (foldSmallLiterals : ∀ {before after} (run : FoldExecution afterLicm afterFold foldIndex licmFacts foldFacts useExec)
      (lowered : LinkedFold run before after),
      EncodableSmallLiterals lowered.edit.original)
    (peepholeExecuted : opt.fold.peephole afterFold foldIndex foldFacts =
      ok (afterPeephole, peepholeFacts))
    (peepholeClosures : Dce.checkClosureDeclarations afterFold afterPeephole = true)
    (peepholeLowering : ∀ {external program}
      (run : PeepholeExecution afterFold afterPeephole foldIndex foldFacts peepholeFacts)
      (coordinates : PeepholeCoordinates run),
      CoreToFullSsa.program afterFold external = some program →
      ∃ target, CoreToFullSsa.program afterPeephole (coordinates.layout.exports external) = some target)
    (peepholeTable : ∀ (run : PeepholeExecution afterFold afterPeephole foldIndex foldFacts peepholeFacts),
      PeepholeFactRowMatches run.original foldFacts foldIndex)
    (peepholeChecks : ∀ {before after external}
      (run : PeepholeExecution afterFold afterPeephole foldIndex foldFacts peepholeFacts)
      (coordinates : PeepholeCoordinates run)
      (lowered : LinkedPeephole run coordinates before after external),
      PeepholeReplayChecks lowered)
    (dce : Dce.DceExecution afterPeephole optimized dceIndex)
    (dceDomain : ∀ {external program}, CoreToFullSsa.program afterPeephole external = some program →
      Dce.DceInputDomain dce program) :
    ∃ (external : Exports) (target : FullSsa.Program),
      CoreToFullSsa.program optimized external = some target ∧
      Nonempty (GvnLicmFoldPeepholeDcePipeline (BuiltinReturns afterLicm.atom_table.deref) source target) := by
  let contract : ProgramPassContract := BuiltinReturns afterLicm.atom_table.deref
  have externalEntries := reference_external_relocation gvn.functionEdit.replacement
    (layout := gvn.functionEdit.pcLayout)
    (fun _ _ placed => FunctionPlacement.entry (run := gvn.functionEdit) placed) linked.externalEntries
  obtain ⟨_, licmTarget, licm, licmEntries, licmLowered, licmResult⟩ :=
    Licm.production_licm_program_pass licmExecuted linked.targetTranslation externalEntries licmDomain
  obtain ⟨_, foldTarget, fold, _, foldLinked, foldEntries, foldLowered, foldResult, foldValues⟩ :=
    production_fold_program_pass foldExecuted licmLowered licmEntries foldClosures
      (fun edit => foldLowering edit licmLowered) (fun run _ lowered => foldBuiltinImports run lowered)
      (fun run _ lowered {_} runtime valid =>
        checked_fold_replay_input bounds structural checked
          (foldClosed lowered.linked.sourceTranslation) (foldRuntimeChecks runtime licmLowered valid)
          (foldLocalChecks run lowered runtime) foldEntryShapes (foldRowsFit run lowered)
          (foldOrderFit run lowered) (foldTransfers run lowered runtime)
          (foldFloat run lowered runtime) (foldSmallLiterals run lowered))
  obtain ⟨external, peepholeTarget, peephole, peepholeEntries, peepholeLowered, peepholeResult⟩ :=
    production_peephole_program_pass (contract := contract) peepholeExecuted foldLowered foldEntries peepholeClosures
      (fun run coordinates => peepholeLowering run coordinates foldLowered)
      (fun run coordinates _ lowered {_} runtime valid =>
        ⟨peepholeChecks run coordinates lowered,
          PeepholeSourceFacts.of_fold_output foldLinked lowered (foldValues runtime valid) (peepholeTable run)⟩)
  have domain := dceDomain peepholeLowered
  obtain ⟨target, targetLowered⟩ := dce.reference_lowering peepholeLowered domain.blocksFit domain.declarations
  obtain ⟨code⟩ := dce.selected_code peepholeLowered targetLowered
  exact ⟨dce.edit.pcLayout.exports external, target, targetLowered,
    ⟨⟨gvnTarget, licmTarget, foldTarget, peepholeTarget, (linked.programPass gvnDomain).withContract contract,
      licm.withContract contract, fold, peephole,
      (Dce.programPass domain peepholeLowered targetLowered peepholeEntries code).withContract contract,
      linked.programPass_apply gvnDomain,
      licmResult, foldResult, peepholeResult,
      Dce.programPass_apply domain peepholeLowered targetLowered peepholeEntries code⟩⟩⟩

/-- Attach `FactSoundness.runtime_program_facts` (covering all reachable linked
functions, including internal callees and recursion) directly to a
`RealOptimizeProgram` `ProductionOptStage`. -/
theorem real_optimize_program_with_checked_facts
    {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {plan : witness.ProgramWitness} {stats : opt.OptStats}
    {facts : opt.facts.Facts} {external : Exports}
    (ran : opt.optimize_program_with_stats p plan = ok (core.result.Result.Ok (q, stats)))
    (program : ssa.SsaProgram → FullSsa.Program)
    (sourceLowered : CoreToFullSsa.program p external = some (program p))
    (targetLowered : CoreToFullSsa.program q external = some (program q))
    (bounds : FactReadScope.IndexBounds p)
    (structural : opt.wf.check_program p = ok (.Ok ()))
    (checked : opt.facts.check p plan.value_facts.deref = ok facts)
    (closed : FoldExternalEntries p external)
    (hAtoms : q.atom_table = p.atom_table)
    (hSigs : funSignatures (CoreToFullSsa.programLink q).funs =
      funSignatures (CoreToFullSsa.programLink p).funs)
    (hExports : ∀ call : ExportedCall,
      (call.entry (program q)).isSome = (call.entry (program p)).isSome)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t →
        call.entry (program p) = some s →
        (∃ initial : ssa.SsaProgram → State World,
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          Pipeline.DriverStageRefinements runtime program initial) ∧
        (∃ (related : State World → State World → Prop) (rank : State World → State World → Nat),
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime (program p) (program q) related rank
            (State.initial s process call.args) (State.initial t process call.args))) :
    ProductionOptStage contract (program p) (program q) ∧
      ∀ {World : Type} (runtime : Runtime World)
        (_checks : RuntimeReplayInputs p plan.value_facts.deref facts runtime (program p))
        {fi : Usize} {f : ssa.SsaFunction} {base : Nat}
        {code : ReferenceFunctionCode (program p) f base},
        p.functions.val[fi.val]? = some f →
        InstalledCodePlacement p f base →
        code.resolve = (fun _ => none) →
        code.link = CoreToFullSsa.programLink p →
        CallDestinationFacts code runtime fi facts.rets ∧
          ValueFacts (ReferenceSlotValues code runtime fi) facts.vals :=
  ⟨RealOptimizeProgram.ProductionOptStage.ofRealOptimizeProgramWithStats
      ran program sourceLowered targetLowered hAtoms hSigs hExports links,
    fun {_} _runtime checks {_ _ _ _} found placed resolver link =>
      runtime_program_facts bounds structural checked sourceLowered closed checks
        found placed resolver link⟩

/-! ## Section 3: End-to-End Dual-ISA (`A64Emitter` / `X86Emitter`) Theorems -/

/-- End-to-end `.beam`-to-emitted-AArch64 theorem for a checked-facts
`GvnLicmFoldPeepholeDcePipeline` (built directly from `opt.wf.check_program` +
`opt.facts.check` with zero external `ValueFacts` hypotheses): delivers
`encode.aarch64.emit_ops`, `A64FusedMatch`, `ObservableTraceRefines`,
`VisiblePrefix`, `PreemptionCertificate`, and the AArch64 `x27` preemption
step bound. -/
theorem beam_bytes_after_checked_facts_gvn_licm_fold_peephole_dce_to_a64_charging
    {World : Type} {atoms : Slice String} {source target : FullSsa.Program}
    (pipeline : GvnLicmFoldPeepholeDcePipeline (BuiltinReturns atoms) source target)
    (passes : List ProgramPass) (link : Linkage) (bytes : Slice U8) (runtime : Runtime World)
    (validRuntime : (BuiltinReturns atoms) runtime)
    (beamModule : beam.BeamModule) (decoded : beam.decode_module bytes = ok (.Ok beamModule))
    (supported : Representable link beamModule)
    (decodedSource : decodeToFullSsa link bytes = ok (.Ok (some source)))
    (e0 : encode.aarch64.A64Emitter) (ops : Slice mach.MachOp)
    (labels : U32) (safepoints : Usize) (pb : U32)
    (hf : ∀ (i : Nat) (op : mach.MachOp), ops.val[i]? = some op → Sim.FragA64 op)
    (hl : Sim.LocalLabels ops.val labels.val)
    (hbuf : e0.buf.val.length + 20 * ops.val.length < U32.max)
    (hsize : 20 * ops.val.length < 1048576)
    (abi : EventABI Sim.A64St World) (costs : Nat → Option Nat)
    (layout : Sim.SsaToMach.FullTrace.Placement)
    (call : ExportedCall) (process : Process World)
    (linked : (optimizePrograms passes target).RuntimeLinked runtime)
    (valid : call.ValidFor (optimizePrograms passes target))
    {targetEntry : Point} (entry : call.entry (optimizePrograms passes target) = some targetEntry)
    (machSel : ChargingMachOpSelection ops.val runtime
      (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes target) layout))
    (m0 : Sim.MState) (hm0Pc : m0.pc = 0) (hm0Ov : m0.mulOverflow = none)
    (hm0Rep : machSel.represents (State.initial targetEntry process call.args) (m0, process.world))
    (matchGroup : ∀ addr pending m₀ m₁ m₂ cpu tr w₁ w₂,
      pending 0 = none → pending ops.val.length = none →
      Sim.A64FusedMatch addr pending m₀ cpu → Sim.A64FusedMatch addr pending m₁ cpu →
      machSel.group (m₁, w₁) tr (m₂, w₂) →
      ∀ src, machSel.represents src (m₀, w₁) → machSel.represents src (m₁, w₁))
    (matchStop : ∀ addr pending m₀ m₁ cpu tr final w,
      pending 0 = none → pending ops.val.length = none →
      Sim.A64FusedMatch addr pending m₀ cpu → Sim.A64FusedMatch addr pending m₁ cpu →
      machSel.stops (m₁, w) tr final →
      ∀ src, machSel.represents src (m₀, w) → machSel.represents src (m₁, w))
    (abiReturn : ∀ addr pending m cpu w v,
      pending ops.val.length = none → Sim.A64FusedMatch addr pending m cpu →
      machSel.stops (m, w) [.evReturn v] (.returned v) → abi.returnAt cpu v)
    (abiExit : ∀ addr pending m cpu w e,
      pending ops.val.length = none → Sim.A64FusedMatch addr pending m cpu →
      machSel.stops (m, w) [.evExit e] (.exited e) → abi.exitAt cpu e) :
    ∃ out e addr pending original sourceEntry,
      ∃ (selected : TraceSelection (a64LTS e.buf.val) abi runtime (a64RedsBackend e.buf.val) costs
          (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes target) layout))
        (native : EventState Sim.A64St World),
      encode.aarch64.emit_ops e0 ops labels safepoints pb = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      pending 0 = none ∧
      pending ops.val.length = none ∧
      Mach.ForwardSim (Sim.machLTS ops.val) (a64LTS e.buf.val) (Sim.A64FusedMatch addr pending) ∧
      Sim.BeamToSsa.ByteProgram link bytes original ∧
      call.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces link bytes runtime (State.initial sourceEntry process call.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.A64St World) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite link bytes runtime (State.initial sourceEntry process call.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep runtime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep runtime (optimizePrograms passes target)))) ∧
      (∀ R, (∀ pc cost, costs pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((a64RedsBackend e.buf.val).machine costs) R →
        ∀ n before trace after,
          EventReductionRun (a64RedsBackend e.buf.val) costs n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.x 27) * (R + 1) + R) :=
  beam_bytes_after_production_pipeline_to_a64_charging
    (.ofGvnLicmFoldPeepholeDce pipeline) passes link bytes runtime validRuntime
    beamModule decoded supported decodedSource e0 ops labels safepoints pb hf hl hbuf hsize
    abi costs layout call process linked valid entry machSel m0 hm0Pc hm0Ov hm0Rep
    matchGroup matchStop abiReturn abiExit

/-- End-to-end `.beam`-to-emitted-x86-64 theorem for a checked-facts
`GvnLicmFoldPeepholeDcePipeline` (built directly from `opt.wf.check_program` +
`opt.facts.check` with zero external `ValueFacts` hypotheses): delivers
`encode.x86_64.emit_ops`, `X86Match`, `ObservableTraceRefines`,
`VisiblePrefix`, `PreemptionCertificate`, and the x86-64 `r14` preemption
step bound. -/
theorem beam_bytes_after_checked_facts_gvn_licm_fold_peephole_dce_to_x86_charging
    {World : Type} {atoms : Slice String} {source target : FullSsa.Program}
    (pipeline : GvnLicmFoldPeepholeDcePipeline (BuiltinReturns atoms) source target)
    (passes : List ProgramPass) (link : Linkage) (bytes : Slice U8) (runtime : Runtime World)
    (validRuntime : (BuiltinReturns atoms) runtime)
    (beamModule : beam.BeamModule) (decoded : beam.decode_module bytes = ok (.Ok beamModule))
    (supported : Representable link beamModule)
    (decodedSource : decodeToFullSsa link bytes = ok (.Ok (some source)))
    (e0 : encode.x86_64.X86Emitter) (ops : Slice mach.MachOp)
    (labels : U32) (safepoints : Usize) (pb : U32)
    (hf : ∀ (i : Nat) (op : mach.MachOp), ops.val[i]? = some op → Sim.FragX86 op)
    (hl : Sim.LocalLabels ops.val labels.val)
    (hbuf : e0.buf.val.length + 10 * ops.val.length < U32.max)
    (hsize : 10 * ops.val.length < 2147483648)
    (abi : EventABI Sim.X86St World) (costs : Nat → Option Nat)
    (layout : Sim.SsaToMach.FullTrace.Placement)
    (call : ExportedCall) (process : Process World)
    (linked : (optimizePrograms passes target).RuntimeLinked runtime)
    (valid : call.ValidFor (optimizePrograms passes target))
    {targetEntry : Point} (entry : call.entry (optimizePrograms passes target) = some targetEntry)
    (machSel : ChargingMachOpSelection ops.val runtime
      (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes target) layout))
    (m0 : Sim.MState) (hm0Ov : m0.mulOverflow = none)
    (hm0Rep : machSel.represents (State.initial targetEntry process call.args) (m0, process.world))
    (matchGroup : ∀ addr m₀ m₁ m₂ cpu tr w₁ w₂,
      Sim.X86Match addr m₀ cpu → Sim.X86Match addr m₁ cpu →
      machSel.group (m₁, w₁) tr (m₂, w₂) →
      ∀ src, machSel.represents src (m₀, w₁) → machSel.represents src (m₁, w₁))
    (matchStop : ∀ addr m₀ m₁ cpu tr final w,
      Sim.X86Match addr m₀ cpu → Sim.X86Match addr m₁ cpu →
      machSel.stops (m₁, w) tr final →
      ∀ src, machSel.represents src (m₀, w) → machSel.represents src (m₁, w))
    (abiReturn : ∀ addr m cpu w v,
      Sim.X86Match addr m cpu →
      machSel.stops (m, w) [.evReturn v] (.returned v) → abi.returnAt cpu v)
    (abiExit : ∀ addr m cpu w e,
      Sim.X86Match addr m cpu →
      machSel.stops (m, w) [.evExit e] (.exited e) → abi.exitAt cpu e) :
    ∃ out e addr original sourceEntry,
      ∃ (selected : TraceSelection (x86LTS e.buf.val) abi runtime (x86RedsBackend e.buf.val) costs
          (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes target) layout))
        (native : EventState Sim.X86St World),
      encode.x86_64.emit_ops e0 ops labels safepoints pb = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      Mach.ForwardSim (Sim.machLTS ops.val) (x86LTS e.buf.val) (Sim.X86Match addr) ∧
      Sim.BeamToSsa.ByteProgram link bytes original ∧
      call.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces link bytes runtime (State.initial sourceEntry process call.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.X86St World) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite link bytes runtime (State.initial sourceEntry process call.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep runtime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep runtime (optimizePrograms passes target)))) ∧
      (∀ R, (∀ pc cost, costs pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((x86RedsBackend e.buf.val).machine costs) R →
        ∀ n before trace after,
          EventReductionRun (x86RedsBackend e.buf.val) costs n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.r 14) * (R + 1) + R) :=
  beam_bytes_after_production_pipeline_to_x86_charging
    (.ofGvnLicmFoldPeepholeDce pipeline) passes link bytes runtime validRuntime
    beamModule decoded supported decodedSource e0 ops labels safepoints pb hf hl hbuf hsize
    abi costs layout call process linked valid entry machSel m0 hm0Ov hm0Rep
    matchGroup matchStop abiReturn abiExit

end BeamcProofs.Opt.FullPassSound.CheckedFactsBridge
