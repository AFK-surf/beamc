import BeamcProofs.Opt.FullPassSound.Fold.CheckedClosureEntry
import BeamcProofs.Opt.FullPassSound.Fold.CheckedExportEntry
import BeamcProofs.Opt.FullPassSound.Fold.CheckedStepSound
import BeamcProofs.Opt.FullPassSound.Fold.InstalledActivation
import BeamcProofs.Opt.FullPassSound.Fold.CheckedDirectTransition
import BeamcProofs.Opt.FullPassSound.Fold.Linked
import BeamcProofs.Opt.FullPassSound.Fold.BuiltinReturns
import BeamcProofs.Opt.FullPassSound.Fold.FactsLinkage
import BeamcProofs.Opt.FullPassSound.Fold.LiveRows
import BeamcProofs.Opt.FullPassSound.Fold.LocalStepSound
import BeamcProofs.Opt.FullPassSound.Fold.ReplayFacts
import BeamcProofs.Opt.FullPassSound.Gvn.ReferenceLowering
import BeamcProofs.Opt.FullPassSound.Gvn.ProgramPassUnder
import BeamcProofs.Opt.FullPassSound.Fold.RederiveReference
import BeamcProofs.Opt.FullPassSound.Fold.RederiveRanges
import BeamcProofs.Opt.FullPassSound.Fold.SmallLiterals

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted
open Gvn (ReachableReferenceRun ReferenceExternalEntries instructionCount reference_external_relocation)

variable {input output : ssa.SsaProgram} {fi : Usize}
  {initial final : opt.facts.Facts} {useExec : Bool}
  {run : FoldExecution input output fi initial final useExec} {source target : Program}
  {external : Exports}

/-- Validate the tables consumed by Fold against its actual input and
rederive the value facts used by the row sweep. -/
theorem LinkedFold.rederive_transfers (linked : LinkedFold run source target)
    (runtime : Runtime World)
    (verified : ssa.verify.verify_code linked.edit.original = ok 0#u8)
    (codeFit : instructionCount linked.edit.original.blocks.val < 2 ^ 32)
    (rowFit : linked.edit.original.blocks.val.length < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments linked.edit.original = ok g → g.slist.val.length < 2 ^ 32)
    (orderFit : ∀ cfg, opt.cfg.build linked.edit.original = ok cfg → cfg.rpo.val.length < 2 ^ 32)
    (transfers : ReferenceTransferInput linked.code.original runtime fi input)
    (builtins : BifDestinationFacts linked.code.original runtime fi)
    (float : FoldFloatTestsAreBoxed linked.code.original runtime input fi initial)
    (returned : CallDestinationFacts linked.code.original runtime fi initial.rets) :
    RederiveTransfers (ReferenceSlotValues linked.code.original runtime fi) input fi initial :=
  reference_rederive_transfers (linked.original.symm ▸ run.sourceAt) linked.code.originalLink verified codeFit
    rowFit edgesFit orderFit transfers builtins float returned

structure FoldReplayInput (linked : LinkedFold run source target) (runtime : Runtime World) : Prop where
  externalEntries : FoldExternalEntries input linked.linked.external
  checks : FoldReplayChecks linked runtime
  readsDefined : ReferenceReadsDefined linked.code.original runtime
  rowsFit : linked.edit.original.blocks.val.length < 2 ^ 32
  orderFit : ∀ cfg, opt.cfg.build linked.edit.original = ok cfg → cfg.rpo.val.length < 2 ^ 32
  transfers : ReferenceTransferInput linked.code.original runtime fi input
  float : FoldFloatTestsAreBoxed linked.code.original runtime input fi initial
  returned : CallDestinationFacts linked.code.original runtime fi initial.rets
  known : ValueFacts (ReferenceSlotValues linked.code.original runtime fi) initial.vals
  ranges : FactsWellFormed initial
  smallLiterals : EncodableSmallLiterals linked.edit.original
  unknownOnOverflow : RawOverflowHasUnknownFact linked.code.original runtime fi initial

theorem FoldReplayInput.export_declared {linked : LinkedFold run source target} {runtime : Runtime World}
    (replay : FoldReplayInput linked runtime) {m n a pc : Nat} (found : source.exports m n a = .function pc) :
    ∃ (modAtom funAtom arity : U32) (id : ssa.FuncId),
      (modAtom, funAtom, arity, id) ∈ input.exports.val ∧
      modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a ∧
      (CoreToFullSsa.programLink input).exportId m n a = some id :=
  fold_linked_export_declared linked.linked.sourceTranslation replay.externalEntries found

theorem FoldReplayInput.facts {linked : LinkedFold run source target} {runtime : Runtime World}
    (before : FoldReplayInput linked runtime) (builtins : BifDestinationFacts linked.code.original runtime fi) :
    FoldReplayFacts linked runtime := by
  have transfers := linked.rederive_transfers runtime before.checks.verified before.checks.codeFit
    before.rowsFit before.checks.edgesFit before.orderFit before.transfers builtins
    before.float before.returned
  have literals {row column : Nat} {block : ssa.SsaBlock} {dst : ssa.ValId} {n : I64}
      (atRow : linked.edit.original.blocks.val[row]? = some block)
      (atInstruction : block.instrs.val[column]? = some (.ConstSmall dst n)) :
      fixMin ≤ n.val ∧ n.val ≤ fixMax := by
    obtain ⟨_, encoded⟩ := before.smallLiterals (List.mem_of_getElem? atRow) (List.mem_of_getElem? atInstruction)
    exact small_literal_fits encoded
  obtain ⟨values, ranges⟩ := production_rederive_ranges linked.code.original
    (linked.original.symm ▸ run.sourceAt) literals transfers before.known before.ranges run.refined
  exact ⟨before.checks, before.readsDefined, before.known, transfers, values, ranges.1, before.unknownOnOverflow⟩

/-- The same checked source activation supplies both the operand facts
and the executable-row evidence consumed by the Fold certificate. -/
theorem FoldReplayInput.of_checked_activations
    {linked : LinkedFold run source target} {runtime : Runtime World}
    {table : alloc.vec.Vec witness.ValFact}
    (checked : CheckedFactTable input initial fi linked.edit.original table run.definitions)
    (initialStates : ∀ {state : State World} {process : Process World} {args : List FullVal}
      {callers : List Continuation}, ProgramReachable runtime source state →
      Gvn.ReachableReferenceRun linked.code.original.cfg runtime source process args callers state →
      Nonempty (CheckedActivation linked.code.original table.deref run.definitions.deref state))
    (linkedExports : FoldExternalEntries input linked.linked.external)
    (localChecks : FoldReplayLocalChecks linked runtime)
    (readsDefined : ReferenceReadsDefined linked.code.original runtime)
    (rowsFit : linked.edit.original.blocks.val.length < 2 ^ 32)
    (orderFit : ∀ cfg, opt.cfg.build linked.edit.original = ok cfg → cfg.rpo.val.length < 2 ^ 32)
    (transfers : ReferenceTransferInput linked.code.original runtime fi input)
    (float : FoldFloatTestsAreBoxed linked.code.original runtime input fi initial)
    (returned : CallDestinationFacts linked.code.original runtime fi initial.rets)
    (ranges : FactsWellFormed initial)
    (smallLiterals : EncodableSmallLiterals linked.edit.original)
    (unknownOnOverflow : RawOverflowHasUnknownFact linked.code.original runtime fi initial) :
    FoldReplayInput linked runtime :=
  ⟨linkedExports, ⟨localChecks, linked.live_of_checked_activations checked initialStates rowsFit.le⟩,
    readsDefined, rowsFit, orderFit, transfers, float, returned, checked_activation_value_facts checked.tableAt initialStates,
    ranges, smallLiterals, unknownOnOverflow⟩

/-- The scalar prepass disables bitmap pruning and uses the table refined
by the extracted local solver. Its materializer sees the proof produced
by the exact checker and meet, starting from the installed table. -/
theorem FoldReplayInput.of_local_fixpoint
    {linked : LinkedFold run source target} {runtime : Runtime World}
    {installed : opt.facts.Facts}
    (solved : opt.fold.local_fixpoint input fi installed = ok (true, initial))
    (disabled : useExec = false)
    (known : ValueFacts (ReferenceSlotValues linked.code.original runtime fi) installed.vals)
    (seedsFit : ∀ {id fact}, id ∈ linked.code.original.entry.params.val →
      opt.facts.Facts.val installed fi id = ok fact → FactWellFormed fact)
    (candidateFloat : ∀ {candidate : alloc.vec.Vec witness.ValFact} {defs : alloc.vec.Vec opt.cfg.DefSite},
      opt.cfg.def_sites linked.edit.original = ok defs →
      opt.fold.local_inductive linked.edit.original input.literals.deref defs.deref
        candidate.deref installed.rets.deref = ok true →
      ∀ {row column : Nat} {block : ssa.SsaBlock} {dsts args fail},
        linked.edit.original.blocks.val[row]? = some block →
        block.instrs.val[column]? = some (.Prim dsts (.TypeTest .Float) args fail) →
        FloatTestOperandIsBoxed linked.code.original runtime row column args candidate)
    (linkedExports : FoldExternalEntries input linked.linked.external)
    (localChecks : FoldReplayLocalChecks linked runtime)
    (readsDefined : ReferenceReadsDefined linked.code.original runtime)
    (rowsFit : linked.edit.original.blocks.val.length < 2 ^ 32)
    (orderFit : ∀ cfg, opt.cfg.build linked.edit.original = ok cfg → cfg.rpo.val.length < 2 ^ 32)
    (transfers : ReferenceTransferInput linked.code.original runtime fi input)
    (float : FoldFloatTestsAreBoxed linked.code.original runtime input fi initial)
    (builtins : BifDestinationFacts linked.code.original runtime fi)
    (returned : CallDestinationFacts linked.code.original runtime fi installed.rets)
    (ranges : FactsWellFormed initial)
    (smallLiterals : EncodableSmallLiterals linked.edit.original)
    (initialUnknown : RawOverflowHasUnknownFact linked.code.original runtime fi installed) :
    FoldReplayInput linked runtime := by
  have atFunction := linked.original.symm ▸ run.sourceAt
  have atEntry : linked.edit.original.blocks.val[0]? = some linked.code.original.entry := by
    simpa only [List.head?_eq_getElem?] using linked.code.original.entryRead
  obtain ⟨defs, candidate, before, same, definitions, validated, merged, returnsKept, _, _, seeds⟩ :=
    local_candidate_keeps_entry atFunction atEntry seedsFit solved
  subst before
  have activation {candidate : alloc.vec.Vec witness.ValFact} {defs : alloc.vec.Vec opt.cfg.DefSite}
      (definitions : opt.cfg.def_sites linked.edit.original = ok defs)
      (validated : opt.fold.local_inductive linked.edit.original input.literals.deref defs.deref
        candidate.deref installed.rets.deref = ok true)
      (seeds : ∀ id ∈ linked.code.original.entry.params.val, ∃ seed learned,
        opt.facts.Facts.val installed fi id = ok seed ∧
        candidate.val[id.val]? = some learned ∧ opt.facts.leq seed learned = ok true)
      {state : State World} {process : Process World} {args : List FullVal} {callers : List Continuation}
      (reached : ProgramReachable runtime source state)
      (history : ReachableReferenceRun linked.code.original.cfg runtime source process args callers state) :=
    local_candidate_activation localChecks.verified localChecks.codeFit rowsFit.le localChecks.edgesFit
      linked.code.originalLink transfers builtins returned (candidateFloat definitions validated)
      known definitions validated seeds reached history
  exact ⟨linkedExports, ⟨localChecks, linked.live_without_pruning disabled⟩, readsDefined, rowsFit, orderFit, transfers, float,
    returnsKept.symm ▸ returned, local_fixpoint_seeded_values atFunction solved known seedsFit
      (fun {_ _} definitions validated seeds => activation definitions validated seeds), ranges, smallLiterals,
    initialUnknown.of_local_candidate (activation definitions validated seeds) validated merged⟩

/-- Link the exact output of the extracted Fold invocation and carry its
relocated exports into the next pass. The successful lowering covers
every transformed instruction, including any inlined BIFs. -/
theorem production_fold_program_pass
    (executed : opt.fold.fold_function input fi initial useExec = ok (output, final))
    (before : CoreToFullSsa.program input external = some source)
    (entries : ReferenceExternalEntries input external)
    (declarations : Dce.checkClosureDeclarations input output = true)
    (lowered : ∀ edit : FunctionEdit input output fi, ∃ target,
      CoreToFullSsa.program output (edit.pcLayout.exports external) = some target)
    (imports : ∀ (run : FoldExecution input output fi initial final useExec)
      (target : Program) (linked : LinkedFold run source target) {W : Type} (runtime : Runtime W),
      BuiltinFactImports input.atom_table.deref linked.code.original runtime)
    (replay : ∀ (run : FoldExecution input output fi initial final useExec)
      (target : Program) (linked : LinkedFold run source target) {W : Type} (runtime : Runtime W),
      BuiltinReturns input.atom_table.deref runtime → FoldReplayInput linked runtime) :
    ∃ (exports : Exports) (target : Program) (pass : ProgramPassUnder (BuiltinReturns input.atom_table.deref))
      (run : FoldExecution input output fi initial final useExec) (linked : LinkedFold run source target),
      ReferenceExternalEntries output exports ∧
      CoreToFullSsa.program output exports = some target ∧
      pass.apply source = target ∧
      ∀ {W : Type} (runtime : Runtime W), BuiltinReturns input.atom_table.deref runtime →
        FoldReplayFacts linked runtime := by
  obtain ⟨run⟩ := fold_execution executed
  obtain ⟨edit, original, shape⟩ := run.function_edit
  obtain ⟨target, after⟩ := lowered edit
  obtain ⟨linked⟩ := linked_fold original shape before after entries declarations
  have relocated := reference_external_relocation edit.replacement (layout := edit.pcLayout)
    (fun _ _ placed => FunctionPlacement.entry (run := edit) placed) entries
  have facts {W : Type} (runtime : Runtime W) (valid : BuiltinReturns input.atom_table.deref runtime) :
      FoldReplayFacts linked runtime := by
    have inputFacts := replay run target linked runtime valid
    have builtins : BifDestinationFacts linked.code.original runtime fi :=
      valid.destination_facts linked.code.original ⟨input, external, before⟩
        inputFacts.checks.verified inputFacts.checks.codeFit (imports run target linked runtime)
    exact inputFacts.facts builtins
  have sound {W : Type} (runtime : Runtime W) (valid : BuiltinReturns input.atom_table.deref runtime) :
      ProgramPipelineSound runtime source target :=
    linked.linked.soundUnder (linked.replay_of_rules (facts runtime valid).rules)
  exact ⟨edit.pcLayout.exports external, target, ProgramPassUnder.forProgram sound, run, linked, relocated,
    after, ProgramPassUnder.forProgram_apply sound, facts⟩

end BeamcProofs.Opt.FullPassSound.Fold
