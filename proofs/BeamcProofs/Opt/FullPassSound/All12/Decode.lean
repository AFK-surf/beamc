import BeamcProofs.Opt.FullPassSound.Unbox
import BeamcProofs.Opt.FullPassSound.Dce.ProgramPass
import BeamcProofs.Opt.FullPassSound.Licm.ProgramPass
import BeamcProofs.Opt.FullPassSound.Fold.InstalledLocalReplay
import BeamcProofs.Opt.FullPassSound.Fold.FoldPeepholeFacts
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeProgramPass
import BeamcProofs.Opt.FullPassSound.All12.ProductionStage
import BeamcProofs.Sim.BeamToSsa.DecodeBridge

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result beamc_core
open Frontend Spec FullMachine
open Sim.BeamToSsa
open Sim.BeamToSsa.FullTrace (compile)

private theorem localQuietOfStepEq {runtime : Runtime World}
    {target source : FullSsa.Program}
    (steps : FullSsa.step runtime target = FullSsa.step runtime source)
    (points : (ssaLocalPoint target : State World → Bool) = ssaLocalPoint source) :
    QuietRunRefines (ssaLocalStep runtime target) (ssaLocalStep runtime source) := by
  rw [ssaLocalStep_congr steps points]
  exact QuietRunRefines.refl _

private theorem fold_localQuiet (runtime : Runtime World) (program : FullSsa.Program) :
    QuietRunRefines (ssaLocalStep runtime (foldIntegers program)) (ssaLocalStep runtime program) :=
  localQuietOfStepEq (funext (foldIntegers_step runtime program))
    (ssaLocalPoint_map foldIntBlock (fun _ => rfl) (by intro block; cases block <;> rfl))

private theorem selfCopy_localQuiet (runtime : Runtime World) (program : FullSsa.Program) :
    QuietRunRefines (ssaLocalStep runtime (eliminateSelfCopies program)) (ssaLocalStep runtime program) :=
  localQuietOfStepEq (funext (eliminateSelfCopies_step runtime program))
    (ssaLocalPoint_map eliminateSelfCopy (fun _ => rfl) (by
      intro block
      unfold eliminateSelfCopy
      split
      · split <;> rfl
      · rfl))

private theorem tco_localQuiet (runtime : Runtime World) (program : FullSsa.Program) :
    QuietRunRefines (ssaLocalStep runtime (eliminateLocalTailCalls program)) (ssaLocalStep runtime program) :=
  localQuietOfStepEq (funext (eliminateLocalTailCalls_step runtime program))
    (ssaLocalPoint_map tcoBlock (fun _ => rfl) (by
      intro block
      unfold tcoBlock
      split <;> rfl))

private theorem forward_localQuiet (runtime : Runtime World) (program : FullSsa.Program) :
    QuietRunRefines (ssaLocalStep runtime (threadForwardBranches program)) (ssaLocalStep runtime program) := by
  intro pointId edges checks _ _ _ run
  exact threadForwardBranches_localQuietRun runtime program pointId edges checks run

private theorem unbox_localQuiet (runtime : Runtime World) (program : FullSsa.Program) :
    QuietRunRefines (ssaLocalStep runtime (unboxLiterals program)) (ssaLocalStep runtime program) :=
  localQuietOfStepEq (funext (unboxLiterals_step runtime program)) (unboxLiterals_localPoint program)

noncomputable def legacyProgramPasses : List ProgramPass :=
  [foldPass.toProgramPass (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fold_localQuiet (fun _ _ => by intro _ _ h; exact h),
    selfCopyPass.toProgramPass (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) selfCopy_localQuiet (fun _ _ => by intro _ _ h; exact h),
    localTailCallPass.toProgramPass (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) tco_localQuiet (fun _ _ => by intro _ _ h; exact h),
    forwardBranchPass.toProgramPass (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) forward_localQuiet (fun _ _ => by intro _ _ h; exact h),
    literalUnboxPass.toProgramPass (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) unbox_localQuiet (fun _ _ => by intro _ _ h; exact h)]

def decodeToProgramPipeline (passes : List ProgramPass) (link : Linkage) (bytes : Slice U8) :
    Result (core.result.Result (Option FullSsa.Program) CompileError) := do
  let decoded ← decodeToFullSsa link bytes
  match decoded with
  | .Err error => ok (.Err error)
  | .Ok source => ok (.Ok (source.map (optimizePrograms passes)))

structure ByteProgramPipelineSound (link : Linkage) (bytes : Slice U8) (runtime : Runtime World)
    (source : FullBeam.Program) (target : FullSsa.Program) : Prop where
  exports : ∀ call : ExportedCall,
    (call.entry target).isSome = (call.entry (compile source)).isSome
  signatures : funSignatures target.funs = funSignatures (compile source).funs
  atoms : target.atomTable = (compile source).atomTable
  finite : (compile source).RuntimeLinked runtime → ∀ (call : ExportedCall) (process : Process World) {t s : Point},
    call.ValidFor (compile source) →
    call.entry target = some t → call.entry (compile source) = some s →
    ObservableTraceRefines (executionTraces runtime target (State.initial t process call.args))
      (byteTraces link bytes runtime (State.initial s process call.args))
  infinite : (compile source).RuntimeLinked runtime → ∀ (call : ExportedCall) (process : Process World) {t s : Point},
    call.ValidFor (compile source) →
    call.entry target = some t → call.entry (compile source) = some s →
    ∀ states events, InfiniteRun (FullSsa.step runtime target)
        (State.initial t process call.args) states events →
      ∃ sourceStates sourceEvents,
        byteInfinite link bytes runtime (State.initial s process call.args) sourceStates sourceEvents ∧
        ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix events visible
  preemption : (compile source).RuntimeLinked runtime → PreemptionCertificate (beamLocalStep runtime source) →
    Nonempty (PreemptionCertificate (reachableLocalStep runtime target))

/-- Combine the byte semantics with a certificate for this particular target
program. The optimizer can supply the certificate after linking its output. -/
theorem ByteProgramPipelineSound.ofProgramPipeline {link bytes} {runtime : Runtime World}
    {source : FullBeam.Program} {target : FullSsa.Program}
    (byteProgram : ByteProgram link bytes source)
    (sound : ProgramPipelineSound runtime (compile source) target) :
    ByteProgramPipelineSound link bytes runtime source target := by
  refine ⟨sound.exports, sound.signatures, sound.atoms, ?_, ?_, ?_⟩
  · intro linked call process t s valid ht hs
    let initial := State.initial s process call.args
    have decoded : TraceRefines (executionTraces runtime (compile source) initial)
        (byteTraces link bytes runtime initial) := by
      intro trace run
      exact ⟨source, byteProgram, FullTrace.trace_refines runtime source initial trace run⟩
    exact TraceRefines.trans (sound.finite linked call process valid ht hs)
      (ObservableTraceRefines.of_traceRefines decoded)
  · intro linked call process t s valid ht hs states events execution
    obtain ⟨sourceStates, sourceEvents, replay, prefixes⟩ :=
      sound.infinite linked call process valid ht hs states events execution
    have original := (FullTrace.infinite_execution_simulates runtime source _
      sourceStates sourceEvents).mp replay
    exact ⟨sourceStates, sourceEvents, ⟨source, byteProgram, original⟩, prefixes⟩
  · intro linked cert
    rw [← compile_localStep runtime source] at cert
    exact sound.preemption linked (cert.restrict (ProgramReachable runtime (compile source)))

theorem beam_bytes_to_program_pipeline_refines (passes : List ProgramPass) (link : Linkage)
    (bytes : Slice U8) (runtime : Runtime World) (m : beam.BeamModule)
    (decoded : beam.decode_module bytes = ok (.Ok m)) (supported : Representable link m) :
    ∃ source, ByteProgram link bytes source ∧
      decodeToProgramPipeline passes link bytes =
        ok (.Ok (some (optimizePrograms passes (compile source)))) ∧
      ByteProgramPipelineSound link bytes runtime source (optimizePrograms passes (compile source)) := by
  obtain ⟨source, hbytes, decodeSsa, _⟩ :=
    beam_bytes_to_full_ssa_refines link bytes runtime m decoded supported
  have sound := optimizePrograms_sound passes runtime (compile source)
  refine ⟨source, hbytes, ?_, .ofProgramPipeline hbytes sound⟩
  simp only [decodeToProgramPipeline, decodeSsa, bind_ok, Option.map_some]


theorem decodeToProgramPipeline_of_first (pass : ProgramPass) (passes : List ProgramPass)
    (link : Linkage) (bytes : Slice U8) {source target : FullSsa.Program}
    (decodedSource : decodeToFullSsa link bytes = ok (.Ok (some source)))
    (transformed : pass.apply source = target) :
    decodeToProgramPipeline (pass :: passes) link bytes =
      ok (.Ok (some (optimizePrograms passes target))) := by
  simp only [decodeToProgramPipeline, decodedSource, bind_ok, Option.map_some,
    optimizePrograms, List.foldl_cons, transformed]

/-- Lower the actual linked production GVN output before applying the rest
of the pipeline. The GVN certificate uses the production key type theorem. -/
theorem decodeToProgramPipeline_production_gvn
    {input optimized : BeamcCore.Opt.ssa.SsaProgram} {index : Usize} {removed : U32}
    {run : Gvn.GvnExecution input optimized index removed} {source target : FullSsa.Program}
    (linked : Gvn.LinkedGvn run source target) (domain : Gvn.GvnInputDomain run)
    (passes : List ProgramPass) (link : Linkage) (bytes : Slice U8)
    (decodedSource : decodeToFullSsa link bytes = ok (.Ok (some source))) :
    decodeToProgramPipeline (linked.programPass domain :: passes) link bytes =
      ok (.Ok (some (optimizePrograms passes target))) :=
  decodeToProgramPipeline_of_first _ passes link bytes decodedSource (linked.programPass_apply domain)

section ProductionDce

variable {input optimized : BeamcCore.Opt.ssa.SsaProgram} {index : Usize}
  {run : Dce.DceExecution input optimized index} {source target : FullSsa.Program}
  {external : Exports}

theorem decodeToProgramPipeline_production_dce (passes : List ProgramPass) (link : Linkage)
    (bytes : Slice U8) (domain : Dce.DceInputDomain run source)
    (before : Opt.Extracted.CoreToFullSsa.program input external = some source)
    (after : Opt.Extracted.CoreToFullSsa.program optimized (run.edit.pcLayout.exports external) = some target)
    (entries : Gvn.ReferenceExternalEntries input external)
    (code : Gvn.ReferenceEditCode run.edit source target)
    (decodedSource : decodeToFullSsa link bytes = ok (.Ok (some source))) :
    decodeToProgramPipeline (Dce.programPass domain before after entries code :: passes) link bytes =
      ok (.Ok (some (optimizePrograms passes target))) :=
  decodeToProgramPipeline_of_first _ passes link bytes decodedSource
    (Dce.programPass_apply domain before after entries code)

/-- The first pipeline step is the literal linked output of the extracted
DCE run. All later passes use the standard composition theorem. -/
theorem beam_bytes_to_production_dce_pipeline (passes : List ProgramPass) (link : Linkage)
    (bytes : Slice U8) (runtime : Runtime World) (m : beam.BeamModule)
    (decoded : beam.decode_module bytes = ok (.Ok m)) (supported : Representable link m)
    (domain : Dce.DceInputDomain run source)
    (before : Opt.Extracted.CoreToFullSsa.program input external = some source)
    (after : Opt.Extracted.CoreToFullSsa.program optimized (run.edit.pcLayout.exports external) = some target)
    (entries : Gvn.ReferenceExternalEntries input external)
    (code : Gvn.ReferenceEditCode run.edit source target)
    (decodedSource : decodeToFullSsa link bytes = ok (.Ok (some source))) :
    ∃ original, ByteProgram link bytes original ∧
      decodeToProgramPipeline (Dce.programPass domain before after entries code :: passes) link bytes =
        ok (.Ok (some (optimizePrograms passes target))) ∧
      ByteProgramPipelineSound link bytes runtime original (optimizePrograms passes target) := by
  have optimizedOutput := decodeToProgramPipeline_production_dce passes link bytes domain before after
    entries code decodedSource
  obtain ⟨original, originates, found, sound⟩ :=
    beam_bytes_to_program_pipeline_refines
      (Dce.programPass domain before after entries code :: passes) link bytes runtime m decoded supported
  have equal := Option.some.inj (core.result.Result.Ok.inj (Result.ok_injective
    (found.symm.trans optimizedOutput)))
  exact ⟨original, originates, optimizedOutput, equal ▸ sound⟩

end ProductionDce

/-- The three linked program boundaries of the production motion and
cleanup pipeline, with each real output serving as the next input. -/
structure GvnLicmDcePipeline (source target : FullSsa.Program) where
  afterGvn : FullSsa.Program
  afterLicm : FullSsa.Program
  gvn : ProgramPass
  licm : ProgramPass
  dce : ProgramPass
  gvnResult : gvn.apply source = afterGvn
  licmResult : licm.apply afterGvn = afterLicm
  dceResult : dce.apply afterLicm = target

def GvnLicmDcePipeline.passes {source target : FullSsa.Program} (pipeline : GvnLicmDcePipeline source target) :
    List ProgramPass :=
  [pipeline.gvn, pipeline.licm, pipeline.dce]

theorem GvnLicmDcePipeline.result {source target : FullSsa.Program} (pipeline : GvnLicmDcePipeline source target) :
    optimizePrograms pipeline.passes source = target := by
  simp only [GvnLicmDcePipeline.passes, optimizePrograms, List.foldl_cons, List.foldl_nil,
    pipeline.gvnResult, pipeline.licmResult, pipeline.dceResult]

/-- Compose the production GVN key proof, every actual LICM round, and
the real DCE arena replacement. The result is the exact final lowering. -/
theorem production_gvn_licm_dce_pipeline
    {input afterGvn afterLicm optimized : BeamcCore.Opt.ssa.SsaProgram}
    {gvnIndex licmIndex dceIndex : Usize} {removed moved : U32} {fx fx' : BeamcCore.Opt.opt.facts.Facts}
    {gvn : Gvn.GvnExecution input afterGvn gvnIndex removed} {source gvnTarget : FullSsa.Program}
    (linked : Gvn.LinkedGvn gvn source gvnTarget) (gvnDomain : Gvn.GvnInputDomain gvn)
    (executed : BeamcCore.Opt.opt.licm.licm afterGvn licmIndex fx = ok (moved, afterLicm, fx'))
    (licmDomain : Licm.CheckedHoistRounds licmIndex afterGvn fx (Licm.production_licm_rounds executed))
    (dce : Dce.DceExecution afterLicm optimized dceIndex)
    (dceDomain : ∀ {external program}, Opt.Extracted.CoreToFullSsa.program afterLicm external = some program →
      Dce.DceInputDomain dce program) :
    ∃ (external : Exports) (target : FullSsa.Program),
      Opt.Extracted.CoreToFullSsa.program optimized external = some target ∧
      Nonempty (GvnLicmDcePipeline source target) := by
  have externalEntries := Gvn.reference_external_relocation gvn.functionEdit.replacement (layout := gvn.functionEdit.pcLayout)
    (fun _ _ placed => FunctionPlacement.entry (run := gvn.functionEdit) placed) linked.externalEntries
  obtain ⟨middleExternal, middle, licm, middleEntries, middleLowering, licmResult⟩ :=
    Licm.production_licm_program_pass executed linked.targetTranslation externalEntries licmDomain
  have domain := dceDomain middleLowering
  obtain ⟨target, targetLowering⟩ := dce.reference_lowering middleLowering domain.blocksFit domain.declarations
  obtain ⟨code⟩ := dce.selected_code middleLowering targetLowering
  exact ⟨dce.edit.pcLayout.exports middleExternal, target, targetLowering,
    ⟨⟨gvnTarget, middle, linked.programPass gvnDomain, licm,
      Dce.programPass domain middleLowering targetLowering middleEntries code,
      linked.programPass_apply gvnDomain, licmResult,
      Dce.programPass_apply domain middleLowering targetLowering middleEntries code⟩⟩⟩

theorem GvnLicmDcePipeline.decode {source target : FullSsa.Program} (pipeline : GvnLicmDcePipeline source target)
    (passes : List ProgramPass) (link : Linkage) (bytes : Slice U8)
    (decodedSource : decodeToFullSsa link bytes = ok (.Ok (some source))) :
    decodeToProgramPipeline (pipeline.passes ++ passes) link bytes =
      ok (.Ok (some (optimizePrograms passes target))) := by
  have combined : optimizePrograms (pipeline.passes ++ passes) source = optimizePrograms passes target := by
    have result := pipeline.result
    unfold optimizePrograms at result ⊢
    rw [List.foldl_append, result]
  simp only [decodeToProgramPipeline, decodedSource, bind_ok, Option.map_some, combined]

theorem beam_bytes_to_production_gvn_licm_dce_pipeline
    {source target : FullSsa.Program} (pipeline : GvnLicmDcePipeline source target)
    (passes : List ProgramPass) (link : Linkage) (bytes : Slice U8) (runtime : Runtime World)
    (m : beam.BeamModule) (decoded : beam.decode_module bytes = ok (.Ok m)) (supported : Representable link m)
    (decodedSource : decodeToFullSsa link bytes = ok (.Ok (some source))) :
    ∃ original, ByteProgram link bytes original ∧
      decodeToProgramPipeline (pipeline.passes ++ passes) link bytes =
        ok (.Ok (some (optimizePrograms passes target))) ∧
      ByteProgramPipelineSound link bytes runtime original (optimizePrograms passes target) := by
  have optimized := pipeline.decode passes link bytes decodedSource
  obtain ⟨original, originates, found, sound⟩ :=
    beam_bytes_to_program_pipeline_refines (pipeline.passes ++ passes) link bytes runtime m decoded supported
  have equal := Option.some.inj (core.result.Result.Ok.inj (Result.ok_injective (found.symm.trans optimized)))
  exact ⟨original, originates, optimized, equal ▸ sound⟩

/-- The linked output of each production invocation is the input to the
next pass, with the same module and export relocation used throughout. -/
structure GvnLicmFoldPeepholeDcePipeline (contract : ProgramPassContract)
    (source target : FullSsa.Program) where
  afterGvn : FullSsa.Program
  afterLicm : FullSsa.Program
  afterFold : FullSsa.Program
  afterPeephole : FullSsa.Program
  gvn : ProgramPassUnder contract
  licm : ProgramPassUnder contract
  fold : ProgramPassUnder contract
  peephole : ProgramPassUnder contract
  dce : ProgramPassUnder contract
  gvnResult : gvn.apply source = afterGvn
  licmResult : licm.apply afterGvn = afterLicm
  foldResult : fold.apply afterLicm = afterFold
  peepholeResult : peephole.apply afterFold = afterPeephole
  dceResult : dce.apply afterPeephole = target

def GvnLicmFoldPeepholeDcePipeline.passes {contract : ProgramPassContract} {source target : FullSsa.Program}
    (pipeline : GvnLicmFoldPeepholeDcePipeline contract source target) : List (ProgramPassUnder contract) :=
  [pipeline.gvn, pipeline.licm, pipeline.fold, pipeline.peephole, pipeline.dce]

theorem GvnLicmFoldPeepholeDcePipeline.result {contract : ProgramPassContract} {source target : FullSsa.Program}
    (pipeline : GvnLicmFoldPeepholeDcePipeline contract source target) :
    optimizeProgramsUnder pipeline.passes source = target := by
  simp only [GvnLicmFoldPeepholeDcePipeline.passes, optimizeProgramsUnder, List.foldl_cons, List.foldl_nil,
    pipeline.gvnResult, pipeline.licmResult, pipeline.foldResult, pipeline.peepholeResult, pipeline.dceResult]

/-- Thread the exact CoreSSA programs and fact tables returned by the
extracted invocations through the linked five-pass certificate. -/
theorem production_gvn_licm_fold_peephole_dce_pipeline
    {input afterGvn afterLicm afterFold afterPeephole optimized : BeamcCore.Opt.ssa.SsaProgram}
    {gvnIndex licmIndex foldIndex dceIndex : Usize} {removed moved : U32}
    {fx licmFacts foldFacts peepholeFacts : BeamcCore.Opt.opt.facts.Facts} {useExec : Bool}
    {gvn : Gvn.GvnExecution input afterGvn gvnIndex removed} {source gvnTarget : FullSsa.Program}
    (linked : Gvn.LinkedGvn gvn source gvnTarget) (gvnDomain : Gvn.GvnInputDomain gvn)
    (licmExecuted : BeamcCore.Opt.opt.licm.licm afterGvn licmIndex fx = ok (moved, afterLicm, licmFacts))
    (licmDomain : Licm.CheckedHoistRounds licmIndex afterGvn fx (Licm.production_licm_rounds licmExecuted))
    (foldExecuted : BeamcCore.Opt.opt.fold.fold_function afterLicm foldIndex licmFacts useExec =
      ok (afterFold, foldFacts))
    (foldClosures : Dce.checkClosureDeclarations afterLicm afterFold = true)
    (foldLowering : ∀ {external program} (edit : FunctionEdit afterLicm afterFold foldIndex),
      Opt.Extracted.CoreToFullSsa.program afterLicm external = some program →
      ∃ target, Opt.Extracted.CoreToFullSsa.program afterFold (edit.pcLayout.exports external) = some target)
    (foldBuiltinImports : ∀ {before after} (run : Fold.FoldExecution afterLicm afterFold foldIndex licmFacts foldFacts useExec)
      (lowered : Fold.LinkedFold run before after) {W : Type} (runtime : Runtime W),
      Fold.BuiltinFactImports afterLicm.atom_table.deref lowered.code.original runtime)
    (foldChecks : ∀ {before after} (run : Fold.FoldExecution afterLicm afterFold foldIndex licmFacts foldFacts useExec)
      (lowered : Fold.LinkedFold run before after) {W : Type} (runtime : Runtime W),
      Fold.ProductionFoldReplay lowered runtime)
    (peepholeExecuted : BeamcCore.Opt.opt.fold.peephole afterFold foldIndex foldFacts =
      ok (afterPeephole, peepholeFacts))
    (peepholeClosures : Dce.checkClosureDeclarations afterFold afterPeephole = true)
    (peepholeLowering : ∀ {external program}
      (run : Fold.PeepholeExecution afterFold afterPeephole foldIndex foldFacts peepholeFacts)
      (coordinates : Fold.PeepholeCoordinates run),
      Opt.Extracted.CoreToFullSsa.program afterFold external = some program →
      ∃ target, Opt.Extracted.CoreToFullSsa.program afterPeephole (coordinates.layout.exports external) = some target)
    (peepholeTable : ∀ (run : Fold.PeepholeExecution afterFold afterPeephole foldIndex foldFacts peepholeFacts),
      Fold.PeepholeFactRowMatches run.original foldFacts foldIndex)
    (peepholeChecks : ∀ {before after external}
      (run : Fold.PeepholeExecution afterFold afterPeephole foldIndex foldFacts peepholeFacts)
      (coordinates : Fold.PeepholeCoordinates run)
      (lowered : Fold.LinkedPeephole run coordinates before after external), Fold.PeepholeReplayChecks lowered)
    (dce : Dce.DceExecution afterPeephole optimized dceIndex)
    (dceDomain : ∀ {external program}, Opt.Extracted.CoreToFullSsa.program afterPeephole external = some program →
      Dce.DceInputDomain dce program) :
    ∃ (external : Exports) (target : FullSsa.Program),
      Opt.Extracted.CoreToFullSsa.program optimized external = some target ∧
      Nonempty (GvnLicmFoldPeepholeDcePipeline (Fold.BuiltinReturns afterLicm.atom_table.deref) source target) := by
  let contract : ProgramPassContract := Fold.BuiltinReturns afterLicm.atom_table.deref
  have externalEntries := Gvn.reference_external_relocation gvn.functionEdit.replacement (layout := gvn.functionEdit.pcLayout)
    (fun _ _ placed => FunctionPlacement.entry (run := gvn.functionEdit) placed) linked.externalEntries
  obtain ⟨_, licmTarget, licm, licmEntries, licmLowered, licmResult⟩ :=
    Licm.production_licm_program_pass licmExecuted linked.targetTranslation externalEntries licmDomain
  obtain ⟨_, foldTarget, fold, _, foldLinked, foldEntries, foldLowered, foldResult, foldValues⟩ :=
    Fold.production_fold_program_pass foldExecuted licmLowered licmEntries foldClosures
      (fun edit => foldLowering edit licmLowered) (fun run _ lowered => foldBuiltinImports run lowered)
      (fun run _ lowered {_} runtime valid =>
        let domain := foldChecks run lowered runtime
        domain.replay (valid.destination_facts lowered.code.original ⟨_, _, lowered.linked.sourceTranslation⟩
          domain.localChecks.verified domain.localChecks.codeFit (foldBuiltinImports run lowered runtime)))
  obtain ⟨external, peepholeTarget, peephole, peepholeEntries, peepholeLowered, peepholeResult⟩ :=
    Fold.production_peephole_program_pass (contract := contract) peepholeExecuted foldLowered foldEntries peepholeClosures
      (fun run coordinates => peepholeLowering run coordinates foldLowered)
      (fun run coordinates _ lowered {_} runtime valid =>
        ⟨peepholeChecks run coordinates lowered,
          Fold.PeepholeSourceFacts.of_fold_output foldLinked lowered (foldValues runtime valid) (peepholeTable run)⟩)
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

def decodeToProgramPipelineUnder {contract : ProgramPassContract} (passes : List (ProgramPassUnder contract))
    (link : Linkage) (bytes : Slice U8) : Result (core.result.Result (Option FullSsa.Program) CompileError) := do
  let decoded ← decodeToFullSsa link bytes
  match decoded with
  | .Err error => ok (.Err error)
  | .Ok source => ok (.Ok (source.map (optimizeProgramsUnder passes)))

theorem GvnLicmFoldPeepholeDcePipeline.decode {contract : ProgramPassContract}
    {source target : FullSsa.Program} (pipeline : GvnLicmFoldPeepholeDcePipeline contract source target)
    (passes : List ProgramPass) (link : Linkage) (bytes : Slice U8)
    (decodedSource : decodeToFullSsa link bytes = ok (.Ok (some source))) :
    decodeToProgramPipelineUnder (pipeline.passes ++ passes.map (·.withContract contract)) link bytes =
      ok (.Ok (some (optimizePrograms passes target))) := by
  have combined : optimizeProgramsUnder (pipeline.passes ++ passes.map (·.withContract contract)) source =
      optimizePrograms passes target := by
    have result := pipeline.result
    unfold optimizeProgramsUnder at result ⊢
    rw [List.foldl_append, result]
    exact optimizeProgramsUnder_lift contract passes target
  simp only [decodeToProgramPipelineUnder, decodedSource, bind_ok, Option.map_some, combined]

theorem beam_bytes_to_production_gvn_licm_fold_peephole_dce_pipeline
    {atoms : Slice String} {source target : FullSsa.Program}
    (pipeline : GvnLicmFoldPeepholeDcePipeline (Fold.BuiltinReturns atoms) source target)
    (passes : List ProgramPass) (link : Linkage) (bytes : Slice U8) (runtime : Runtime World)
    (validRuntime : (Fold.BuiltinReturns atoms) runtime)
    (m : beam.BeamModule) (decoded : beam.decode_module bytes = ok (.Ok m)) (supported : Representable link m)
    (decodedSource : decodeToFullSsa link bytes = ok (.Ok (some source))) :
    ∃ original, ByteProgram link bytes original ∧
      decodeToProgramPipelineUnder (pipeline.passes ++ passes.map (·.withContract (Fold.BuiltinReturns atoms))) link bytes =
        ok (.Ok (some (optimizePrograms passes target))) ∧
      ByteProgramPipelineSound link bytes runtime original (optimizePrograms passes target) := by
  obtain ⟨original, originates, found, _⟩ :=
    beam_bytes_to_full_ssa_refines link bytes runtime m decoded supported
  have equal := Option.some.inj (core.result.Result.Ok.inj (Result.ok_injective (found.symm.trans decodedSource)))
  have sound := optimizeProgramsUnder_sound pipeline.passes runtime source validRuntime
  rw [pipeline.result] at sound
  exact ⟨original, originates, pipeline.decode passes link bytes decodedSource,
    .ofProgramPipeline originates (equal.symm ▸ sound.trans (optimizePrograms_sound passes runtime target))⟩

theorem ProductionPipeline.ofGvnLicmDce (contract : ProgramPassContract)
    {source target : FullSsa.Program} (pipeline : GvnLicmDcePipeline source target) :
    ProductionPipeline contract source target :=
  pipeline.result ▸ .ofProgramPasses contract pipeline.passes source

theorem ProductionPipeline.ofGvnLicmFoldPeepholeDce {contract : ProgramPassContract}
    {source target : FullSsa.Program}
    (pipeline : GvnLicmFoldPeepholeDcePipeline contract source target) :
    ProductionPipeline contract source target :=
  pipeline.result ▸ .ofProgramPassesUnder pipeline.passes source

theorem ProductionPipeline.decode {contract : ProgramPassContract}
    {source target : FullSsa.Program} (pipeline : ProductionPipeline contract source target)
    (passes : List ProgramPass) (link : Linkage) (bytes : Slice U8)
    (decodedSource : decodeToFullSsa link bytes = ok (.Ok (some source))) :
    decodeToProgramPipelineUnder (pipeline.toProgramPassUnder :: passes.map (·.withContract contract)) link bytes =
      ok (.Ok (some (optimizePrograms passes target))) := by
  have combined :
      optimizeProgramsUnder (pipeline.toProgramPassUnder :: passes.map (·.withContract contract)) source =
        optimizePrograms passes target := by
    simp only [optimizeProgramsUnder, List.foldl_cons, pipeline.toProgramPassUnder_apply]
    exact optimizeProgramsUnder_lift contract passes target
  simp only [decodeToProgramPipelineUnder, decodedSource, bind_ok, Option.map_some, combined]

/-- End-to-end byte-to-SSA soundness for any sequentially composed
`ProductionPipeline` (combining GVN, LICM, Fold, Peephole, DCE, and any
extracted production pass stages) followed by trailing certified passes. -/
theorem beam_bytes_to_production_pipeline {contract : ProgramPassContract}
    {source target : FullSsa.Program} (pipeline : ProductionPipeline contract source target)
    (passes : List ProgramPass) (link : Linkage) (bytes : Slice U8) (runtime : Runtime World)
    (validRuntime : contract runtime)
    (m : beam.BeamModule) (decoded : beam.decode_module bytes = ok (.Ok m))
    (supported : Representable link m)
    (decodedSource : decodeToFullSsa link bytes = ok (.Ok (some source))) :
    ∃ original, ByteProgram link bytes original ∧
      decodeToProgramPipelineUnder
          (pipeline.toProgramPassUnder :: passes.map (·.withContract contract)) link bytes =
        ok (.Ok (some (optimizePrograms passes target))) ∧
      ByteProgramPipelineSound link bytes runtime original (optimizePrograms passes target) := by
  obtain ⟨original, originates, found, _⟩ :=
    beam_bytes_to_full_ssa_refines link bytes runtime m decoded supported
  have equal := Option.some.inj (core.result.Result.Ok.inj (Result.ok_injective (found.symm.trans decodedSource)))
  have sound := pipeline.sound runtime validRuntime
  exact ⟨original, originates, pipeline.decode passes link bytes decodedSource,
    .ofProgramPipeline originates (equal.symm ▸ sound.trans (optimizePrograms_sound passes runtime target))⟩

end BeamcProofs.Opt.FullPassSound
