import BeamcProofs.Opt.FullPassSound.ProgramPassUnder
import BeamcProofs.Opt.Extracted.ForwardRewrite
import BeamcProofs.Refine.Stage

namespace BeamcProofs.Opt.FullPassSound

open Spec FullMachine
open Opt.Extracted

/-- Structural invariants preserved across a production optimization stage:
exported call entry availability, function signatures, and the atom table. -/
structure StageBoundary (source target : FullSsa.Program) : Prop where
  exports : ∀ call : ExportedCall, (call.entry target).isSome = (call.entry source).isSome
  signatures : funSignatures target.funs = funSignatures source.funs
  atoms : target.atomTable = source.atomTable

theorem StageBoundary.refl (program : FullSsa.Program) : StageBoundary program program where
  exports := fun _ => rfl
  signatures := rfl
  atoms := rfl

theorem StageBoundary.trans {a b c : FullSsa.Program}
    (ab : StageBoundary a b) (bc : StageBoundary b c) : StageBoundary a c where
  exports := fun call => (bc.exports call).trans (ab.exports call)
  signatures := bc.signatures.trans ab.signatures
  atoms := bc.atoms.trans ab.atoms

/-- The remaining dynamic obligations beyond finite observable trace refinement
(`ForwardRewrite.Refines`): infinite-execution visible-prefix replay and
preservation of the reachable local preemption certificate. -/
structure StageProgress (contract : ProgramPassContract) (source target : FullSsa.Program) : Prop where
  infinite : ∀ {World : Type} (runtime : Runtime World),
    contract runtime → source.RuntimeLinked runtime →
    ∀ (call : ExportedCall) (process : Process World) {t s : Point},
      call.ValidFor source → call.entry target = some t → call.entry source = some s →
      InfiniteTraceRefinesAt (FullSsa.step runtime target) (FullSsa.step runtime source)
        (State.initial t process call.args) (State.initial s process call.args)
  preemption : ∀ {World : Type} (runtime : Runtime World),
    contract runtime → source.RuntimeLinked runtime →
    PreemptionCertificate (reachableLocalStep runtime source) →
    Nonempty (PreemptionCertificate (reachableLocalStep runtime target))

theorem StageProgress.refl (contract : ProgramPassContract) (program : FullSsa.Program) :
    StageProgress contract program program where
  infinite := by
    intro World runtime _ _ call process t s _ ht hs
    rw [ht] at hs
    cases hs
    exact InfiniteTraceRefines.refl _ _
  preemption := fun _ _ _ cert => ⟨cert⟩

theorem StageProgress.weakenContract {c c' : ProgramPassContract}
    {source target : FullSsa.Program}
    (weaken : ∀ {World : Type} (runtime : Runtime World), c' runtime → c runtime)
    (progress : StageProgress c source target) : StageProgress c' source target where
  infinite := fun runtime valid => progress.infinite runtime (weaken runtime valid)
  preemption := fun runtime valid => progress.preemption runtime (weaken runtime valid)

/-- A single verified production optimization stage from `source` to `target`
under runtime contract `contract`. Both full `ProgramPass` / `ProgramPassUnder`
certificates and `ForwardRewrite.Refines`-based extracted pass proofs lift
uniformly into this stage abstraction. -/
structure ProductionOptStage (contract : ProgramPassContract)
    (source target : FullSsa.Program) : Prop where
  sound : ∀ {World : Type} (runtime : Runtime World),
    contract runtime → ProgramPipelineSound runtime source target

theorem ProductionOptStage.ofIdentity (contract : ProgramPassContract)
    {source target : FullSsa.Program} (same : source = target) :
    ProductionOptStage contract source target := by
  subst same
  exact ⟨fun runtime _ => ProgramPipelineSound.refl runtime source⟩

theorem ProductionOptStage.weakenContract {c c' : ProgramPassContract}
    {source target : FullSsa.Program}
    (weaken : ∀ {World : Type} (runtime : Runtime World), c' runtime → c runtime)
    (stage : ProductionOptStage c source target) :
    ProductionOptStage c' source target :=
  ⟨fun runtime valid => stage.sound runtime (weaken runtime valid)⟩

theorem ProductionOptStage.ofProgramPassUnder {contract : ProgramPassContract}
    (pass : ProgramPassUnder contract) (source : FullSsa.Program) :
    ProductionOptStage contract source (pass.apply source) :=
  ⟨fun runtime valid => pass.sound runtime source valid⟩

theorem ProductionOptStage.ofProgramPass (contract : ProgramPassContract)
    (pass : ProgramPass) (source : FullSsa.Program) :
    ProductionOptStage contract source (pass.apply source) :=
  .ofProgramPassUnder (pass.withContract contract) source

/-- Promote a single verified stage to a `ProgramPassUnder contract` for
interoperability with `decodeToProgramPipelineUnder`. -/
noncomputable def ProductionOptStage.toProgramPassUnder {contract : ProgramPassContract}
    {source target : FullSsa.Program} (stage : ProductionOptStage contract source target) :
    ProgramPassUnder contract :=
  ProgramPassUnder.forProgram stage.sound

theorem ProductionOptStage.toProgramPassUnder_apply {contract : ProgramPassContract}
    {source target : FullSsa.Program} (stage : ProductionOptStage contract source target) :
    stage.toProgramPassUnder.apply source = target :=
  ProgramPassUnder.forProgram_apply stage.sound

/-- Lift any extracted pass proof producing `ForwardRewrite.Refines` into a
`ProductionOptStage`, keeping the structural boundary and infinite/preemption
progress obligations explicit. -/
theorem ProductionOptStage.ofRefines {contract : ProgramPassContract}
    {source target : FullSsa.Program}
    (boundary : StageBoundary source target)
    (refines : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor source → call.entry target = some t → call.entry source = some s →
        ForwardRewrite.Refines runtime source target
          (State.initial s process call.args) (State.initial t process call.args))
    (progress : StageProgress contract source target) :
    ProductionOptStage contract source target where
  sound := fun runtime valid =>
    { exports := boundary.exports
      signatures := boundary.signatures
      atoms := boundary.atoms
      finite := fun linked call process {_ _} validCall ht hs =>
        (refines runtime valid linked call process validCall ht hs).1
      infinite := progress.infinite runtime valid
      preemption := progress.preemption runtime valid }

/-! ## Resumable stages

`ProductionOptStage.sound` is stated from the entry states (`ProgramPipelineSound`) and so forgets
how the two programs' states relate after a process blocks and is woken up. A resumable stage also
hands over, from every valid exported call, the stage's own state relation as a `SafeHop`
(`Refine/Resumable.lean`): a ranked simulation of the resumed semantics (`resumeStep`) under which
a stuck target is matched by a stuck source. `ProductionOptStageR` is the migration form; once every
production constructor provides it, it replaces `ProductionOptStage`.

Inherited scope limits (scoreboard rows, not new premises):
* `OPT-EXT`: the instances for DCE, GVN and Fold go through `LinkedReference`, whose reference
  lowering covers only the programs `CoreToFullSsa` translates without extended rows.
* `OPT-BLOCK`: `CoreToFullSsa` lowers no receive wait today (`Licm.reference_step_unblocked`).
  Some pass proofs discharge the `.blocked` case with that lemma; for the instances that reuse
  them the `suspended` case is vacuous under the current translation and has to be proved when
  the translation produces receive rows. Checked by a transitive dependency closure (with a
  positive control): of the migrated instances, `ofFoldLiteralInputsWithBitmap`, `ofLicmVerified`
  (whose round simulation discharges `suspended` by `ReadyRound.unsuspended`) and
  `ofPeepholeVerified` (whose simulation discharges it directly) depend on it; GVN, DCE,
  forwarding, remove-unreachable, merge-blocks and the cleanup composition do not.
  The interface itself assumes nothing about blocking.
* `StageResumable` lowers both sides with the same `external`; stages that relocate exports
  (`pcLayout.exports external`) are bridged under `ExternalWithoutCode`, where relocation is the
  identity. -/

/-- The resumable obligation of a stage: from every valid exported call, a `SafeHop` between the
entry states, for every runtime satisfying the stage's contract. -/
def StageHop (contract : ProgramPassContract) (source target : FullSsa.Program) : Prop :=
  ∀ {World : Type} (runtime : Runtime World), contract runtime → source.RuntimeLinked runtime →
    ∀ (call : ExportedCall) (process : Process World) {t s : Point},
      call.ValidFor source → call.entry target = some t → call.entry source = some s →
      Top.SafeHop (FullSsa.step runtime target) (FullSsa.step runtime source)
        (State.initial t process call.args) (State.initial s process call.args)

/-- A production stage that also hands over its simulation, resumably. -/
structure ProductionOptStageR (contract : ProgramPassContract)
    (source target : FullSsa.Program) : Prop extends ProductionOptStage contract source target where
  hop : StageHop contract source target

/-- The identity simulation of a step function. -/
def StutteringSimulation.identity {S : Type} (step : StepFn S) : StutteringSimulation step step where
  related := fun t s => t = s
  rank := fun _ _ => 0
  continuing := by
    intro t s related output t' executed
    subst related
    exact ⟨1, output ++ [], t', .cons executed (.nil _), rfl, by simp, by omega⟩
  finished := by
    intro t s related output final executed
    subst related
    exact ⟨0, [], output, t, .nil _, executed, by simp⟩
  suspended := by
    intro t s related output t' executed
    subst related
    exact ⟨0, [], output, t, t', .nil _, executed, rfl, by simp⟩

theorem safeHop_refl {S : Type} (step : StepFn S) (start : S) : Top.SafeHop step step start start :=
  fun _ => ⟨Top.ResumableHop.ofStuttering (StutteringSimulation.identity step) rfl
    (fun {t s} related stuck => ⟨0, [], s, .nil _, by
      change t = s at related
      subst related
      exact stuck⟩)⟩

theorem StageHop.refl (contract : ProgramPassContract) (program : FullSsa.Program) :
    StageHop contract program program := by
  intro World runtime _ _ call process t s _ ht hs
  rw [ht] at hs
  cases hs
  exact safeHop_refl _ _

theorem StageHop.weakenContract {c c' : ProgramPassContract} {source target : FullSsa.Program}
    (weaken : ∀ {World : Type} (runtime : Runtime World), c' runtime → c runtime)
    (hop : StageHop c source target) : StageHop c' source target :=
  fun runtime valid => hop runtime (weaken runtime valid)

/-- Hops compose along a stage chain: the middle entry exists, is valid and is linked by the
first stage's boundary (`ProgramPipelineSound`), and `SafeHop.trans` transfers source safety. -/
theorem StageHop.trans {contract : ProgramPassContract} {a b c : FullSsa.Program}
    (ab : ProductionOptStage contract a b) (bc : ProductionOptStage contract b c)
    (hopAB : StageHop contract a b) (hopBC : StageHop contract b c) : StageHop contract a c := by
  intro World runtime valid linked call process u s validCall hu hs
  have first := ab.sound runtime valid
  have second := bc.sound runtime valid
  have present : (call.entry b).isSome := by rw [← second.exports call, hu]; rfl
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp present
  have midValid : call.ValidFor b := by
    simpa only [ExportedCall.ValidFor, first.signatures] using validCall
  have midLinked := FullSsa.Program.runtimeLinked_of_atoms first.atoms linked
  exact Top.SafeHop.trans (hopAB runtime valid linked call process validCall hm hs)
    (hopBC runtime valid midLinked call process midValid hu hm)

theorem ProductionOptStageR.ofIdentity (contract : ProgramPassContract)
    {source target : FullSsa.Program} (same : source = target) :
    ProductionOptStageR contract source target := by
  subst same
  exact ⟨.ofIdentity contract rfl, StageHop.refl contract source⟩

theorem ProductionOptStageR.weakenContract {c c' : ProgramPassContract}
    {source target : FullSsa.Program}
    (weaken : ∀ {World : Type} (runtime : Runtime World), c' runtime → c runtime)
    (stage : ProductionOptStageR c source target) : ProductionOptStageR c' source target :=
  ⟨stage.toProductionOptStage.weakenContract weaken, StageHop.weakenContract weaken stage.hop⟩

theorem ProductionOptStageR.trans {contract : ProgramPassContract} {a b c : FullSsa.Program}
    (ab : ProductionOptStageR contract a b) (bc : ProductionOptStageR contract b c) :
    ProductionOptStageR contract a c :=
  ⟨⟨fun runtime valid => (ab.sound runtime valid).trans (bc.sound runtime valid)⟩,
    StageHop.trans ab.toProductionOptStage bc.toProductionOptStage ab.hop bc.hop⟩

open BeamcCore.Opt in
/-- A resumable stage between two lowered programs is the stage obligation of `Top`
(`StageResumable`, `Refine/Stage.lean`) for every runtime meeting its contract. -/
theorem ProductionOptStageR.stageResumable {contract : ProgramPassContract} {World : Type}
    {runtime : Runtime World} (valid : contract runtime) {external : Exports}
    {a b : ssa.SsaProgram} {source target : FullSsa.Program}
    (before : CoreToFullSsa.program (funIndex := none) a external = some source)
    (after : CoreToFullSsa.program (funIndex := none) b external = some target)
    (stage : ProductionOptStageR contract source target) :
    Top.StageResumable runtime external none a b := by
  have sound := stage.sound runtime valid
  refine ⟨source, target, BeamcProofs.Opt.Extracted.CoreToFullSsa.programExt_of_program before,
    BeamcProofs.Opt.Extracted.CoreToFullSsa.programExt_of_program after, sound.atoms, sound.signatures, sound.exports, ?_⟩
  intro call process s t linked validCall hs ht
  exact stage.hop runtime valid linked call process validCall ht hs

/-- A finite, sequentially composed chain of verified production optimization
stages under a shared runtime contract. -/
inductive ProductionPipeline (contract : ProgramPassContract) :
    FullSsa.Program → FullSsa.Program → Prop where
  | nil (program : FullSsa.Program) : ProductionPipeline contract program program
  | cons {source middle target : FullSsa.Program} :
      ProductionOptStage contract source middle →
      ProductionPipeline contract middle target →
      ProductionPipeline contract source target

theorem ProductionPipeline.single {contract : ProgramPassContract}
    {source target : FullSsa.Program} (stage : ProductionOptStage contract source target) :
    ProductionPipeline contract source target :=
  .cons stage (.nil target)

theorem ProductionPipeline.append {contract : ProgramPassContract}
    {a b c : FullSsa.Program}
    (first : ProductionPipeline contract a b) (second : ProductionPipeline contract b c) :
    ProductionPipeline contract a c := by
  induction first with
  | nil _ => exact second
  | cons stage _ ih => exact .cons stage (ih second)

theorem ProductionPipeline.weakenContract {c c' : ProgramPassContract}
    {source target : FullSsa.Program}
    (weaken : ∀ {World : Type} (runtime : Runtime World), c' runtime → c runtime)
    (pipeline : ProductionPipeline c source target) :
    ProductionPipeline c' source target := by
  induction pipeline with
  | nil program => exact .nil program
  | cons stage _ ih => exact .cons (stage.weakenContract weaken) ih

theorem ProductionPipeline.ofProgramPassesUnder {contract : ProgramPassContract}
    (passes : List (ProgramPassUnder contract)) (source : FullSsa.Program) :
    ProductionPipeline contract source (optimizeProgramsUnder passes source) := by
  induction passes generalizing source with
  | nil => exact .nil source
  | cons pass rest ih =>
    simpa only [optimizeProgramsUnder, List.foldl_cons] using
      ProductionPipeline.cons (.ofProgramPassUnder pass source) (ih (pass.apply source))

theorem ProductionPipeline.ofProgramPasses (contract : ProgramPassContract)
    (passes : List ProgramPass) (source : FullSsa.Program) :
    ProductionPipeline contract source (optimizePrograms passes source) := by
  induction passes generalizing source with
  | nil => exact .nil source
  | cons pass rest ih =>
    simpa only [optimizePrograms, List.foldl_cons] using
      ProductionPipeline.cons (.ofProgramPass contract pass source) (ih (pass.apply source))

theorem ProductionPipeline.sound {contract : ProgramPassContract}
    {source target : FullSsa.Program} (pipeline : ProductionPipeline contract source target)
    {World : Type} (runtime : Runtime World) (valid : contract runtime) :
    ProgramPipelineSound runtime source target := by
  induction pipeline with
  | nil program => exact ProgramPipelineSound.refl runtime program
  | cons stage _ ih => exact (stage.sound runtime valid).trans ih

/-- Promote a whole verified `ProductionPipeline` to a single
`ProgramPassUnder contract`. -/
noncomputable def ProductionPipeline.toProgramPassUnder {contract : ProgramPassContract}
    {source target : FullSsa.Program} (pipeline : ProductionPipeline contract source target) :
    ProgramPassUnder contract :=
  ProgramPassUnder.forProgram pipeline.sound

theorem ProductionPipeline.toProgramPassUnder_apply {contract : ProgramPassContract}
    {source target : FullSsa.Program} (pipeline : ProductionPipeline contract source target) :
    pipeline.toProgramPassUnder.apply source = target :=
  ProgramPassUnder.forProgram_apply pipeline.sound

end BeamcProofs.Opt.FullPassSound
