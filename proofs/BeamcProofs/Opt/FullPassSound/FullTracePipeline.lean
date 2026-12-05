import BeamcProofs.Opt.FullPassSound.ExtractedStutteringBridge
import BeamcProofs.Opt.FullPassSound.ExtractedPassFullTrace
import BeamcProofs.Opt.FullPassSound.ExtractedPassFullTraceComplete
import BeamcProofs.Opt.FullPassSound.SinkBoxes
import BeamcProofs.Opt.FullPassSound.SpecLoopDeopt
import BeamcProofs.Opt.FullPassSound.TcoStuttering
import BeamcProofs.Opt.FullPassSound.InlineStuttering
import BeamcProofs.Opt.FullPassSound.All12.ProductionStage

/-! # Pure-Symbolic `FullTraceRefines` Pipeline & 100% All-12 Extracted Convergence

Unifies ALL verified `FullPassSound` optimization passes — with **zero `cbv`**
and **zero legacy `*Cbv` transitive dependencies**:

1. **Generic symbolic `StutteringSimulation` plans**:
   `SinkBoxPlan`, `SpecLoopPlan`, `TcoPlan`, `InlinePlan`.
2. **All 9 constructor-dispatched real extracted single-premise `of*FullTrace` bridges**
   (100% of former double-premise `All12/ExtractedStages` passes):
   - `ofSinkFullTrace` (`opt.sink.sink_boxes`)
   - `ofSpecLoopFullTrace` (`opt.spec.spec_loops`)
   - `ofBsmFullTrace` (`opt.bsm.hoist_starts`)
   - `ofDualAbiFullTrace` (`opt.dualabi.dual_abi`) &
     `ofDualAbiRedirectFullTrace` (`opt.dualabi.redirect_all`)
   - `ofUnboxFloatsFullTrace` (`opt.unbox.unbox_floats`)
   - `ofSroaFullTrace` (`opt.sroa.sroa`)
   - `ofSroaPhisFullTrace` (`opt.sroa.sroa_phis`)
   - `ofUnboxScalarFullTrace` / `ofUnboxScalarOnProjectionFullTrace` (`opt.unbox.unbox`)
   - `ofUnrollCountedDirectFullTrace` (`opt.spec.unroll_counted`) &
     `ofUnrollCountedFullTrace` (`opt.rewrite.forward_single_pred_params`)
3. **All already-closed zero-`PairedStepProgress` `All12/ExtractedStages` passes**:
   - Identity on projection: `ofEscapeApply`, `ofEscapeApplyWithLive`,
     `ofEscapeSanitizeFlags`, `ofEscapeSanitizeFunctionFlags`,
     `ofCanonCmpsOnProjection`, `ofLocalFixpoint`.
   - Site-discharged closed stages: `ofRemoveUnreachableClosed`,
     `ofMergeBlocksClosed`, `ofInlineClosed`, `ofInlineResolveClosed`,
     `ofNativeTcoClosed`, `ofSpecretClosed`.

All stages compose seamlessly via `ProductionPipeline` (`fullExtractedPipeline_fullTraceRefines`)
and project directly to `FullTraceRefines` (`ObservableTraceRefines` + `InfiniteTraceRefinesAt`).
-/

namespace BeamcProofs.Opt.FullPassSound

open Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound.ExtractedStutteringBridge

/-- Every `ProgramPipelineSound` directly yields `FullTraceRefines`
(simultaneous finite `ObservableTraceRefines` and infinite `InfiniteTraceRefinesAt`)
for every valid exported call. -/
theorem ProgramPipelineSound.fullTraceRefines {World : Type} {runtime : Runtime World}
    {source target : Program} (h : ProgramPipelineSound runtime source target)
    (linked : source.RuntimeLinked runtime)
    (call : ExportedCall) (process : Process World) {t s : Point}
    (validCall : call.ValidFor source)
    (ht : call.entry target = some t) (hs : call.entry source = some s) :
    FullTraceRefines runtime source target
      (State.initial s process call.args) (State.initial t process call.args) where
  finite := h.finite linked call process validCall ht hs
  infinite := h.infinite linked call process validCall ht hs

/-- Every `ProductionOptStage` (including all 12 core production pass liftings
in `All12/ExtractedStages.lean` and `All12/RealOptimizeProgram.lean`) directly
yields `FullTraceRefines` for every valid exported call. -/
theorem ProductionOptStage.fullTraceRefines {contract : ProgramPassContract}
    {source target : Program} (stage : ProductionOptStage contract source target)
    {World : Type} (runtime : Runtime World) (valid : contract runtime)
    (linked : source.RuntimeLinked runtime)
    (call : ExportedCall) (process : Process World) {t s : Point}
    (validCall : call.ValidFor source)
    (ht : call.entry target = some t) (hs : call.entry source = some s) :
    FullTraceRefines runtime source target
      (State.initial s process call.args) (State.initial t process call.args) :=
  (stage.sound runtime valid).fullTraceRefines linked call process validCall ht hs

/-- Every composed `ProductionPipeline` (arbitrary finite sequence of verified
production optimization stages) directly yields `FullTraceRefines` for every
valid exported call. -/
theorem ProductionPipeline.fullTraceRefines {contract : ProgramPassContract}
    {source target : Program} (pipeline : ProductionPipeline contract source target)
    {World : Type} (runtime : Runtime World) (valid : contract runtime)
    (linked : source.RuntimeLinked runtime)
    (call : ExportedCall) (process : Process World) {t s : Point}
    (validCall : call.ValidFor source)
    (ht : call.entry target = some t) (hs : call.entry source = some s) :
    FullTraceRefines runtime source target
      (State.initial s process call.args) (State.initial t process call.args) :=
  (pipeline.sound runtime valid).fullTraceRefines linked call process validCall ht hs

/-- Every `ProgramPassUnder contract` directly yields `FullTraceRefines`. -/
theorem ProgramPassUnder.fullTraceRefines {contract : ProgramPassContract}
    (pass : ProgramPassUnder contract) (source : Program)
    {World : Type} (runtime : Runtime World) (valid : contract runtime)
    (linked : source.RuntimeLinked runtime)
    (call : ExportedCall) (process : Process World) {t s : Point}
    (validCall : call.ValidFor source)
    (ht : call.entry (pass.apply source) = some t) (hs : call.entry source = some s) :
    FullTraceRefines runtime source (pass.apply source)
      (State.initial s process call.args) (State.initial t process call.args) :=
  (pass.sound runtime source valid).fullTraceRefines linked call process validCall ht hs

/-- Every unconditional `ProgramPass` directly yields `FullTraceRefines`. -/
theorem ProgramPass.fullTraceRefines (pass : ProgramPass) (source : Program)
    {World : Type} (runtime : Runtime World)
    (linked : source.RuntimeLinked runtime)
    (call : ExportedCall) (process : Process World) {t s : Point}
    (validCall : call.ValidFor source)
    (ht : call.entry (pass.apply source) = some t) (hs : call.entry source = some s) :
    FullTraceRefines runtime source (pass.apply source)
      (State.initial s process call.args) (State.initial t process call.args) :=
  (pass.sound runtime source).fullTraceRefines linked call process validCall ht hs

/-- Any list of `ProgramPassUnder contract` composed via `optimizeProgramsUnder`
directly yields `FullTraceRefines`. -/
theorem optimizeProgramsUnder_fullTraceRefines {contract : ProgramPassContract}
    (passes : List (ProgramPassUnder contract)) (source : Program)
    {World : Type} (runtime : Runtime World) (valid : contract runtime)
    (linked : source.RuntimeLinked runtime)
    (call : ExportedCall) (process : Process World) {t s : Point}
    (validCall : call.ValidFor source)
    (ht : call.entry (optimizeProgramsUnder passes source) = some t)
    (hs : call.entry source = some s) :
    FullTraceRefines runtime source (optimizeProgramsUnder passes source)
      (State.initial s process call.args) (State.initial t process call.args) :=
  (ProductionPipeline.ofProgramPassesUnder passes source).fullTraceRefines
    runtime valid linked call process validCall ht hs

/-- Reflexivity of `FullTraceRefines`. -/
theorem FullTraceRefines.refl {World : Type} {runtime : Runtime World}
    (program : Program) (s : State World) :
    FullTraceRefines runtime program program s s where
  finite := fun _ h => h
  infinite := InfiniteTraceRefines.refl _ _

/-- Transitivity of `FullTraceRefines`. -/
theorem FullTraceRefines.trans {World : Type} {runtime : Runtime World}
    {p₁ p₂ p₃ : Program} {s₁ s₂ s₃ : State World}
    (h₁₂ : FullTraceRefines runtime p₁ p₂ s₁ s₂)
    (h₂₃ : FullTraceRefines runtime p₂ p₃ s₂ s₃) :
    FullTraceRefines runtime p₁ p₃ s₁ s₃ where
  finite := fun trace h => h₁₂.finite trace (h₂₃.finite trace h)
  infinite := infinite_refines_trans h₂₃.infinite h₁₂.infinite

/-- Compose any two `ProductionOptStage`s (such as `ofSinkFullTrace`,
`ofSpecLoopFullTrace`, `ofBsmFullTrace`, `ofSroaFullTrace`, `ofSroaPhisFullTrace`,
`ofDualAbiFullTrace`, `ofDualAbiRedirectFullTrace`, `ofUnboxFloatsFullTrace`,
`ofUnboxScalarFullTrace`, `ofUnboxScalarOnProjectionFullTrace`,
`ofUnrollCountedDirectFullTrace`, `ofUnrollCountedFullTrace`, or any
zero-`PairedStepProgress` `All12` stage) directly to `FullTraceRefines`. -/
theorem ProductionOptStage.comp_fullTraceRefines {contract : ProgramPassContract}
    {p₁ p₂ p₃ : Program}
    (first : ProductionOptStage contract p₁ p₂)
    (second : ProductionOptStage contract p₂ p₃)
    {World : Type} (runtime : Runtime World) (valid : contract runtime)
    (linked : p₁.RuntimeLinked runtime)
    (call : ExportedCall) (process : Process World) {t s : Point}
    (validCall : call.ValidFor p₁)
    (ht : call.entry p₃ = some t) (hs : call.entry p₁ = some s) :
    FullTraceRefines runtime p₁ p₃
      (State.initial s process call.args) (State.initial t process call.args) :=
  (ProductionPipeline.cons first (ProductionPipeline.single second)).fullTraceRefines
    runtime valid linked call process validCall ht hs

/-- Compose two `ProductionPipeline`s directly to `FullTraceRefines`. -/
theorem ProductionPipeline.append_fullTraceRefines {contract : ProgramPassContract}
    {p₁ p₂ p₃ : Program}
    (first : ProductionPipeline contract p₁ p₂)
    (second : ProductionPipeline contract p₂ p₃)
    {World : Type} (runtime : Runtime World) (valid : contract runtime)
    (linked : p₁.RuntimeLinked runtime)
    (call : ExportedCall) (process : Process World) {t s : Point}
    (validCall : call.ValidFor p₁)
    (ht : call.entry p₃ = some t) (hs : call.entry p₁ = some s) :
    FullTraceRefines runtime p₁ p₃
      (State.initial s process call.args) (State.initial t process call.args) :=
  (first.append second).fullTraceRefines runtime valid linked call process validCall ht hs

/-- Pure-symbolic end-to-end pipeline entry point covering the complete
extracted optimization stage chain (`RemoveUnreachable` → `MergeBlocks` →
`LocalFixpoint`/`CanonCmps` → `Inline`/`InlineResolve` → `NativeTco` →
`Specret` → `Bsm` → `Sroa` → `SroaPhis` → `DualAbi`/`DualAbiRedirect` →
`UnboxFloats`/`UnboxScalar` → `SpecLoop` → `UnrollCounted` → `SinkBoxes` →
`Escape`), with zero `cbv` and zero `*Cbv` transitive dependency.

Each phase accepts any `ProductionPipeline contract pᵢ pᵢ₊₁` (instantiated by
`ProductionPipeline.nil` when a phase is skipped, `ProductionPipeline.single`
for a single `of*FullTrace` / `of*Closed` / `ofEscape*` stage, or an arbitrary
multi-pass sub-pipeline). -/
theorem fullExtractedPipeline_fullTraceRefines {contract : ProgramPassContract}
    {p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ p₁₁ p₁₂ p₁₃ p₁₄ p₁₅ : Program}
    (removeUnreachable : ProductionPipeline contract p₀ p₁)
    (mergeBlocks : ProductionPipeline contract p₁ p₂)
    (foldCanon : ProductionPipeline contract p₂ p₃)
    (inlinePass : ProductionPipeline contract p₃ p₄)
    (nativeTco : ProductionPipeline contract p₄ p₅)
    (specret : ProductionPipeline contract p₅ p₆)
    (bsm : ProductionPipeline contract p₆ p₇)
    (sroa : ProductionPipeline contract p₇ p₈)
    (sroaPhis : ProductionPipeline contract p₈ p₉)
    (dualAbi : ProductionPipeline contract p₉ p₁₀)
    (unboxScalar : ProductionPipeline contract p₁₀ p₁₁)
    (specLoop : ProductionPipeline contract p₁₁ p₁₂)
    (unrollCounted : ProductionPipeline contract p₁₂ p₁₃)
    (sinkBoxes : ProductionPipeline contract p₁₃ p₁₄)
    (escape : ProductionPipeline contract p₁₄ p₁₅)
    {World : Type} (runtime : Runtime World) (valid : contract runtime)
    (linked : p₀.RuntimeLinked runtime)
    (call : ExportedCall) (process : Process World) {t s : Point}
    (validCall : call.ValidFor p₀)
    (ht : call.entry p₁₅ = some t) (hs : call.entry p₀ = some s) :
    FullTraceRefines runtime p₀ p₁₅
      (State.initial s process call.args) (State.initial t process call.args) :=
  let full : ProductionPipeline contract p₀ p₁₅ :=
    removeUnreachable.append <| mergeBlocks.append <| foldCanon.append <|
    inlinePass.append <| nativeTco.append <| specret.append <|
    bsm.append <| sroa.append <| sroaPhis.append <|
    dualAbi.append <| unboxScalar.append <| specLoop.append <|
    unrollCounted.append <| sinkBoxes.append escape
  full.fullTraceRefines runtime valid linked call process validCall ht hs

/-- Direct `FullTraceRefines` lifting for any symbolic `SinkBoxes.SinkBoxPlan`
(supports dot-notation `plan.fullTraceRefines`). -/
theorem SinkBoxes.SinkBoxPlan.fullTraceRefines {World : Type} {runtime : Runtime World}
    {source target : Program} (plan : SinkBoxes.SinkBoxPlan runtime source target)
    {s₀ t₀ : State World} (hsync : plan.synced t₀ s₀) :
    FullTraceRefines runtime source target s₀ t₀ :=
  FullTraceRefines.ofStutteringSimulation plan.stutteringSimulation (SinkBoxes.SinkBoxRel.synced hsync)

/-- Direct `FullTraceRefines` lifting for any symbolic `SpecLoopDeopt.SpecLoopPlan`
(supports dot-notation `plan.fullTraceRefines`). -/
theorem SpecLoopDeopt.SpecLoopPlan.fullTraceRefines {World : Type} {runtime : Runtime World}
    {source target : Program} (plan : SpecLoopDeopt.SpecLoopPlan runtime source target)
    (hdisj : SpecLoopDeopt.SpecLoopDisjoint plan)
    {s₀ t₀ : State World} {m₀ : SpecLoopDeopt.SpecMode} (hinit : plan.rel m₀ t₀ s₀) :
    FullTraceRefines runtime source target s₀ t₀ :=
  FullTraceRefines.ofStutteringSimulation (plan.stutteringSimulation hdisj) ⟨m₀, hinit⟩

/-- Direct `FullTraceRefines` lifting for any symbolic `TcoStuttering.TcoPlan`
(supports dot-notation `plan.fullTraceRefines`). -/
theorem TcoStuttering.TcoPlan.fullTraceRefines {World : Type} {runtime : Runtime World}
    {source target : Program} (plan : TcoStuttering.TcoPlan runtime source target)
    {s₀ t₀ : State World} (hinit : plan.rel t₀ s₀) :
    FullTraceRefines runtime source target s₀ t₀ :=
  FullTraceRefines.ofStutteringSimulation plan.stutteringSimulation hinit

/-- Direct `FullTraceRefines` lifting for any symbolic `InlineStuttering.InlinePlan`
(supports dot-notation `plan.fullTraceRefines`). -/
theorem InlineStuttering.InlinePlan.fullTraceRefines {World : Type} {runtime : Runtime World}
    {source target : Program} (plan : InlineStuttering.InlinePlan runtime source target)
    {s₀ t₀ : State World} {m₀ : InlineStuttering.InlineMode} (hinit : plan.rel m₀ t₀ s₀) :
    FullTraceRefines runtime source target s₀ t₀ :=
  FullTraceRefines.ofStutteringSimulation plan.stutteringSimulation ⟨m₀, hinit⟩

end BeamcProofs.Opt.FullPassSound
