import BeamcProofs.Opt.FullPassSound.ExtractedStutteringBridge
import BeamcProofs.Opt.FullPassSound.ExtractedPassFullTrace
import BeamcProofs.Opt.FullPassSound.SinkBoxes
import BeamcProofs.Opt.FullPassSound.SpecLoopDeopt
import BeamcProofs.Opt.FullPassSound.TcoStuttering
import BeamcProofs.Opt.FullPassSound.InlineStuttering
import BeamcProofs.Opt.FullPassSound.All12.ProductionStage

/-! # Pure-Symbolic `FullTraceRefines` Pipeline & All-12-Pass Convergence

Unifies ALL verified `FullPassSound` optimization passes — both the generic
symbolic `StutteringSimulation` plans (`SinkBoxPlan`, `SpecLoopPlan`,
`TcoPlan`, `InlinePlan`), the constructor-dispatched real extracted bridges
(`sink_boxes`, `spec_loops`, `bsm.hoist_starts`, `sroa.sroa`,
`dualabi.dual_abi`, `dualabi.redirect_all`, `unbox.unbox_floats`), and every
`All12` `ProductionOptStage` / `ProductionPipeline` / `ProgramPass` /
`ProgramPassUnder` — under a single composable **`FullTraceRefines`** theorem
(`ObservableTraceRefines` + `InfiniteTraceRefinesAt`), with **zero `cbv`** and
**zero legacy `*Cbv` rebuilds**.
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

/-- Compose any two `ProductionOptStage`s (such as `ofSinkFullTrace`,
`ofSpecLoopFullTrace`, `ofBsmFullTrace`, `ofSroaFullTrace`,
`ofDualAbiFullTrace`, `ofDualAbiRedirectFullTrace`, `ofUnboxFloatsFullTrace`,
or any `All12` `of*Closed` stage) directly to `FullTraceRefines`. -/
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
