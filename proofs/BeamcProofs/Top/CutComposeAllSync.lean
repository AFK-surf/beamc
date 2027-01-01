import BeamcProofs.Top.CutChainSync
import BeamcProofs.Top.CutLiftChainSync

/-!
# End-to-end CUT `lowered → source` `SafeHopSyncAt` assembly (`Wall 1 A2`)

Combines:
* `CutLiftChainSync.liftHopSyncAt_of_mid` (`input → source`)
* `CutChainSync.chainSyncAt_of_stage` (`lowered → input` via `CutLowHopSync.lowHop_sync_all`)

into a single `SafeHopSyncAt` from the lowered program (`loweredProgram st.optimized st.low`) to the
canonical BEAM source (`source`), with explicit `drainPrefix` and zero `sorry`.
-/

namespace BeamcProofs.Top.CutComposeAllSync

open Aeneas Aeneas.Std
open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.FullPassSound (ExportedCall)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top
open BeamcProofs.Top.General
open BeamcProofs.Top.CutStmtSync
open BeamcProofs.Top.CutLowHopSync
open BeamcProofs.Top.CutChainSync
open BeamcProofs.Top.CutLiftChainSync
open BeamcProofs.Opt.Extracted

/-- Assemble the full `lowered → source` `SafeHopSyncAt` chain for a `CertifiedRunCutSync`. -/
theorem lowered_to_source_syncAt {World : Type} (isa : Spec.Mach.LTS)
    (model : NativeModel isa.St World)
    (prod : Production) (raw : List (Slice Std.U8)) (target : Target)
    (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img : Image)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (run : CertifiedRunCutSync prod raw target witness st img)
    (selected : Point → Bool) (source : LiftGuard.SourceProgram)
    {lifted : LiftSsaExt.Program} {input lowered : FullSsa.Program}
    (linked : LiftSsaExt.program st.core (linkExternal model.link) (some st.funIndex) = some lifted)
    (inLinks : CoreToFullSsa.programExt st.core (linkExternal model.link) (some st.funIndex) = some input)
    (hopt : st.optimized = st.core)
    (lowLinks : CoreToFullSsa.programExt (loweredProgram st.optimized st.low)
      (linkExternal model.link) (some st.funIndex) = some lowered)
    (call : ExportedCall) (process : Process World) (s t : Point)
    (args : List FullVal) (srcStart : State World)
    (hargs : call.args = args)
    (valid : call.ValidFor input)
    (runtimeLinked : input.RuntimeLinked model.runtime)
    (hs : call.entry input = some s) (ht : call.entry lowered = some t)
    (safeLow : SafeFromCut
      (addSyncEdge model.runtime (commutesOf model.link.names) drainPrefix
        (resumeStep (FullSsa.step model.runtime input)))
      (FullSsa.step model.runtime input) (State.initial s process call.args))
    {canSyncLow canSyncIn canSyncLifted canSyncFolded canSyncSrc : State World → Prop}
    (hcsFold : ∀ {u v},
      (Classical.choice (LiftTailSource.folded_resumableHop_sync
        (commutes := commutesOf model.link.names) (drainPrefix := drainPrefix)
        model.runtime selected source srcStart)).hop.sim.related u v →
      canSyncFolded u → canSyncSrc v)
    (hcsProj : ∀ {u v},
      (Classical.choice (LiftProjectStep.projectHopSync
        (commutes := commutesOf model.link.names) (drainPrefix := drainPrefix)
        model.runtime linked inLinks s process call.args)).hop.sim.related u v →
      canSyncIn u → canSyncLifted v)
    (mid : ResumableHopSyncAt model.runtime (commutesOf model.link.names) drainPrefix
      canSyncLifted canSyncFolded
      (LiftSsaExt.step model.runtime lifted)
      (LiftGuard.sourceStep model.runtime (LiftIndirect.foldClosureTails selected source))
      (State.initial s process call.args) srcStart)
    (hcsLow : ∀ (low : ResumableHopSync model.runtime (commutesOf model.link.names) drainPrefix
        (FullSsa.step model.runtime lowered) (FullSsa.step model.runtime input)
        (State.initial t process call.args) (State.initial s process call.args))
      {u v}, low.hop.sim.related u v → canSyncLow u → canSyncIn v) :
    SafeHopSyncAt model.runtime (commutesOf model.link.names) drainPrefix canSyncLow canSyncSrc
      (FullSsa.step model.runtime lowered) (LiftGuard.sourceStep model.runtime source)
      (State.initial t process call.args) srcStart := by
  have _ := hargs
  have lift : SafeHopSyncAt model.runtime (commutesOf model.link.names) drainPrefix
      canSyncIn canSyncSrc
      (FullSsa.step model.runtime input) (LiftGuard.sourceStep model.runtime source)
      (State.initial s process call.args) srcStart := fun _ =>
    liftHopSyncAt_of_mid model.runtime selected source linked inLinks s process call.args srcStart
      hcsFold hcsProj mid
  have stage := lowHop_sync_all isa model prod raw target witness st img drainPrefix run input inLinks
  exact chainSyncAt_of_stage (hopt.symm ▸ inLinks) lowLinks stage call process s t
    valid runtimeLinked hs ht lift safeLow hcsLow

end BeamcProofs.Top.CutComposeAllSync
