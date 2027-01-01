import BeamcProofs.Sim.BeamToSsa.LiftProjectStep
import BeamcProofs.Sim.BeamToSsa.LiftTailHop
import BeamcProofs.Top.LiftSyncCaught

/-!
# Composing the CUT `liftHopSync` triple (`Wall 1 A2`)

Composes the three `SyncStep`-preserving pieces of `LiftHopGeneral.liftHop_of_shape`:

1. `LiftTailSource.folded_resumableHop_sync` (`ResumableHopSync`, unrestricted)
2. `mid` (`ResumableHopSyncAt`, guarded by `canSyncCore`/`canSyncFolded` excluding `receive`
   setup interiors)
3. `LiftProjectStep.projectHopSync` (`ResumableHopSync`, unrestricted)

into a single `ResumableHopSyncAt` from `FullSsa.step runtime input` to
`LiftGuard.sourceStep runtime canonical`.
-/

namespace BeamcProofs.Top.CutLiftChainSync

open BeamcCore.Opt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top
open BeamcProofs.Opt.Extracted

/-- Compose `folded_resumableHop_sync`, a guarded middle `ResumableHopSyncAt`, and
`projectHopSync` into a single `ResumableHopSyncAt` from `input` to `source`. -/
theorem liftHopSyncAt_of_mid {World : Type} (runtime : Runtime World)
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : ssa.SsaProgram} {external : Exports}
    {funIndex : Option CoreToFullSsa.FunIndexTable}
    {lifted : LiftSsaExt.Program} {input : FullSsa.Program}
    (selected : Point → Bool) (source : LiftGuard.SourceProgram)
    (linked : LiftSsaExt.program core external funIndex = some lifted)
    (full : CoreToFullSsa.programExt core external funIndex = some input)
    (point : Point) (process : Process World) (args : List FullVal)
    (srcStart : State World)
    {canSyncIn canSyncLifted canSyncFolded canSyncSrc : State World → Prop}
    (hcsFold : ∀ {t s},
      (Classical.choice (LiftTailSource.folded_resumableHop_sync (commutes := commutes)
        (drainPrefix := drainPrefix) runtime selected source srcStart)).hop.sim.related t s →
      canSyncFolded t → canSyncSrc s)
    (hcsProj : ∀ {t s},
      (Classical.choice (LiftProjectStep.projectHopSync (commutes := commutes)
        (drainPrefix := drainPrefix) runtime linked full point process args)).hop.sim.related t s →
      canSyncIn t → canSyncLifted s)
    (mid : ResumableHopSyncAt runtime commutes drainPrefix canSyncLifted canSyncFolded
      (LiftSsaExt.step runtime lifted)
      (LiftGuard.sourceStep runtime (LiftIndirect.foldClosureTails selected source))
      (State.initial point process args) srcStart) :
    Nonempty (ResumableHopSyncAt runtime commutes drainPrefix canSyncIn canSyncSrc
      (FullSsa.step runtime input) (LiftGuard.sourceStep runtime source)
      (State.initial point process args) srcStart) := by
  let fold := Classical.choice (LiftTailSource.folded_resumableHop_sync (commutes := commutes)
    (drainPrefix := drainPrefix) runtime selected source srcStart)
  let proj := Classical.choice (LiftProjectStep.projectHopSync (commutes := commutes)
    (drainPrefix := drainPrefix) runtime linked full point process args)
  exact ⟨((fold.toAt canSyncFolded canSyncSrc hcsFold).trans mid).trans
    (proj.toAt canSyncIn canSyncLifted hcsProj)⟩

end BeamcProofs.Top.CutLiftChainSync
