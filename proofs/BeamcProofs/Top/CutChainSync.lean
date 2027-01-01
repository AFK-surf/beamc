import BeamcProofs.Top.CutLowHopSync

/-!
# Composing the CUT `liftHopSync` and `lowHop_sync_all` chain (`Wall 1 A2`)

Combines `OpenObligationsCut.liftHopSync` (`SafeHopSyncAt`) with `CutLowHopSync.lowHop_sync_all`
(`StageResumableSync` embedded via `ResumableHopSync.toAt`) using `SafeHopSyncAt.trans`, yielding a
single `SafeHopSyncAt` from the lowered program (`loweredProgram st.optimized st.low`) to the
canonical BEAM source.
-/

namespace BeamcProofs.Top.CutChainSync

open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.FullPassSound (StepFn ExportedCall)
open BeamcProofs.Top
open BeamcProofs.Top.General
open BeamcProofs.Top.CutStmtSync
open BeamcProofs.Opt.Extracted

/-- Compose `SafeHopSyncAt` (lift → core) with `ResumableHopSync` (core → lowered) into a single
`SafeHopSyncAt` (lowered → source), requiring only that `lowSync` maps `canSyncLow` back to
`canSyncCore`. -/
theorem chainSyncAt {World : Type} {runtime : Runtime World}
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {canSyncLow canSyncCore canSyncSrc : State World → Prop}
    {lowered core source : StepFn (State World)}
    {lowStart coreStart srcStart : State World}
    (lift : SafeHopSyncAt runtime commutes drainPrefix canSyncCore canSyncSrc core source coreStart srcStart)
    (low : ResumableHopSync runtime commutes drainPrefix lowered core lowStart coreStart)
    (hcs : ∀ {t s}, low.hop.sim.related t s → canSyncLow t → canSyncCore s) :
    SafeHopSyncAt runtime commutes drainPrefix canSyncLow canSyncSrc lowered source lowStart srcStart :=
  SafeHopSyncAt.trans lift fun _ => ⟨low.toAt canSyncLow canSyncCore hcs⟩

/-- Unpack a `StageResumableSync` hop into `SafeHopSyncAt` when `low` is `SafeFrom` on the
unrestricted `addSyncEdge` relation. -/
theorem chainSyncAt_of_stage {World : Type} {runtime : Runtime World}
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {external : Exports} {funIndex : Option CoreToFullSsa.FunIndexTable}
    {a b : ssa.SsaProgram} {A B : FullSsa.Program}
    (linkedA : CoreToFullSsa.programExt a external funIndex = some A)
    (linkedB : CoreToFullSsa.programExt b external funIndex = some B)
    (stage : StageResumableSync runtime commutes drainPrefix external funIndex a b)
    {canSyncLow canSyncCore canSyncSrc : State World → Prop}
    {source : StepFn (State World)} {srcStart : State World}
    (call : ExportedCall) (process : Process World) (s t : Point)
    (valid : call.ValidFor A)
    (runtimeLinked : A.RuntimeLinked runtime)
    (hs : call.entry A = some s) (ht : call.entry B = some t)
    (lift : SafeHopSyncAt runtime commutes drainPrefix canSyncCore canSyncSrc
      (FullSsa.step runtime A) source (State.initial s process call.args) srcStart)
    (safeLow : SafeFromCut (addSyncEdge runtime commutes drainPrefix (resumeStep (FullSsa.step runtime A)))
      (FullSsa.step runtime A) (State.initial s process call.args))
    (hcs : ∀ (low : ResumableHopSync runtime commutes drainPrefix
        (FullSsa.step runtime B) (FullSsa.step runtime A)
        (State.initial t process call.args) (State.initial s process call.args))
      {u v}, low.hop.sim.related u v → canSyncLow u → canSyncCore v) :
    SafeHopSyncAt runtime commutes drainPrefix canSyncLow canSyncSrc
      (FullSsa.step runtime B) source (State.initial t process call.args) srcStart := by
  obtain ⟨A', B', hA', hB', _, _, _, hop⟩ := stage
  rw [linkedA] at hA'; cases hA'
  rw [linkedB] at hB'; cases hB'
  obtain ⟨low⟩ := hop call process s t runtimeLinked valid hs ht safeLow
  exact chainSyncAt lift low (hcs low)

end BeamcProofs.Top.CutChainSync
