import BeamcProofs.Top.LiftCleanEntry
import BeamcProofs.Refine.SyncCommutes

/-!
# `SyncStep` invariance of the lifter's entry and caught-handler invariants (`Wall 1 A2`)

`drainState` modifies only `process.world` and `process.mailbox`, leaving `frame`, `stack`,
`handlers`, `caught`, `point`, and `{ process with reds := 0 }` untouched. Consequently:

* `CleanEntry`, `TabledEntry`, `CaughtInv`, and `StatesAgree` are preserved by `drainState`.
* `CaughtInv` is preserved across arbitrary `RelSeg (addSyncEdge ... (resumeStep (sourceStep ...)))`
  segments (including explicit silent `SyncStep` transitions).

These lemmas support extending the lift hop to `addSyncEdgeAt` without invalidating cached
`.olean` artifacts for the existing `Lift*Family` modules.
-/

namespace BeamcProofs.Top.LiftSyncCaught

open BeamcCore.Opt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftCaughtAtHead
open BeamcProofs.Top
open BeamcProofs.Top.LiftCleanEntry
open BeamcProofs.Top.LiftHopGeneric

variable {World : Type}

/-- `drainState` leaves `CleanEntry` unchanged. -/
theorem cleanEntry_drainState_iff (s : State World) (pending : List (Bool × FullVal)) (w' : World) :
    CleanEntry (drainState s pending w') ↔ CleanEntry s :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

/-- `drainState` leaves `TabledEntry` unchanged. -/
theorem tabledEntry_drainState_iff (folded : LiftGuard.SourceProgram) (s : State World)
    (pending : List (Bool × FullVal)) (w' : World) :
    TabledEntry folded (drainState s pending w') ↔ TabledEntry folded s :=
  Iff.rfl

/-- `drainState` leaves `CaughtInv` unchanged. -/
theorem caughtInv_drainState_iff (program : LiftGuard.SourceProgram) (s : State World)
    (pending : List (Bool × FullVal)) (w' : World) :
    CaughtInv program (drainState s pending w') ↔ CaughtInv program s :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

/-- `StatesAgree` is preserved when both states drain the same `pending` batch into `w'`. -/
theorem statesAgree_drainState {core : ssa.SsaProgram} [ProgOf core]
    {program : LiftSsaExt.Program} {s t : State World}
    {pending : List (Bool × FullVal)} {w' : World}
    (agree : StatesAgree core program s t) :
    StatesAgree core program (drainState s pending w') (drainState t pending w') where
  active := agree.active
  saved := agree.saved
  process := drainProc_reds_eq agree.process

/-- `StatesAgree` preserves `process.pid`. -/
theorem statesAgree_pid_eq {core : ssa.SsaProgram} [ProgOf core]
    {program : LiftSsaExt.Program} {s t : State World}
    (agree : StatesAgree core program s t) :
    s.process.pid = t.process.pid := by
  have h := congrArg Process.pid agree.process
  simpa using h

/-- `StatesAgree` preserves `process.world`. -/
theorem statesAgree_world_eq {core : ssa.SsaProgram} [ProgOf core]
    {program : LiftSsaExt.Program} {s t : State World}
    (agree : StatesAgree core program s t) :
    s.process.world = t.process.world := by
  have h := congrArg Process.world agree.process
  simpa using h

/-- `SyncStepPreserves` for `StatesAgree` (with flipped argument order matching `ResumableHopSync`). -/
theorem syncStepPreserves_statesAgree {runtime : Runtime World}
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : ssa.SsaProgram} [ProgOf core] {program : LiftSsaExt.Program} :
    SyncStepPreserves runtime commutes drainPrefix
      (fun t s : State World => StatesAgree core program s t) where
  pid_eq h := (statesAgree_pid_eq h).symm
  world_eq h := (statesAgree_world_eq h).symm
  drain h _ := statesAgree_drainState h

/-- `CaughtInv` is preserved across any `RelSeg` of `addSyncEdge` over `resumeStep (sourceStep ...)`,
including explicit silent `SyncStep` transitions. -/
theorem caughtInv_of_relSeg_sync
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {folded : LiftGuard.SourceProgram} (pushes : PushesHeaded folded)
    {a b : State World} {n : Nat} {tr : Trace}
    (seg : RelSeg (addSyncEdge runtime commutes drainPrefix
      (resumeStep (LiftGuard.sourceStep runtime folded))) a n tr b)
    (inv : CaughtInv folded a) :
    CaughtInv folded b := by
  induction seg with
  | nil => exact inv
  | @cons x y z m head tail step rest ih =>
    apply ih
    rcases step with base | ⟨_, _, _, _, rfl⟩
    · have result := LiftCaughtAtHead.step_inv runtime pushes x inv
      rcases resumeStep_cases base with ⟨_, _, same, raw | raw⟩ | ⟨_, _, same, _⟩ | ⟨same, _⟩
      · cases same; rw [raw] at result; exact result
      · cases same; rw [raw] at result; exact result
      · cases same
      · cases same
    · exact (caughtInv_drainState_iff folded x _ _).mpr inv

/-- From a clean entry of a real program's folded source, every state reached via `addSyncEdge`
keeps `CAUGHT-AT-HEAD`. -/
theorem caughtInv_reachable_sync
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded)
    {entry s : State World} {n : Nat} {tr : Trace} (clean : CleanEntry entry)
    (seg : RelSeg (addSyncEdge runtime commutes drainPrefix
      (resumeStep (LiftGuard.sourceStep runtime folded))) entry n tr s) :
    CaughtInv folded s := by
  have pushes : PushesHeaded folded := by
    rw [setting.fold]
    exact pushesHeaded_real real
  exact caughtInv_of_relSeg_sync pushes seg (clean.caughtInv folded)

end BeamcProofs.Top.LiftSyncCaught
