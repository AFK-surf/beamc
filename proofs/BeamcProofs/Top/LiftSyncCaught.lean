import BeamcProofs.Top.LiftCleanEntry
import BeamcProofs.Top.LiftTypedStep
import BeamcProofs.Top.LiftCoverageFamilies
import BeamcProofs.Refine.SyncCommutes
import BeamcProofs.Sim.BeamToSsa.LiftProjectStep
import BeamcProofs.Sim.BeamToSsa.LiftTailHop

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

/-- Reachability under `step` extended with explicit silent `SyncStep` (`drainState`) transitions. -/
inductive ReachableSync {World : Type} (runtime : Runtime World)
    (commutes : Nat → Nat → Nat → Prop)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (step : Opt.FullPassSound.StepFn (State World)) (entry : State World) : State World → Prop where
  | refl : ReachableSync runtime commutes drainPrefix step entry entry
  | step {s s' : State World} {tr : Trace} :
      ReachableSync runtime commutes drainPrefix step entry s →
      step s = .next tr s' →
      ReachableSync runtime commutes drainPrefix step entry s'
  | drain {s : State World} {pending : List (Bool × FullVal)} {w' : World} :
      ReachableSync runtime commutes drainPrefix step entry s →
      SyncStep runtime s.process.pid commutes drainPrefix s.process.world pending w' →
      ReachableSync runtime commutes drainPrefix step entry (drainState s pending w')

/-- Deterministic `Reachable` embeds into `ReachableSync`. -/
theorem reachableSync_of_steps {World : Type} {runtime : Runtime World}
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {step : Opt.FullPassSound.StepFn (State World)} {entry s : State World} {tr : Trace}
    (h : Opt.Extracted.ProgramSimulation.Steps step entry tr s) :
    ReachableSync runtime commutes drainPrefix step entry s := by
  have go : ∀ {a b : State World} {t : Trace},
      ReachableSync runtime commutes drainPrefix step entry a →
      Opt.Extracted.ProgramSimulation.Steps step a t b →
      ReachableSync runtime commutes drainPrefix step entry b := by
    intro a b t ha hs
    induction hs with
    | refl => exact ha
    | next hd _ ih => exact ih (.step ha hd)
  exact go .refl h

/-- `ReachableSync` is preserved by `RelSeg (addSyncEdge ... step)`. -/
theorem reachableSync_of_relSeg {World : Type} {runtime : Runtime World}
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {step : Opt.FullPassSound.StepFn (State World)} {a b : State World} {n : Nat} {tr : Trace}
    (seg : RelSeg (addSyncEdge runtime commutes drainPrefix step) a n tr b) :
    ReachableSync runtime commutes drainPrefix step a b := by
  have go : ∀ {x y : State World} {m : Nat} {t : Trace},
      ReachableSync runtime commutes drainPrefix step a x →
      RelSeg (addSyncEdge runtime commutes drainPrefix step) x m t y →
      ReachableSync runtime commutes drainPrefix step a y := by
    intro x y m t hx hs
    induction hs with
    | nil => exact hx
    | cons hd _ ih =>
      rcases hd with base | ⟨_, pending, w', hsync, rfl⟩
      · exact ih (.step hx base)
      · exact ih (.drain hx hsync)
  exact go .refl seg

/-- `CaughtInv` is preserved across all `ReachableSync` states of `resumeStep (sourceStep ...)`. -/
theorem caughtInv_of_reachableSync
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {folded : LiftGuard.SourceProgram} (pushes : PushesHeaded folded)
    {entry s : State World}
    (hr : ReachableSync runtime commutes drainPrefix
      (resumeStep (LiftGuard.sourceStep runtime folded)) entry s)
    (inv : CaughtInv folded entry) :
    CaughtInv folded s := by
  induction hr with
  | refl => exact inv
  | @step x y tr _ hstep ih =>
    have result := LiftCaughtAtHead.step_inv runtime pushes x ih
    rcases resumeStep_cases hstep with ⟨_, _, same, raw | raw⟩ | ⟨_, _, same, _⟩ | ⟨same, _⟩
    · cases same; rw [raw] at result; exact result
    · cases same; rw [raw] at result; exact result
    · cases same
    · cases same
  | @drain x pending w' _ _ ih =>
    exact (caughtInv_drainState_iff folded x pending w').mpr ih

/-- `drainState` leaves `StateHeld` unchanged (it modifies only `process.world` and `process.mailbox`). -/
theorem stateHeld_drainState_iff {Held : Point → (Nat → Option FullVal) → Prop}
    (s : State World) (pending : List (Bool × FullVal)) (w' : World) :
    LiftHeldRegs.StateHeld Held (drainState s pending w') ↔ LiftHeldRegs.StateHeld Held s :=
  ⟨fun h => ⟨⟨h.handlers, h.stack⟩, h.regs, h.caught⟩,
   fun h => ⟨⟨h.handlers, h.stack⟩, h.regs, h.caught⟩⟩

/-- **`StateHeld` is preserved across all `ReachableSync` states**, extending `LiftTypedStep.typed_reachable`
with explicit silent `SyncStep` (`drainState`) transitions. -/
theorem typed_reachable_sync
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
    (fits : LiftTypedModule.Fits real) (marked : LiftTypedStep.MarkedReturns runtime real)
    {entry s : State World} (clean : CleanEntry entry) (tabled : TabledEntry real.folded entry)
    (hr : ReachableSync runtime commutes drainPrefix
      (resumeStep (LiftGuard.sourceStep runtime real.folded)) entry s) :
    LiftHeldRegs.StateHeld (LiftTypedRun.Held real) s := by
  have go : CaughtInv real.folded s ∧ LiftHeldRegs.StateHeld (LiftTypedRun.Held real) s := by
    induction hr with
    | refl => exact ⟨clean.caughtInv real.folded, LiftTypedStep.typed_entry fits clean tabled⟩
    | @step x y tr _ hstep ih =>
      obtain ⟨inv, held⟩ := ih
      have kept := LiftCaughtAtHead.step_inv runtime (pushesHeaded_real real) x inv
      have typed := LiftTypedStep.typed_step fits marked held inv
      rcases resumeStep_cases hstep with ⟨_, _, same, raw | raw⟩ | ⟨_, _, same, _⟩ | ⟨same, _⟩
      · cases same; rw [raw] at kept typed; exact ⟨kept, typed⟩
      · cases same; rw [raw] at kept typed; exact ⟨kept, typed⟩
      · cases same
      · cases same
    | @drain x pending w' _ _ ih =>
      exact ⟨(caughtInv_drainState_iff real.folded x pending w').mpr ih.1,
        (stateHeld_drainState_iff x pending w').mpr ih.2⟩
  exact go.2

/-- Every `ReachableSync` state is reached by a finite `RelSeg (addSyncEdge ... step)`. -/
theorem relSeg_of_reachableSync
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {step : Opt.FullPassSound.StepFn (State World)} {entry s : State World}
    (hr : ReachableSync runtime commutes drainPrefix step entry s) :
    ∃ n tr, RelSeg (addSyncEdge runtime commutes drainPrefix step) entry n tr s := by
  induction hr with
  | refl => exact ⟨0, [], .nil _⟩
  | @step x y tr _ hstep ih =>
    obtain ⟨n, t0, seg⟩ := ih
    exact ⟨n + 1, t0 ++ tr, seg.append (by
      simpa using RelSeg.cons (edge := addSyncEdge runtime commutes drainPrefix step)
        (Or.inl hstep) (.nil _))⟩
  | @drain x pending w' _ hsync ih =>
    obtain ⟨n, t0, seg⟩ := ih
    exact ⟨n + 1, t0 ++ [], seg.append (by
      simpa using RelSeg.cons (edge := addSyncEdge runtime commutes drainPrefix step)
        (Or.inr ⟨rfl, pending, w', hsync, rfl⟩) (.nil _))⟩

/-- `SyncStep`-aware analogue of `LiftCleanEntry.resumed_not_stuck`. -/
theorem resumed_not_stuck_sync
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {step : Opt.FullPassSound.StepFn (State World)} {entry s : State World}
    (safe : ∀ n tr s', RelSeg (addSyncEdge runtime commutes drainPrefix (resumeStep step))
      entry n tr s' → step s' ≠ .stuck)
    (hr : ReachableSync runtime commutes drainPrefix (resumeStep step) entry s) :
    step s ≠ .stuck := by
  obtain ⟨n, tr, seg⟩ := relSeg_of_reachableSync hr
  exact safe n tr s seg

/-- Forget the `SyncStep` witnesses to embed `ReachableSync` into `LiftCleanEntry.ReachableDrain`. -/
theorem reachableDrain_of_reachableSync
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {step : Opt.FullPassSound.StepFn (State World)} {entry s : State World}
    (hr : ReachableSync runtime commutes drainPrefix step entry s) :
    ReachableDrain step entry s := by
  induction hr with
  | refl => exact .refl
  | step _ hstep ih => exact .step ih hstep
  | drain _ _ ih => exact .drain ih

/-- **G4 for every `ReachableSync` state**: directly instantiates `LiftCoverageFamilies.sites_all_drain`
using `reachableDrain_of_reachableSync` and `resumed_not_stuck_sync`. -/
theorem continuing_of_reachableSync
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    {entry linkedEntry s t s' : State World} {events : Trace}
    (setting : Setting runtime core real lifted folded)
    (shape : LiftFamilySites.ProgramShape real.beam)
    (bifs : LiftVisibleExports.BifFirstExactN real.link real.link.names)
    (clean : CleanEntry entry) (exported : TabledEntry folded entry)
    (safe : SafeFrom (LiftGuard.sourceStep runtime folded) entry)
    (safeCut : ∀ n tr s'',
      RelSeg (addSyncEdge runtime commutes drainPrefix
        (resumeStep (LiftGuard.sourceStep runtime folded))) entry n tr s'' →
      LiftGuard.sourceStep runtime folded s'' ≠ .stuck)
    (entryAgree : StatesAgree core lifted entry linkedEntry)
    (srcReached : ReachableSync runtime commutes drainPrefix
      (resumeStep (LiftGuard.sourceStep runtime folded)) entry s)
    (tgtReached : ReachableSync runtime commutes drainPrefix
      (resumeStep (LiftSsaExt.step runtime lifted)) linkedEntry t)
    (agree : StatesAgree core lifted s t)
    (moves : LiftGuard.sourceStep runtime folded s = .next events s') :
    ∃ width, ContinuingSite runtime folded lifted core s t width := by
  obtain ⟨instruction, fetched⟩ := fetch_of_next moves
  have notStuck := resumed_not_stuck_sync safeCut srcReached
  exact LiftCoverageFamilies.sites_all_drain (instrFamily instruction)
    runtime core real lifted folded entry linkedEntry setting shape bifs clean exported safe entryAgree
    s t s' events instruction (reachableDrain_of_reachableSync srcReached)
    (reachableDrain_of_reachableSync tgtReached) notStuck fetched rfl agree moves

/-- **G5 for every `ReachableSync` state**: directly instantiates `LiftCoverageFamilies.stops_all_drain`
using `reachableDrain_of_reachableSync` and `resumed_not_stuck_sync`. -/
theorem stops_of_reachableSync
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    {entry linkedEntry s t : State World}
    (setting : Setting runtime core real lifted folded)
    (shape : LiftFamilySites.ProgramShape real.beam)
    (bifs : LiftVisibleExports.BifFirstExactN real.link real.link.names)
    (clean : CleanEntry entry) (exported : TabledEntry folded entry)
    (safe : SafeFrom (LiftGuard.sourceStep runtime folded) entry)
    (safeCut : ∀ n tr s'',
      RelSeg (addSyncEdge runtime commutes drainPrefix
        (resumeStep (LiftGuard.sourceStep runtime folded))) entry n tr s'' →
      LiftGuard.sourceStep runtime folded s'' ≠ .stuck)
    (entryAgree : StatesAgree core lifted entry linkedEntry)
    (srcReached : ReachableSync runtime commutes drainPrefix
      (resumeStep (LiftGuard.sourceStep runtime folded)) entry s)
    (tgtReached : ReachableSync runtime commutes drainPrefix
      (resumeStep (LiftSsaExt.step runtime lifted)) linkedEntry t)
    (agree : StatesAgree core lifted s t)
    (noNext : ∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s') :
    LiftReverse.StopSite runtime lifted t (LiftGuard.sourceStep runtime folded s) := by
  have notStuck := resumed_not_stuck_sync safeCut srcReached
  cases fetched : folded.fetch s.frame.point with
  | none => exact absurd (LiftF0Sites.stuck_of_fetch_none fetched) notStuck
  | some instruction =>
    exact LiftCoverageFamilies.stops_all_drain (instrFamily instruction)
      runtime core real lifted folded entry linkedEntry setting shape bifs clean exported safe entryAgree
      s t instruction (reachableDrain_of_reachableSync srcReached)
      (reachableDrain_of_reachableSync tgtReached) notStuck fetched rfl agree noNext

/-- `Sync`-closed analogue of `LiftCoverageRest.JoinedCovered` over `ReachableSync`. -/
structure JoinedCoveredSync (runtime : Runtime World)
    (commutes : Nat → Nat → Nat → Prop)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (core : ssa.SsaProgram) [ProgOf core]
    (folded : LiftGuard.SourceProgram) (lifted : LiftSsaExt.Program)
    (start landed : State World) (joined : State World → State World → Prop) : Prop where
  initial : joined start landed
  continuing : ∀ (s t s' : State World) (events : Trace),
    ReachableSync runtime commutes drainPrefix (resumeStep (LiftGuard.sourceStep runtime folded)) start s →
    ReachableSync runtime commutes drainPrefix (resumeStep (LiftSsaExt.step runtime lifted)) landed t →
    joined s t → LiftGuard.sourceStep runtime folded s = .next events s' →
    ∃ raw t', ObservedSteps core runtime folded lifted s t events raw s' t' ∧
      LocalSpan folded (LiftSsaExt.step runtime lifted) s s' t raw t' ∧ joined s' t'
  stops : ∀ (s t : State World),
    ReachableSync runtime commutes drainPrefix (resumeStep (LiftGuard.sourceStep runtime folded)) start s →
    ReachableSync runtime commutes drainPrefix (resumeStep (LiftSsaExt.step runtime lifted)) landed t →
    joined s t → (∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s') →
    LiftReverse.StopSite runtime lifted t (LiftGuard.sourceStep runtime folded s)
  suspends : ∀ (s t sourceWait atEnd resumed : State World) (events setup raw : Trace),
    ReachableSync runtime commutes drainPrefix (resumeStep (LiftGuard.sourceStep runtime folded)) start s →
    ReachableSync runtime commutes drainPrefix (resumeStep (LiftSsaExt.step runtime lifted)) landed t →
    joined s t → LiftGuard.sourceStep runtime folded s = .blocked events sourceWait →
    Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted) t setup atEnd →
    LiftSsaExt.step runtime lifted atEnd = .blocked raw resumed → joined sourceWait resumed

/-- **Assemble `JoinedCoveredSync`** from `continuing_of_reachableSync` (G4), `stops_of_reachableSync` (G5),
and `LiftReceiveWaitSites.waits_{suspends,continuing,stops}_drain` (G6). -/
theorem joinedCoveredSync_of_entry
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    {start landed : State World}
    (setting : Setting runtime core real lifted folded)
    (shape : LiftFamilySites.ProgramShape real.beam)
    (bifs : LiftVisibleExports.BifFirstExactN real.link real.link.names)
    (clean : CleanEntry start) (exported : TabledEntry folded start)
    (safe : SafeFrom (LiftGuard.sourceStep runtime folded) start)
    (safeCut : ∀ n tr s'',
      RelSeg (addSyncEdge runtime commutes drainPrefix
        (resumeStep (LiftGuard.sourceStep runtime folded))) start n tr s'' →
      LiftGuard.sourceStep runtime folded s'' ≠ .stuck)
    (agreement : StatesAgree core lifted start landed) :
    JoinedCoveredSync runtime commutes drainPrefix core folded lifted start landed
      (fun s t => StatesAgree core lifted s t ∨ LiftReceiveWait.WaitPair runtime folded lifted core s t) where
  initial := .inl agreement
  continuing := by
    intro s t s' events srcR tgtR joins moves
    rcases joins with agree | waitsHere
    · obtain ⟨width, site⟩ := continuing_of_reachableSync setting shape bifs clean exported safe safeCut
        agreement srcR tgtR agree moves
      obtain ⟨raw, t', observed, span, agree', _⟩ := site.simulate_span agree moves
      exact ⟨raw, t', observed, span, .inl agree'⟩
    · obtain ⟨raw, t', observed, span, agree'⟩ :=
        LiftReceiveWaitSites.waits_continuing_drain waitsHere moves
      exact ⟨raw, t', observed, span, .inl agree'⟩
  stops := by
    intro s t srcR tgtR joins noNext
    rcases joins with agree | waitsHere
    · exact stops_of_reachableSync setting shape bifs clean exported safe safeCut agreement srcR tgtR agree noNext
    · exact LiftReceiveWaitSites.waits_stops_drain waitsHere noNext
  suspends := by
    intro s t sourceWait atEnd resumed events setup raw srcR _ joins blocked run last
    exact .inr (LiftReceiveWaitSites.waits_suspends_drain setting shape bifs clean exported safe
      (reachableDrain_of_reachableSync srcR) (resumed_not_stuck_sync safeCut srcR)
      joins blocked run last)

/-- Extend `ReachableSync` along a deterministic `Steps` segment. -/
theorem reachableSync_extend
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {step : Opt.FullPassSound.StepFn (State World)} {entry a b : State World} {tr : Trace}
    (ha : ReachableSync runtime commutes drainPrefix step entry a)
    (hs : Opt.Extracted.ProgramSimulation.Steps step a tr b) :
    ReachableSync runtime commutes drainPrefix step entry b := by
  induction hs with
  | refl => exact ha
  | next hd _ ih => exact ih (.step ha hd)

/-- Extend `ReachableSync` across a resumed suspension (`step s = .blocked events s'`). -/
theorem reachableSync_blocked
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {step : Opt.FullPassSound.StepFn (State World)} {entry s s' : State World} {events : Trace}
    (hs : ReachableSync runtime commutes drainPrefix (resumeStep step) entry s)
    (hb : step s = .blocked events s') :
    ReachableSync runtime commutes drainPrefix (resumeStep step) entry s' :=
  .step hs (tr := events) (by simp [resumeStep, hb])

/-- `PairsSync`: `Sync`-closed analogue of `LiftCoverageRest.Pairs`. -/
def PairsSync (runtime : Runtime World)
    (commutes : Nat → Nat → Nat → Prop)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (lifted : LiftSsaExt.Program) (start booted landed : State World)
    (joined : State World → State World → Prop) (s t : State World) : Prop :=
  (joined s t ∧ ReachableSync runtime commutes drainPrefix (resumeStep (LiftSsaExt.step runtime lifted)) landed t) ∨
    (s = start ∧ t = booted)

/-- `drainState` preserves `StatesAgree` pairs inside `PairsSync` (for any `SyncStep`). -/
theorem pairsSync_drain_agree
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : ssa.SsaProgram} [ProgOf core] {lifted : LiftSsaExt.Program}
    {start booted landed s t : State World}
    {waiting : State World → State World → Prop}
    {pending : List (Bool × FullVal)} {w' : World}
    (agree : StatesAgree core lifted s t)
    (tgtR : ReachableSync runtime commutes drainPrefix (resumeStep (LiftSsaExt.step runtime lifted)) landed t)
    (hsync : SyncStep runtime t.process.pid commutes drainPrefix t.process.world pending w') :
    PairsSync runtime commutes drainPrefix lifted start booted landed
      (fun a b => StatesAgree core lifted a b ∨ waiting a b)
      (drainState s pending w') (drainState t pending w') :=
  Or.inl ⟨Or.inl (statesAgree_drainState agree), .drain tgtR hsync⟩

private theorem reachableSync_extend_resumed
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {step : Opt.FullPassSound.StepFn (State World)} {entry a b : State World} {tr : Trace}
    (ha : ReachableSync runtime commutes drainPrefix (resumeStep step) entry a)
    (hs : Opt.Extracted.ProgramSimulation.Steps step a tr b) :
    ReachableSync runtime commutes drainPrefix (resumeStep step) entry b := by
  induction hs with
  | refl => exact ha
  | @next x y z head _ hd _ ih => exact ih (.step ha (tr := head) (by simp [resumeStep, hd]))

/-- `Sync`-closed analogue of `LiftCoverageRest.coupledFrom`: from any `PairsSync` pair `(e, l)`
whose source is `ReachableSync` from `start`, produce a `LiftReverse.CoupledCoverage` (whose
`continuing` and `stops` hold under arbitrary `SyncStep` drains). -/
def coupledFromSync
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : ssa.SsaProgram} [ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {start booted landed : State World} {joined : State World → State World → Prop}
    {prefixEvents : Trace}
    (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted)
      booted prefixEvents landed)
    (quiet : Opt.FullPassSound.eraseInternalEvents prefixEvents = [])
    (covered : JoinedCoveredSync runtime commutes drainPrefix core folded lifted start landed joined)
    {e l : State World}
    (sourceFrom : ReachableSync runtime commutes drainPrefix
      (resumeStep (LiftGuard.sourceStep runtime folded)) start e)
    (initial : PairsSync runtime commutes drainPrefix lifted start booted landed joined e l) :
    LiftReverse.CoupledCoverage core runtime folded lifted e l where
  related := PairsSync runtime commutes drainPrefix lifted start booted landed joined
  initial := initial
  continuing := by
    intro s t s' events reached _ related moves
    obtain ⟨_, srcSteps⟩ := reached
    rcases related with ⟨joins, fromLanded⟩ | ⟨atStart, atBoot⟩
    · have srcR := reachableSync_extend_resumed sourceFrom srcSteps
      obtain ⟨raw, t', observed, span, joins'⟩ :=
        covered.continuing s t s' events srcR fromLanded joins moves
      exact ⟨raw, t', observed, span, Or.inl ⟨joins', reachableSync_extend_resumed fromLanded observed.runs.2⟩⟩
    · rw [atStart] at moves
      rw [atStart, atBoot]
      obtain ⟨raw, t', observed, span, joins'⟩ :=
        covered.continuing start landed s' events .refl .refl covered.initial moves
      have prefixObserved :
          ObservedSteps core runtime folded lifted start booted [] prefixEvents start landed :=
        .ordinary (.refl _) prefixSteps (by rw [quiet]; rfl)
      exact ⟨prefixEvents ++ raw, t', by simpa only [List.nil_append] using prefixObserved.append observed,
        LiftReverse.LocalSpan.behindPrefix prefixSteps quiet span,
        Or.inl ⟨joins', reachableSync_extend_resumed .refl observed.runs.2⟩⟩
  stops := by
    intro s t reached _ related noNext
    obtain ⟨_, srcSteps⟩ := reached
    rcases related with ⟨joins, fromLanded⟩ | ⟨atStart, atBoot⟩
    · exact covered.stops s t (reachableSync_extend_resumed sourceFrom srcSteps) fromLanded joins noNext
    · rw [atStart] at noNext
      rw [atStart, atBoot]
      exact LiftReverse.StopSite.behindPrefix prefixSteps quiet
        (covered.stops start landed .refl .refl covered.initial noNext)

/-- `Sync`-closed analogue of `LiftCoverageRest.resumableOf`: builds a `ResumableCoverage`
whose entries are `ReachableSync` pairs across suspensions and `SyncStep` drains. -/
def resumableSyncOf
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : ssa.SsaProgram} [ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {start booted landed : State World} {joined : State World → State World → Prop}
    {prefixEvents : Trace}
    (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted)
      booted prefixEvents landed)
    (quiet : Opt.FullPassSound.eraseInternalEvents prefixEvents = [])
    (covered : JoinedCoveredSync runtime commutes drainPrefix core folded lifted start landed joined) :
    LiftResumable.ResumableCoverage core runtime folded lifted where
  Entry e l := ReachableSync runtime commutes drainPrefix
      (resumeStep (LiftGuard.sourceStep runtime folded)) start e ∧
    PairsSync runtime commutes drainPrefix lifted start booted landed joined e l
  cover entry := coupledFromSync prefixSteps quiet covered entry.1 entry.2
  resumes := by
    intro e l entry s t events sourceWait setup raw atEnd resumed reached _ related blocked setupSteps last
    obtain ⟨_, srcSteps⟩ := reached
    have fromStart := reachableSync_extend_resumed entry.1 srcSteps
    refine ⟨reachableSync_blocked fromStart blocked, Or.inl ?_⟩
    rcases related with ⟨joins, fromLanded⟩ | ⟨atStart, atBoot⟩
    · exact ⟨covered.suspends s t sourceWait atEnd resumed events setup raw fromStart fromLanded joins blocked
        setupSteps last, reachableSync_blocked (reachableSync_extend_resumed fromLanded setupSteps) last⟩
    · rw [atStart] at blocked
      rw [atBoot] at setupSteps
      obtain ⟨rest, fromLanding⟩ := LiftCoverageRest.steps_rest prefixSteps setupSteps
        (fun events next continues => by rw [last] at continues; cases continues)
      exact ⟨covered.suspends start landed sourceWait atEnd resumed events rest raw .refl .refl
        covered.initial blocked fromLanding last,
        reachableSync_blocked (reachableSync_extend_resumed .refl fromLanding) last⟩

/-- The `canSync` guard on lifted states for `midHopSyncAt_of_sync`: every source state related
through `resumableSyncOf`'s simulation is at a `StatesAgree` boundary with both sides
`ReachableSync` from the entry pair. -/
def canSyncOfSync
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : ssa.SsaProgram} [ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {start booted landed : State World}
    {waiting : State World → State World → Prop}
    {prefixEvents : Trace}
    (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted)
      booted prefixEvents landed)
    (quiet : Opt.FullPassSound.eraseInternalEvents prefixEvents = [])
    (covered : JoinedCoveredSync runtime commutes drainPrefix core folded lifted start landed
      (fun a b => StatesAgree core lifted a b ∨ waiting a b))
    (t : State World) : Prop :=
  ∀ s, (resumableSyncOf prefixSteps quiet covered).simulation.related t s →
    StatesAgree core lifted s t ∧
    ReachableSync runtime commutes drainPrefix (resumeStep (LiftGuard.sourceStep runtime folded)) start s ∧
    ReachableSync runtime commutes drainPrefix (resumeStep (LiftSsaExt.step runtime lifted)) landed t

/-- Wrap `resumableSyncOf` into the guarded middle `ResumableHopSyncAt` needed by
`CutLiftChainSync.liftHopSyncAt_of_mid`. -/
noncomputable def midHopSyncAt_of_sync
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : ssa.SsaProgram} [ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {start booted landed : State World}
    {waiting : State World → State World → Prop}
    {prefixEvents : Trace}
    (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted)
      booted prefixEvents landed)
    (quiet : Opt.FullPassSound.eraseInternalEvents prefixEvents = [])
    (covered : JoinedCoveredSync runtime commutes drainPrefix core folded lifted start landed
      (fun a b => StatesAgree core lifted a b ∨ waiting a b))
    {canSyncFolded : State World → Prop}
    (hcs : ∀ {t s}, (resumableSyncOf prefixSteps quiet covered).simulation.related t s →
      canSyncOfSync prefixSteps quiet covered t → canSyncFolded s) :
    ResumableHopSyncAt runtime commutes drainPrefix
      (canSyncOfSync prefixSteps quiet covered) canSyncFolded
      (LiftSsaExt.step runtime lifted)
      (LiftGuard.sourceStep runtime folded)
      booted start := by
  let rc := resumableSyncOf prefixSteps quiet covered
  let entry0 : rc.Entry start booted := ⟨.refl, Or.inr ⟨rfl, rfl⟩⟩
  refine rc.hopSyncAt entry0 ?_ ?_ ?_ ?_
  · intro t s rel hct
    exact (statesAgree_pid_eq (hct s rel).1).symm
  · intro t s rel hct
    exact (statesAgree_world_eq (hct s rel).1).symm
  · intro t s rel hct
    exact hcs rel hct
  · intro t s pending w' rel hct hsync
    obtain ⟨agree, srcR, tgtR⟩ := hct s rel
    have hsyncT : SyncStep runtime t.process.pid commutes drainPrefix t.process.world pending w' := by
      rw [← statesAgree_pid_eq agree, ← statesAgree_world_eq agree]
      exact hsync
    let entry' : rc.Entry (drainState s pending w') (drainState t pending w') :=
      ⟨.drain srcR hsync, pairsSync_drain_agree agree tgtR hsyncT⟩
    exact (rc.hop entry').initial

end BeamcProofs.Top.LiftSyncCaught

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
