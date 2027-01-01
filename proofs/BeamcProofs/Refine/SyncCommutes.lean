import BeamcProofs.Refine.Stage
import BeamcProofs.Spec.FetchApart
import BeamcProofs.CertCheck.WorldAhead

/-!
# Explicit `SyncStep` commutation across resumable hops (`Wall 1 A2`, Lead Option 1)

This file defines the thin parallel wrapper (`SyncStepPreserves`, `ResumableHopSync`, `SafeHopSync`,
`StageResumableSync`) that lets a `ResumableHop` / `StageResumable` between `State World` semantics
commute with the explicit silent/stuttering `SyncStep` (`Trace = []`, explicit `drainPrefix`
parameter) without changing `StageResumable`, `SafeHop`, `ResumableHop`, or `Stmt.endToEndStrict`.
-/

namespace BeamcProofs.Top

open BeamcCore.Opt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.FullPassSound (StepFn Segment ExportedCall eraseInternalEvents
  eraseInternalEvents_append)
open BeamcProofs.Opt.Extracted

/-- Drain a leading `pending` batch into a process's `world` and `mailbox`, preserving every other
component (`pid`, `reds`, ...). -/
def drainProc {World : Type} (p : Process World) (pending : List (Bool × FullVal)) (w' : World) :
    Process World :=
  { p with
      world := w'
      mailbox := BeamcProofs.CertCheck.WorldAhead.enqueueAll p.mailbox pending }

/-- Drain a leading `pending` batch into a state's `world` and `mailbox`, preserving every other
component (`frame`, `stack`, `pid`, `heap`, `reds`, ...). -/
def drainState {World : Type} (s : State World) (pending : List (Bool × FullVal)) (w' : World) :
    State World :=
  { s with process := drainProc s.process pending w' }

@[simp] theorem drainState_process {World : Type} (s : State World)
    (pending : List (Bool × FullVal)) (w' : World) :
    (drainState s pending w').process = drainProc s.process pending w' := rfl

@[simp] theorem drainProc_pid {World : Type} (p : Process World)
    (pending : List (Bool × FullVal)) (w' : World) :
    (drainProc p pending w').pid = p.pid := rfl

@[simp] theorem drainProc_world {World : Type} (p : Process World)
    (pending : List (Bool × FullVal)) (w' : World) :
    (drainProc p pending w').world = w' := rfl

theorem drainProc_reds_eq {World : Type} {p q : Process World}
    {pending : List (Bool × FullVal)} {w' : World}
    (h : { p with reds := 0 } = { q with reds := 0 }) :
    { drainProc p pending w' with reds := 0 } = { drainProc q pending w' with reds := 0 } := by
  cases p; cases q
  simp only [Process.mk.injEq] at h
  obtain ⟨hpid, -, hheap, hmb, hworld⟩ := h
  simp [drainProc, hpid, hheap, hmb, hworld]

/-- The relational edge obtained by adding explicit silent `SyncStep` (`Trace = []`, explicit
`drainPrefix`) to a deterministic `StepFn`. -/
def addSyncEdge {World : Type} (runtime : Runtime World) (commutes : Nat → Nat → Nat → Prop)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (step : StepFn (State World)) (s : State World) (tr : Trace) (s' : State World) : Prop :=
  step s = .next tr s' ∨
    (tr = [] ∧ ∃ pending w',
      SyncStep runtime s.process.pid commutes drainPrefix s.process.world pending w' ∧
      s' = drainState s pending w')

/-- A base step is an `addSyncEdge` step. -/
theorem addSyncEdge_base {World : Type} {runtime : Runtime World}
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {step : StepFn (State World)} {s s' : State World} {tr : Trace}
    (h : step s = .next tr s') : addSyncEdge runtime commutes drainPrefix step s tr s' :=
  .inl h

/-- Lift a `RelSeg (stepEdge step)` into `RelSeg (addSyncEdge ... step)`. -/
theorem RelSeg.toAddSyncEdge {World : Type} {runtime : Runtime World}
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {step : StepFn (State World)} {a b : State World} {n : Nat} {tr : Trace}
    (seg : RelSeg (stepEdge step) a n tr b) :
    RelSeg (addSyncEdge runtime commutes drainPrefix step) a n tr b := by
  induction seg with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (.inl h) ih

/-- Lift a `Segment step` into `RelSeg (addSyncEdge ... step)`. -/
theorem _root_.BeamcProofs.Opt.FullPassSound.Segment.toAddSyncEdge {World : Type}
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {step : StepFn (State World)} {a b : State World} {n : Nat} {tr : Trace}
    (seg : Segment step a n tr b) :
    RelSeg (addSyncEdge runtime commutes drainPrefix step) a n tr b :=
  seg.toRelSeg.toAddSyncEdge

/-- A simulation relation commutes with explicit `SyncStep` when related states share `pid` and
`world` and remain related after draining the same `pending` batch into `w'`. -/
structure SyncStepPreserves {World : Type} (runtime : Runtime World)
    (commutes : Nat → Nat → Nat → Prop)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (rel : State World → State World → Prop) : Prop where
  pid_eq : ∀ {t s}, rel t s → t.process.pid = s.process.pid
  world_eq : ∀ {t s}, rel t s → t.process.world = s.process.world
  drain : ∀ {t s pending w'}, rel t s →
    SyncStep runtime s.process.pid commutes drainPrefix s.process.world pending w' →
    rel (drainState t pending w') (drainState s pending w')

theorem SyncStepPreserves.refl {World : Type} (runtime : Runtime World)
    (commutes : Nat → Nat → Nat → Prop)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop) :
    SyncStepPreserves runtime commutes drainPrefix (fun t s : State World => t = s) where
  pid_eq h := h ▸ rfl
  world_eq h := h ▸ rfl
  drain h _ := h ▸ rfl

theorem SyncStepPreserves.trans {World : Type} {runtime : Runtime World}
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {r₁ r₂ : State World → State World → Prop}
    (h₁ : SyncStepPreserves runtime commutes drainPrefix r₁)
    (h₂ : SyncStepPreserves runtime commutes drainPrefix r₂) :
    SyncStepPreserves runtime commutes drainPrefix (fun t s => ∃ m, r₂ t m ∧ r₁ m s) where
  pid_eq := fun ⟨_, hm, hs⟩ => (h₂.pid_eq hm).trans (h₁.pid_eq hs)
  world_eq := fun ⟨_, hm, hs⟩ => (h₂.world_eq hm).trans (h₁.world_eq hs)
  drain := by
    rintro t s pending w' ⟨m, hm, hs⟩ hsync
    refine ⟨drainState m pending w', h₂.drain hm ?_, h₁.drain hs hsync⟩
    rw [h₁.pid_eq hs, h₁.world_eq hs]
    exact hsync

/-- A thin parallel wrapper around `ResumableHop` whose simulation relation commutes with
explicit silent `SyncStep` (with explicit `drainPrefix`). -/
structure ResumableHopSync {World : Type} (runtime : Runtime World)
    (commutes : Nat → Nat → Nat → Prop)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (target source : StepFn (State World)) (targetStart sourceStart : State World) where
  hop : ResumableHop target source targetStart sourceStart
  sync : SyncStepPreserves runtime commutes drainPrefix hop.sim.related

/-- Identity `ResumableHopSync`. -/
def ResumableHopSync.refl {World : Type} (runtime : Runtime World)
    (commutes : Nat → Nat → Nat → Prop)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (step : StepFn (State World)) (start : State World) :
    ResumableHopSync runtime commutes drainPrefix step step start start where
  hop := ResumableHop.refl step start
  sync := SyncStepPreserves.refl runtime commutes drainPrefix

/-- Composition of `ResumableHopSync` hops. -/
noncomputable def ResumableHopSync.trans {World : Type} {runtime : Runtime World}
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {target middle source : StepFn (State World)}
    {targetStart middleStart sourceStart : State World}
    (first : ResumableHopSync runtime commutes drainPrefix middle source middleStart sourceStart)
    (second : ResumableHopSync runtime commutes drainPrefix target middle targetStart middleStart) :
    ResumableHopSync runtime commutes drainPrefix target source targetStart sourceStart where
  hop := first.hop.trans second.hop
  sync := {
    pid_eq := fun h => by
      obtain ⟨m, hm, hs⟩ := (RankedSimulation.thenHop_related _ _ _).mp h
      exact (second.sync.pid_eq hm).trans (first.sync.pid_eq hs)
    world_eq := fun h => by
      obtain ⟨m, hm, hs⟩ := (RankedSimulation.thenHop_related _ _ _).mp h
      exact (second.sync.world_eq hm).trans (first.sync.world_eq hs)
    drain := fun h hsync => by
      obtain ⟨m, hm, hs⟩ := (RankedSimulation.thenHop_related _ _ _).mp h
      refine (RankedSimulation.thenHop_related _ _ _).mpr ⟨drainState m _ _, ?_, first.sync.drain hs hsync⟩
      refine second.sync.drain hm ?_
      rw [first.sync.pid_eq hs, first.sync.world_eq hs]
      exact hsync }

/-- Replay a finite `addSyncEdge` segment over `resumeStep target` through a `ResumableHopSync`. -/
theorem ResumableHopSync.replay {World : Type} {runtime : Runtime World}
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {target source : StepFn (State World)} {targetStart sourceStart : State World}
    (hs : ResumableHopSync runtime commutes drainPrefix target source targetStart sourceStart)
    {t t' s : State World} {n : Nat} {tr : Trace}
    (seg : RelSeg (addSyncEdge runtime commutes drainPrefix (resumeStep target)) t n tr t')
    (rel : hs.hop.sim.related t s) :
    ∃ k srcTr s', RelSeg (addSyncEdge runtime commutes drainPrefix (resumeStep source)) s k srcTr s' ∧
      hs.hop.sim.related t' s' ∧
      eraseInternalEvents srcTr = eraseInternalEvents tr := by
  induction seg generalizing s with
  | nil => exact ⟨0, [], s, .nil s, rel, rfl⟩
  | @cons a b c len head tail step rest ih =>
    rcases step with base | ⟨rfl, pending, w', hsync, rfl⟩
    · obtain ⟨k1, e1, s1, seg1, rel1, eq1, _⟩ := hs.hop.sim.continuing rel base
      obtain ⟨k2, e2, s2, seg2, rel2, eq2⟩ := ih rel1
      refine ⟨k1 + k2, e1 ++ e2, s2, seg1.toAddSyncEdge.append seg2, rel2, ?_⟩
      simp only [eraseInternalEvents_append, eq1, eq2]
    · have hsyncS : SyncStep runtime s.process.pid commutes drainPrefix s.process.world pending w' := by
        rw [← hs.sync.pid_eq rel, ← hs.sync.world_eq rel]
        exact hsync
      have rel1 := hs.sync.drain rel hsyncS
      obtain ⟨k2, e2, s2, seg2, rel2, eq2⟩ := ih rel1
      refine ⟨k2 + 1, [] ++ e2, s2,
        RelSeg.cons (.inr ⟨rfl, pending, w', hsyncS, rfl⟩) seg2, rel2, ?_⟩
      simpa using eq2

/-- Transfer `Realized` across a `ResumableHopSync` over `resumeStep`. -/
theorem ResumableHopSync.realize {World : Type} {runtime : Runtime World}
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {target source : StepFn (State World)} {targetStart sourceStart : State World}
    (hs : ResumableHopSync runtime commutes drainPrefix target source targetStart sourceStart)
    {t s : State World} {owed : Trace}
    (rel : hs.hop.sim.related t s)
    (rz : Realized (addSyncEdge runtime commutes drainPrefix (resumeStep target))
      (stepEnds (resumeStep target)) t owed) :
    Realized (addSyncEdge runtime commutes drainPrefix (resumeStep source))
      (stepEnds (resumeStep source)) s owed := by
  obtain ⟨k, tr, t', seg, hcase⟩ := rz
  obtain ⟨k1, srcTr, s', seg1, rel', eq1⟩ := hs.replay seg rel
  rcases hcase with hpref | ⟨last, final, hend, hpref⟩
  · refine ⟨k1, srcTr, s', seg1, .inl ?_⟩
    rw [eq1]
    exact hpref
  · obtain ⟨k2, before, last', s'', seg2, hend', eq2⟩ := hs.hop.sim.finished rel' hend
    refine ⟨k1 + k2, srcTr ++ before, s'', seg1.append seg2.toAddSyncEdge,
      .inr ⟨last', final, hend', ?_⟩⟩
    simp only [eraseInternalEvents_append, List.nil_append, List.append_assoc] at hpref eq2 ⊢
    rw [eq1, eq2]
    exact hpref

/-- A `SafeHop` with `SyncStep` commutation, owed only when the source is safe under
`addSyncEdge` over `resumeStep` (`SafeFromCut`). -/
def SafeHopSync {World : Type} (runtime : Runtime World)
    (commutes : Nat → Nat → Nat → Prop)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (target source : StepFn (State World)) (targetStart sourceStart : State World) : Prop :=
  (∀ n tr s, RelSeg (addSyncEdge runtime commutes drainPrefix (resumeStep source)) sourceStart n tr s →
    source s ≠ .stuck) →
  Nonempty (ResumableHopSync runtime commutes drainPrefix target source targetStart sourceStart)

theorem SafeHopSync.trans {World : Type} {runtime : Runtime World}
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {target middle source : StepFn (State World)}
    {targetStart middleStart sourceStart : State World}
    (first : SafeHopSync runtime commutes drainPrefix middle source middleStart sourceStart)
    (second : SafeHopSync runtime commutes drainPrefix target middle targetStart middleStart) :
    SafeHopSync runtime commutes drainPrefix target source targetStart sourceStart := by
  intro safe
  obtain ⟨h1⟩ := first safe
  have safeMid : ∀ n tr m,
      RelSeg (addSyncEdge runtime commutes drainPrefix (resumeStep middle)) middleStart n tr m →
      middle m ≠ .stuck := by
    intro n tr m seg stuck
    obtain ⟨k1, srcTr, s, seg1, rel', _⟩ := h1.replay seg h1.hop.initial
    obtain ⟨k2, rest, s', seg2, srcStuck⟩ := h1.hop.stuckMatches rel' stuck
    exact safe (k1 + k2) (srcTr ++ rest) s' (seg1.append seg2.toAddSyncEdge) srcStuck
  obtain ⟨h2⟩ := second safeMid
  exact ⟨h1.trans h2⟩

/-- Parallel thin wrapper around `StageResumable` whose hops commute with explicit silent
`SyncStep` (`Trace = []`, explicit `drainPrefix`). `StageResumable` itself is untouched. -/
def StageResumableSync {World : Type} (runtime : Runtime World)
    (commutes : Nat → Nat → Nat → Prop)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (external : Exports)
    (funIndex : Option CoreToFullSsa.FunIndexTable) (a b : ssa.SsaProgram) : Prop :=
  ∃ A B, CoreToFullSsa.programExt a external funIndex = some A ∧
    CoreToFullSsa.programExt b external funIndex = some B ∧
    B.atomTable = A.atomTable ∧ funSignatures B.funs = funSignatures A.funs ∧
    (∀ call : ExportedCall, (call.entry B).isSome = (call.entry A).isSome) ∧
    ∀ (call : ExportedCall) (process : Process World) s t, A.RuntimeLinked runtime →
      call.ValidFor A → call.entry A = some s → call.entry B = some t →
      SafeHopSync runtime commutes drainPrefix (FullSsa.step runtime B) (FullSsa.step runtime A)
        (State.initial t process call.args) (State.initial s process call.args)

theorem StageResumableSync.trans {World : Type} {runtime : Runtime World}
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {external : Exports}
    {funIndex : Option CoreToFullSsa.FunIndexTable} {a b c : ssa.SsaProgram}
    (first : StageResumableSync runtime commutes drainPrefix external funIndex a b)
    (second : StageResumableSync runtime commutes drainPrefix external funIndex b c) :
    StageResumableSync runtime commutes drainPrefix external funIndex a c := by
  obtain ⟨A, B, ha, hb, atomsAB, sigAB, entriesAB, hopAB⟩ := first
  obtain ⟨B', C, hb', hc, atomsBC, sigBC, entriesBC, hopBC⟩ := second
  obtain rfl := Option.some.inj (hb.symm.trans hb')
  refine ⟨A, C, ha, hc, atomsBC.trans atomsAB, sigBC.trans sigAB,
    fun call => (entriesBC call).trans (entriesAB call), ?_⟩
  intro call process s u linked valid hs hu
  have present : (call.entry B).isSome := by rw [entriesAB call, hs]; rfl
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp present
  have linkedB : B.RuntimeLinked runtime := FullSsa.Program.runtimeLinked_of_atoms atomsAB linked
  have validB : call.ValidFor B := by
    unfold ExportedCall.ValidFor at valid ⊢
    rw [sigAB]
    exact valid
  exact SafeHopSync.trans (hopAB call process s t linked valid hs ht)
    (hopBC call process t u linkedB validB ht hu)

theorem StageResumableSync.refl {World : Type} {runtime : Runtime World}
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {external : Exports}
    {funIndex : Option CoreToFullSsa.FunIndexTable} {a : ssa.SsaProgram}
    {A : FullSsa.Program} (lowered : CoreToFullSsa.programExt a external funIndex = some A) :
    StageResumableSync runtime commutes drainPrefix external funIndex a a := by
  refine ⟨A, A, lowered, lowered, rfl, rfl, fun _ => rfl, ?_⟩
  intro call process s t _ _ hs ht
  rw [hs] at ht
  cases ht
  exact fun _ => ⟨ResumableHopSync.refl runtime commutes drainPrefix _ _⟩

/-! ## Guarded `SyncStep` commutation (excludes `receive`-interior states)

Inside a `receive` setup span (`LiftResumable.RelR.pre` after `recvNext` on an empty mailbox),
draining a non-empty `pending` batch changes the outcome of the pending branch relative to the
unstepped source. Route B CUT (`FollowCut` / `RtcallCut`) only fires `SyncStep` at BIF call
boundaries (`canSync`), never inside a `receive` setup block. `addSyncEdgeAt canSync` is a
sub-relation of `addSyncEdge`, so unrestricted `ResumableHopSync` / `SafeHopSync` embed directly,
and `RelSeg (addSyncEdgeAt ...)` embeds into `RelSeg (addSyncEdge ...)` (`sourceStepCutResumed`). -/

/-- Relational edge adding explicit silent `SyncStep` only at states satisfying `canSync`. -/
def addSyncEdgeAt {World : Type} (runtime : Runtime World) (commutes : Nat → Nat → Nat → Prop)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (canSync : State World → Prop)
    (step : StepFn (State World)) (s : State World) (tr : Trace) (s' : State World) : Prop :=
  step s = .next tr s' ∨
    (canSync s ∧ tr = [] ∧ ∃ pending w',
      SyncStep runtime s.process.pid commutes drainPrefix s.process.world pending w' ∧
      s' = drainState s pending w')

/-- `addSyncEdgeAt canSync` is a sub-relation of unrestricted `addSyncEdge`. -/
theorem addSyncEdgeAt_le_addSyncEdge {World : Type} {runtime : Runtime World}
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {canSync : State World → Prop} {step : StepFn (State World)}
    {s s' : State World} {tr : Trace}
    (h : addSyncEdgeAt runtime commutes drainPrefix canSync step s tr s') :
    addSyncEdge runtime commutes drainPrefix step s tr s' := by
  rcases h with base | ⟨_, htr, hsync⟩
  · exact .inl base
  · exact .inr ⟨htr, hsync⟩

/-- Lift a `RelSeg (addSyncEdgeAt canSync ...)` into unrestricted `RelSeg (addSyncEdge ...)`. -/
theorem RelSeg.ofAddSyncEdgeAt {World : Type} {runtime : Runtime World}
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {canSync : State World → Prop} {step : StepFn (State World)}
    {a b : State World} {n : Nat} {tr : Trace}
    (seg : RelSeg (addSyncEdgeAt runtime commutes drainPrefix canSync step) a n tr b) :
    RelSeg (addSyncEdge runtime commutes drainPrefix step) a n tr b := by
  induction seg with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (addSyncEdgeAt_le_addSyncEdge h) ih

/-- Lift a `Segment step` into `RelSeg (addSyncEdgeAt canSync ... step)`. -/
theorem _root_.BeamcProofs.Opt.FullPassSound.Segment.toAddSyncEdgeAt {World : Type}
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {canSync : State World → Prop} {step : StepFn (State World)}
    {a b : State World} {n : Nat} {tr : Trace}
    (seg : Segment step a n tr b) :
    RelSeg (addSyncEdgeAt runtime commutes drainPrefix canSync step) a n tr b := by
  induction seg with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (.inl h) ih

/-- Guarded `SyncStep` preservation: only requires `pid_eq`, `world_eq`, and `drain` at states
where `canSyncTgt t` holds. -/
structure SyncStepPreservesAt {World : Type} (runtime : Runtime World)
    (commutes : Nat → Nat → Nat → Prop)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (canSyncTgt canSyncSrc : State World → Prop)
    (rel : State World → State World → Prop) : Prop where
  pid_eq : ∀ {t s}, rel t s → canSyncTgt t → t.process.pid = s.process.pid
  world_eq : ∀ {t s}, rel t s → canSyncTgt t → t.process.world = s.process.world
  canSync_src : ∀ {t s}, rel t s → canSyncTgt t → canSyncSrc s
  drain : ∀ {t s pending w'}, rel t s → canSyncTgt t →
    SyncStep runtime s.process.pid commutes drainPrefix s.process.world pending w' →
    rel (drainState t pending w') (drainState s pending w')

/-- Unrestricted `SyncStepPreserves` implies `SyncStepPreservesAt` for any `canSync`. -/
theorem SyncStepPreserves.toAt {World : Type} {runtime : Runtime World}
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {rel : State World → State World → Prop}
    (h : SyncStepPreserves runtime commutes drainPrefix rel)
    (canSyncTgt canSyncSrc : State World → Prop)
    (hcs : ∀ {t s}, rel t s → canSyncTgt t → canSyncSrc s) :
    SyncStepPreservesAt runtime commutes drainPrefix canSyncTgt canSyncSrc rel where
  pid_eq rel _ := h.pid_eq rel
  world_eq rel _ := h.world_eq rel
  canSync_src := hcs
  drain rel _ hsync := h.drain rel hsync

/-- A `ResumableHop` whose simulation preserves guarded `SyncStep`. -/
structure ResumableHopSyncAt {World : Type} (runtime : Runtime World)
    (commutes : Nat → Nat → Nat → Prop)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (canSyncTgt canSyncSrc : State World → Prop)
    (target source : StepFn (State World)) (targetStart sourceStart : State World) where
  hop : ResumableHop target source targetStart sourceStart
  sync : SyncStepPreservesAt runtime commutes drainPrefix canSyncTgt canSyncSrc hop.sim.related

/-- Composition of `ResumableHopSyncAt` hops. -/
noncomputable def ResumableHopSyncAt.trans {World : Type} {runtime : Runtime World}
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {canSyncTgt canSyncMid canSyncSrc : State World → Prop}
    {target middle source : StepFn (State World)}
    {targetStart middleStart sourceStart : State World}
    (first : ResumableHopSyncAt runtime commutes drainPrefix canSyncMid canSyncSrc
      middle source middleStart sourceStart)
    (second : ResumableHopSyncAt runtime commutes drainPrefix canSyncTgt canSyncMid
      target middle targetStart middleStart) :
    ResumableHopSyncAt runtime commutes drainPrefix canSyncTgt canSyncSrc
      target source targetStart sourceStart where
  hop := first.hop.trans second.hop
  sync := {
    pid_eq := fun h hct => by
      obtain ⟨m, hm, hs⟩ := (RankedSimulation.thenHop_related _ _ _).mp h
      exact (second.sync.pid_eq hm hct).trans (first.sync.pid_eq hs (second.sync.canSync_src hm hct))
    world_eq := fun h hct => by
      obtain ⟨m, hm, hs⟩ := (RankedSimulation.thenHop_related _ _ _).mp h
      exact (second.sync.world_eq hm hct).trans (first.sync.world_eq hs (second.sync.canSync_src hm hct))
    canSync_src := fun h hct => by
      obtain ⟨m, hm, hs⟩ := (RankedSimulation.thenHop_related _ _ _).mp h
      exact first.sync.canSync_src hs (second.sync.canSync_src hm hct)
    drain := fun h hct hsync => by
      obtain ⟨m, hm, hs⟩ := (RankedSimulation.thenHop_related _ _ _).mp h
      have hcm := second.sync.canSync_src hm hct
      refine (RankedSimulation.thenHop_related _ _ _).mpr ⟨drainState m _ _, ?_, first.sync.drain hs hcm hsync⟩
      refine second.sync.drain hm hct ?_
      rw [first.sync.pid_eq hs hcm, first.sync.world_eq hs hcm]
      exact hsync }

/-- Convert an unrestricted `ResumableHopSync` to `ResumableHopSyncAt`. -/
def ResumableHopSync.toAt {World : Type} {runtime : Runtime World}
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {target source : StepFn (State World)} {targetStart sourceStart : State World}
    (hs : ResumableHopSync runtime commutes drainPrefix target source targetStart sourceStart)
    (canSyncTgt canSyncSrc : State World → Prop)
    (hcs : ∀ {t s}, hs.hop.sim.related t s → canSyncTgt t → canSyncSrc s) :
    ResumableHopSyncAt runtime commutes drainPrefix canSyncTgt canSyncSrc
      target source targetStart sourceStart where
  hop := hs.hop
  sync := hs.sync.toAt canSyncTgt canSyncSrc hcs

/-- Replay a finite `addSyncEdgeAt canSyncTgt` segment through a `ResumableHopSyncAt`. -/
theorem ResumableHopSyncAt.replay {World : Type} {runtime : Runtime World}
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {canSyncTgt canSyncSrc : State World → Prop}
    {target source : StepFn (State World)} {targetStart sourceStart : State World}
    (hs : ResumableHopSyncAt runtime commutes drainPrefix canSyncTgt canSyncSrc
      target source targetStart sourceStart)
    {t t' s : State World} {n : Nat} {tr : Trace}
    (seg : RelSeg (addSyncEdgeAt runtime commutes drainPrefix canSyncTgt (resumeStep target)) t n tr t')
    (rel : hs.hop.sim.related t s) :
    ∃ k srcTr s',
      RelSeg (addSyncEdgeAt runtime commutes drainPrefix canSyncSrc (resumeStep source)) s k srcTr s' ∧
      hs.hop.sim.related t' s' ∧
      eraseInternalEvents srcTr = eraseInternalEvents tr := by
  induction seg generalizing s with
  | nil => exact ⟨0, [], s, .nil s, rel, rfl⟩
  | @cons a b c len head tail step rest ih =>
    rcases step with base | ⟨hca, rfl, pending, w', hsync, rfl⟩
    · obtain ⟨k1, e1, s1, seg1, rel1, eq1, _⟩ := hs.hop.sim.continuing rel base
      obtain ⟨k2, e2, s2, seg2, rel2, eq2⟩ := ih rel1
      refine ⟨k1 + k2, e1 ++ e2, s2, seg1.toAddSyncEdgeAt.append seg2, rel2, ?_⟩
      simp only [eraseInternalEvents_append, eq1, eq2]
    · have hsyncS : SyncStep runtime s.process.pid commutes drainPrefix s.process.world pending w' := by
        rw [← hs.sync.pid_eq rel hca, ← hs.sync.world_eq rel hca]
        exact hsync
      have hcs := hs.sync.canSync_src rel hca
      have rel1 := hs.sync.drain rel hca hsyncS
      obtain ⟨k2, e2, s2, seg2, rel2, eq2⟩ := ih rel1
      refine ⟨k2 + 1, [] ++ e2, s2,
        RelSeg.cons (.inr ⟨hcs, rfl, pending, w', hsyncS, rfl⟩) seg2, rel2, ?_⟩
      simpa using eq2

/-- A `SafeHop` with guarded `SyncStep` commutation. -/
def SafeHopSyncAt {World : Type} (runtime : Runtime World)
    (commutes : Nat → Nat → Nat → Prop)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (canSyncTgt canSyncSrc : State World → Prop)
    (target source : StepFn (State World)) (targetStart sourceStart : State World) : Prop :=
  (∀ n tr s, RelSeg (addSyncEdgeAt runtime commutes drainPrefix canSyncSrc (resumeStep source)) sourceStart n tr s →
    source s ≠ .stuck) →
  Nonempty (ResumableHopSyncAt runtime commutes drainPrefix canSyncTgt canSyncSrc
    target source targetStart sourceStart)

theorem SafeHopSyncAt.trans {World : Type} {runtime : Runtime World}
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {canSyncTgt canSyncMid canSyncSrc : State World → Prop}
    {target middle source : StepFn (State World)}
    {targetStart middleStart sourceStart : State World}
    (first : SafeHopSyncAt runtime commutes drainPrefix canSyncMid canSyncSrc
      middle source middleStart sourceStart)
    (second : SafeHopSyncAt runtime commutes drainPrefix canSyncTgt canSyncMid
      target middle targetStart middleStart) :
    SafeHopSyncAt runtime commutes drainPrefix canSyncTgt canSyncSrc
      target source targetStart sourceStart := by
  intro safe
  obtain ⟨h1⟩ := first safe
  have safeMid : ∀ n tr m,
      RelSeg (addSyncEdgeAt runtime commutes drainPrefix canSyncMid (resumeStep middle)) middleStart n tr m →
      middle m ≠ .stuck := by
    intro n tr m seg stuck
    obtain ⟨k1, srcTr, s, seg1, rel', _⟩ := h1.replay seg h1.hop.initial
    obtain ⟨k2, rest, s', seg2, srcStuck⟩ := h1.hop.stuckMatches rel' stuck
    exact safe (k1 + k2) (srcTr ++ rest) s' (seg1.append seg2.toAddSyncEdgeAt) srcStuck
  obtain ⟨h2⟩ := second safeMid
  exact ⟨h1.trans h2⟩

/-- `StageResumableSync` variant where each hop's underlying `ResumableHopSync` additionally
transfers a state guard `canSync B u → canSync A v` across `low.hop.sim.related`. -/
def StageResumableSyncAt {World : Type} (runtime : Runtime World)
    (commutes : Nat → Nat → Nat → Prop)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (canSync : FullSsa.Program → State World → Prop)
    (external : Exports)
    (funIndex : Option CoreToFullSsa.FunIndexTable) (a b : ssa.SsaProgram) : Prop :=
  ∃ A B, CoreToFullSsa.programExt a external funIndex = some A ∧
    CoreToFullSsa.programExt b external funIndex = some B ∧
    B.atomTable = A.atomTable ∧ funSignatures B.funs = funSignatures A.funs ∧
    (∀ call : ExportedCall, (call.entry B).isSome = (call.entry A).isSome) ∧
    ∀ (call : ExportedCall) (process : Process World) s t, A.RuntimeLinked runtime →
      call.ValidFor A → call.entry A = some s → call.entry B = some t →
      (∀ n tr x, RelSeg (addSyncEdge runtime commutes drainPrefix
          (resumeStep (FullSsa.step runtime A)))
          (State.initial s process call.args) n tr x → FullSsa.step runtime A x ≠ .stuck) →
      ∃ low : ResumableHopSync runtime commutes drainPrefix
          (FullSsa.step runtime B) (FullSsa.step runtime A)
          (State.initial t process call.args) (State.initial s process call.args),
        ∀ {u v}, low.hop.sim.related u v → canSync B u → canSync A v

theorem StageResumableSyncAt.trans {World : Type} {runtime : Runtime World}
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {canSync : FullSsa.Program → State World → Prop}
    {external : Exports}
    {funIndex : Option CoreToFullSsa.FunIndexTable} {a b c : ssa.SsaProgram}
    (first : StageResumableSyncAt runtime commutes drainPrefix canSync external funIndex a b)
    (second : StageResumableSyncAt runtime commutes drainPrefix canSync external funIndex b c) :
    StageResumableSyncAt runtime commutes drainPrefix canSync external funIndex a c := by
  obtain ⟨A, B, ha, hb, atomsAB, sigAB, entriesAB, hopAB⟩ := first
  obtain ⟨B', C, hb', hc, atomsBC, sigBC, entriesBC, hopBC⟩ := second
  obtain rfl := Option.some.inj (hb.symm.trans hb')
  refine ⟨A, C, ha, hc, atomsBC.trans atomsAB, sigBC.trans sigAB,
    fun call => (entriesBC call).trans (entriesAB call), ?_⟩
  intro call process s u linked valid hs hu safe
  have present : (call.entry B).isSome := by rw [entriesAB call, hs]; rfl
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp present
  have linkedB : B.RuntimeLinked runtime := FullSsa.Program.runtimeLinked_of_atoms atomsAB linked
  have validB : call.ValidFor B := by
    unfold ExportedCall.ValidFor at valid ⊢
    rw [sigAB]
    exact valid
  obtain ⟨h1, p1⟩ := hopAB call process s t linked valid hs ht safe
  have safeMid : ∀ n tr m,
      RelSeg (addSyncEdge runtime commutes drainPrefix (resumeStep (FullSsa.step runtime B)))
        (State.initial t process call.args) n tr m →
      FullSsa.step runtime B m ≠ .stuck := by
    intro n tr m seg stuck
    obtain ⟨k1, srcTr, s', seg1, rel', _⟩ := h1.replay seg h1.hop.initial
    obtain ⟨k2, rest, s'', seg2, srcStuck⟩ := h1.hop.stuckMatches rel' stuck
    exact safe (k1 + k2) (srcTr ++ rest) s'' (seg1.append seg2.toAddSyncEdge) srcStuck
  obtain ⟨h2, p2⟩ := hopBC call process t u linkedB validB ht hu safeMid
  exact ⟨h1.trans h2, fun {x z} ⟨y, h2r, h1r, _⟩ hx => p1 h1r.2 (p2 h2r.2 hx)⟩

theorem StageResumableSyncAt.refl {World : Type} {runtime : Runtime World}
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {canSync : FullSsa.Program → State World → Prop}
    {external : Exports}
    {funIndex : Option CoreToFullSsa.FunIndexTable} {a : ssa.SsaProgram}
    {A : FullSsa.Program} (lowered : CoreToFullSsa.programExt a external funIndex = some A) :
    StageResumableSyncAt runtime commutes drainPrefix canSync external funIndex a a := by
  refine ⟨A, A, lowered, lowered, rfl, rfl, fun _ => rfl, ?_⟩
  intro call process s t _ _ hs ht _
  rw [hs] at ht
  cases ht
  exact ⟨ResumableHopSync.refl runtime commutes drainPrefix _ _, by rintro _ _ rfl h; exact h⟩

/-- Block-level predicate matching `RouteB.Checker.CutWhole.isSyncCallSite`. -/
def isSyncCallBlock (blk : FullSsa.Block) : Prop :=
  match blk with
  | .prim ⟨.callBif _ _, _, _, _⟩
  | .control (.callImport _ _ _ _)
  | .control (.callApply _ _ _ _)
  | .control (.callClosure _ _ _)
  | .ext (.caughtCall _ _) => True
  | _ => False

/-- Generic "at a `isSyncCallBlock` after zero or more `isCheck` fallthrough blocks" predicate. -/
inductive AtSyncChainOf (isCheck : FullSsa.Block → Prop) (code : FullSsa.Program) :
    Nat → Nat → Prop where
  | call {m pc : Nat} {blk : FullSsa.Block}
      (hblk : (code.blocks m)[pc]? = some blk) (hc : isSyncCallBlock blk) :
      AtSyncChainOf isCheck code m pc
  | check {m pc : Nat} {blk : FullSsa.Block}
      (hblk : (code.blocks m)[pc]? = some blk) (her : isCheck blk)
      (hnext : AtSyncChainOf isCheck code m (pc + 1)) :
      AtSyncChainOf isCheck code m pc

end BeamcProofs.Top
