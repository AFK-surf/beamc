/-
Liveness simulation on the translated program (`LiveStepSound`).

Two states of the `CoreToFullSsa` image that agree on every register live at each frame's code
point (`ProgLive`) step in lockstep: the same trace, the same final result, and successor states
related again (`live_step`). A state that differs from a reachable one only in dead *registers*
therefore runs exactly like it (`liveSimulation`; as a hop, `liveHop` / `liveHopEntry`). Only
registers: both states have the same process (`Similar.process`, heap included); a collection's
heap relocation is covered separately by `gc_preserves_full`.

The relation (`StateRel`) is general over frames: the active frame and every saved caller agree on
the registers live at their own code point; a caller excludes the slots its call writes on return
(`workerDsts.getD [dst]`, the slots `returnValues` writes); every installed handler and every
protected call's exception edge (`callHandler`) adds the registers live at its landing point, the
point `unwind` resumes at with the frame's registers unchanged. A blocked step is related like a
continuing one, so the relation survives a scheduler resume: `liveSimulationResumed` is the same
simulation for `Top.resumeStep` (V5's resumable interface, `Refine/Resumable.lean`).

Scope of the proof (lead ruling 2026-12-10 06:02): `CoreToFullSsa` emits no extended row and no
handler terminator, so in reachable states every handler stack is empty and no saved caller has an
exception edge (`reachable_no_handlers`, `reachable_no_call_handler`). The step proof uses these two
invariants and covers the handler fields only vacuously. **When D1 (Front C) extends the
translation with extended rows, exception calls and handlers, both invariants fail and
`live_step` must gain the extended-row and handler branches**; the statement and the relation stay
as they are. This uncovered scope is the `lowHop` sub-task `L-LIVE-D1`
(`proofs/scripts/top_obligations.py`). Likewise `.blocked` results, receive and wait are handled
structurally only (the relation and `Lift` cover them), but the current image emits no wait or
receive row, so no translated step blocks; covering them for real is part of `L-LIVE-D1`.

A failing primitive writes none of its results: its failure edge keeps every register, and the
relation is re-established at the failure target from `LiveAt.side`, which (like `extWrites` for the
failure and handler paths of extended rows) does not remove the instruction's definitions.

Premise `TransferTotal`: the `lower_rt` transfer functions succeed on every instruction and
terminator. Every function the `verify_lower_rt` checker accepts satisfies it
(`transfer_total_of_verify`), so `live_step_of_verify` needs only the checker's acceptance of each
function, which `lower_rt` establishes for every function it lowers.

Composition (not in this file): the relation compares the active frame on the registers live
*before* its instruction (`LiveAt`), callers on those live after their call; a collection at a
safepoint preserves `LiveAcross` roots, which differ from the former by the instruction's own
operands (premise `P-OPND`).
-/
import BeamcProofs.Sim.SsaToMach.StackMapCheck.Semantics
import BeamcProofs.Opt.FullPassSound.Gvn.ReferencePreemption
import BeamcProofs.Opt.FullPassSound.Gvn.EntryCalls
import BeamcProofs.Opt.FullPassSound.Gvn.CallAgreement
import BeamcProofs.Refine.Resumable

namespace BeamcProofs.Sim.SsaToMach.StackMapCheck.LiveStep

open Aeneas Aeneas.Std Result BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Spec BeamcProofs.Spec.FullMachine BeamcProofs.Spec.FullSsa
open BeamcProofs.Sim.SsaToMach.StackMapCheck (LiveAt newVals newBlocks ids)
open BeamcProofs.Sim.SsaToMach.StackMapCheck.Semantics
open BeamcProofs.Sim.SsaToMach.StackMapCheck.Semantics.FullSsaShape
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot operand blockPc ModuleFunctionAt)
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal (moduleLayout)
open BeamcProofs.Opt.FullPassSound (ProgramReachable StutteringSimulation Segment)
open BeamcProofs.Opt.FullPassSound.Gvn (NoReferenceHandlers unwind_empty_handlers controlCallMode)

open Lean Elab in
local elab "machinePrivate%" helper:ident : term => do
  let moduleName := `BeamcProofs.Spec.FullMachine
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))

/-- `FullMachine.returnCall` (private there): the return of a builtin call to its caller. -/
private abbrev returnCallM {World : Type} := @BeamcProofs.Spec.FullMachine.returnCall World

variable {World : Type}

/-! ### Register agreement -/

/-- Two register files agree on the slots `A` selects. -/
def Agree (A : Nat → Prop) (r1 r2 : RegFile) : Prop := ∀ r, A r → r1 r = r2 r

theorem Agree.mono {A B : Nat → Prop} {r1 r2 : RegFile} (h : Agree A r1 r2) (sub : ∀ r, B r → A r) :
    Agree B r1 r2 := fun r hr => h r (sub r hr)

theorem Agree.write {A : Nat → Prop} {r1 r2 : RegFile} (h : Agree A r1 r2) (d : Nat) (v : FullVal) :
    Agree (fun r => A r ∨ r = d) (r1.write d v) (r2.write d v) := by
  intro r hr
  unfold RegFile.write
  split
  · rfl
  · rename_i ne
    rcases hr with hr | hr
    · exact h r hr
    · exact absurd hr.symm ne

theorem Agree.fold {A : Nat → Prop} {r1 r2 : RegFile} (h : Agree A r1 r2) (ws : List (Nat × FullVal)) :
    Agree (fun r => A r ∨ r ∈ ws.map Prod.fst)
      (ws.foldl (fun (regs : RegFile) (w : Nat × FullVal) => regs.write w.1 w.2) r1)
      (ws.foldl (fun (regs : RegFile) (w : Nat × FullVal) => regs.write w.1 w.2) r2) := by
  induction ws generalizing A r1 r2 with
  | nil => exact fun r hr => h r (by simpa using hr)
  | cons w rest ih =>
    refine (ih (h.write w.1 w.2)).mono ?_
    intro r hr
    simp only [List.map_cons, List.mem_cons] at hr
    rcases hr with hr | hr | hr
    · exact Or.inl (Or.inl hr)
    · exact Or.inl (Or.inr hr)
    · exact Or.inr hr

theorem Agree.writeMany {A : Nat → Prop} {r1 r2 u1 : RegFile} (h : Agree A r1 r2) {ds : List Nat}
    {vs : List FullVal} (w : r1.writeMany ds vs = some u1) :
    ∃ u2, r2.writeMany ds vs = some u2 ∧ Agree (fun r => A r ∨ r ∈ ds) u1 u2 := by
  induction ds generalizing A r1 r2 u1 vs with
  | nil =>
    cases vs with
    | nil =>
      have same : r1 = u1 := Option.some.inj w
      subst same
      exact ⟨r2, rfl, fun r hr => h r (by simpa using hr)⟩
    | cons v vs => cases w
  | cons d ds ih =>
    cases vs with
    | nil => cases w
    | cons v vs =>
      obtain ⟨u2, w2, agree⟩ := ih (h.write d v) w
      refine ⟨u2, w2, agree.mono ?_⟩
      intro r hr
      simp only [List.mem_cons] at hr
      rcases hr with hr | hr | hr
      · exact Or.inl (Or.inl hr)
      · exact Or.inl (Or.inr hr)
      · exact Or.inr hr

theorem writeMany_none {r1 : RegFile} (r2 : RegFile) {ds : List Nat} {vs : List FullVal}
    (w : r1.writeMany ds vs = none) : r2.writeMany ds vs = none := by
  induction ds generalizing r1 r2 vs with
  | nil => cases vs with
    | nil => cases w
    | cons v vs => rfl
  | cons d ds ih => cases vs with
    | nil => rfl
    | cons v vs => exact ih (r1 := r1.write d v) (r2.write d v) w

theorem mapM_read_agree {r1 r2 : RegFile} (os : List Operand)
    (h : ∀ o ∈ os, o.read r1 = o.read r2) : os.mapM (Operand.read r1) = os.mapM (Operand.read r2) := by
  induction os with
  | nil => rfl
  | cons o rest ih =>
    simp only [List.mapM_cons, h o List.mem_cons_self, ih (fun o m => h o (List.mem_cons_of_mem _ m))]

theorem mapM_pairs_agree {r1 r2 : RegFile} (ps : List (Nat × Operand))
    (h : ∀ p ∈ ps, p.2.read r1 = p.2.read r2) :
    ps.mapM (fun (dst, o) => (o.read r1).map (dst, ·)) =
      ps.mapM (fun (dst, o) => (o.read r2).map (dst, ·)) := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.mapM_cons, h p List.mem_cons_self, ih (fun p m => h p (List.mem_cons_of_mem _ m))]

theorem mapM_pairs_fst {r : RegFile} : ∀ (ps : List (Nat × Operand)) {vs : List (Nat × FullVal)},
    ps.mapM (fun (dst, o) => (o.read r).map (dst, ·)) = some vs → vs.map Prod.fst = ps.map Prod.fst
  | [], vs, h => by
    have : [] = vs := Option.some.inj h
    subst this
    rfl
  | p :: rest, vs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    cases hp : p.2.read r with
    | none => simp [hp] at h
    | some v =>
      cases hr : rest.mapM (fun (dst, o) => (o.read r).map (dst, ·)) with
      | none => simp [hp, hr] at h
      | some ws =>
        simp only [hp, hr, Option.map_some, Option.bind_some, Option.pure_def, Option.some.injEq] at h
        subst h
        simp [mapM_pairs_fst rest hr]

/-! ### The relation -/

/-- A saved caller: control fields equal; registers live at its return point agree, except the
slots the call writes on return; each handler and the protected call's exception edge add the
registers live at its landing point. -/
structure ContRel (core : ssa.SsaProgram) (c1 c2 : Continuation) : Prop where
  dst : c1.dst = c2.dst
  workerDsts : c1.workerDsts = c2.workerDsts
  callHandler : c1.callHandler = c2.callHandler
  point : c1.frame.point = c2.frame.point
  handlers : c1.frame.handlers = c2.frame.handlers
  caught : c1.frame.caught = c2.frame.caught
  regs : Agree (fun r => ProgLive core c1.frame.point r ∧ r ∉ c1.workerDsts.getD [c1.dst])
    c1.frame.regs c2.frame.regs
  handlerRegs : ∀ h ∈ c1.frame.handlers,
    Agree (ProgLive core { c1.frame.point with pc := h.target }) c1.frame.regs c2.frame.regs
  callHandlerRegs : ∀ h, c1.callHandler = some h →
    Agree (ProgLive core { c1.frame.point with pc := h.target }) c1.frame.regs c2.frame.regs

/-- Equal control and process, related callers, active registers agreeing on `A`. -/
structure Similar (core : ssa.SsaProgram) (A : Nat → Prop) (s1 s2 : State World) : Prop where
  point : s1.frame.point = s2.frame.point
  handlers : s1.frame.handlers = s2.frame.handlers
  caught : s1.frame.caught = s2.frame.caught
  process : s1.process = s2.process
  stack : List.Forall₂ (ContRel core) s1.stack s2.stack
  regs : Agree A s1.frame.regs s2.frame.regs

/-- The liveness relation: the active frame agrees on the registers live at its point and at
each of its handlers' landing points; every saved caller is related by `ContRel`. -/
structure StateRel (core : ssa.SsaProgram) (s1 s2 : State World) : Prop where
  sim : Similar core (ProgLive core s1.frame.point) s1 s2
  handlerRegs : ∀ h ∈ s1.frame.handlers,
    Agree (ProgLive core { s1.frame.point with pc := h.target }) s1.frame.regs s2.frame.regs

/-- Results of two related steps: equal traces and final results, related successors. -/
inductive Lift (R : State World → State World → Prop) :
    TracedStep (State World) → TracedStep (State World) → Prop
  | stuck : Lift R .stuck .stuck
  | done (trace : Trace) (final : Final) : Lift R (.done trace final) (.done trace final)
  | next {trace : Trace} {a b : State World} : R a b → Lift R (.next trace a) (.next trace b)
  | blocked {trace : Trace} {a b : State World} : R a b → Lift R (.blocked trace a) (.blocked trace b)

theorem Lift.prepend {R : State World → State World → Prop} {x y : TracedStep (State World)}
    (h : Lift R x y) (trace : Trace) : Lift R (x.prepend trace) (y.prepend trace) := by
  cases h
  · exact .stuck
  · exact .done _ _
  · exact .next ‹_›
  · exact .blocked ‹_›

/-- `LiveStepSound`'s conclusion for one step. -/
abbrev StepRel (core : ssa.SsaProgram) : TracedStep (State World) → TracedStep (State World) → Prop :=
  Lift (StateRel core)

/-! ### The relation only constrains live registers -/

theorem ContRel.refl (core : ssa.SsaProgram) (c : Continuation) : ContRel core c c :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- A suspended caller's registers can be replaced by any file that agrees on the registers live
at its return point other than its return slots (and at its handlers' and exception edge's
landing points). -/
theorem ContRel.replaceRegs (core : ssa.SsaProgram) (c : Continuation) (r : RegFile)
    (live : Agree (fun x => ProgLive core c.frame.point x ∧ x ∉ c.workerDsts.getD [c.dst])
      c.frame.regs r)
    (handlerLive : ∀ h ∈ c.frame.handlers,
      Agree (ProgLive core { c.frame.point with pc := h.target }) c.frame.regs r)
    (callLive : ∀ h, c.callHandler = some h →
      Agree (ProgLive core { c.frame.point with pc := h.target }) c.frame.regs r) :
    ContRel core c { c with frame := { c.frame with regs := r } } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, live, handlerLive, callLive⟩

theorem StateRel.refl (core : ssa.SsaProgram) (s : State World) : StateRel core s s :=
  ⟨⟨rfl, rfl, rfl, rfl, List.forall₂_same.mpr fun c _ => ContRel.refl core c, fun _ _ => rfl⟩,
    fun _ _ _ _ => rfl⟩

/-- Replacing the active frame's registers by any file that agrees on the registers live at its
point (and at its handlers' landing points) keeps the relation: the dead registers are free.
This lemma is about the active frame; for a suspended caller frame the same freedom (its dead
registers and its return slots) is `ContRel.replaceRegs`. -/
theorem StateRel.replaceRegs (core : ssa.SsaProgram) (s : State World) (r : RegFile)
    (live : Agree (ProgLive core s.frame.point) s.frame.regs r)
    (handlerLive : ∀ h ∈ s.frame.handlers,
      Agree (ProgLive core { s.frame.point with pc := h.target }) s.frame.regs r) :
    StateRel core s (s.withRegs r) :=
  ⟨⟨rfl, rfl, rfl, rfl, List.forall₂_same.mpr fun c _ => ContRel.refl core c, live⟩, handlerLive⟩

/-- In particular, erasing every register not live at the active frame's point (and with no
handler installed) keeps the relation. Active frame only; suspended callers: `ContRel.replaceRegs`. -/
theorem StateRel.eraseDead (core : ssa.SsaProgram) (s : State World) (empty : s.frame.handlers = []) :
    StateRel core s (s.withRegs fun r =>
      @ite _ (ProgLive core s.frame.point r) (Classical.propDecidable _) (s.frame.regs r) none) :=
  StateRel.replaceRegs core s _ (fun r hr => by simp [hr]) (by rw [empty]; intro h m; cases m)

/-- Keep the registers `P` selects, erase the others. -/
noncomputable def keepIf (P : Nat → Prop) (regs : RegFile) : RegFile := fun x =>
  @ite _ (P x) (Classical.propDecidable _) (regs x) none

theorem keepIf_of {P : Nat → Prop} {regs : RegFile} {x : Nat} (h : P x) : keepIf P regs x = regs x := by
  unfold keepIf
  exact ite_eq_left h

/-- The registers of a suspended caller that `ContRel` compares. -/
def contLive (core : ssa.SsaProgram) (c : Continuation) (x : Nat) : Prop :=
  ProgLive core c.frame.point x ∧ x ∉ c.workerDsts.getD [c.dst]

/-- A suspended caller with every register erased except those live at its return point and
not among its return slots. -/
noncomputable def eraseCont (core : ssa.SsaProgram) (c : Continuation) : Continuation :=
  { c with frame := { c.frame with regs := keepIf (contLive core c) c.frame.regs } }

/-- Erasing a suspended caller's dead registers and return slots keeps it related (no handler and
no exception edge on it, as in every reachable state today). -/
theorem ContRel.eraseDead (core : ssa.SsaProgram) (c : Continuation)
    (noHandlers : c.frame.handlers = []) (noEdge : c.callHandler = none) :
    ContRel core c (eraseCont core c) :=
  ContRel.replaceRegs core c _ (fun x hx => (keepIf_of (P := contLive core c) hx).symm) (by rw [noHandlers]; intro h m; cases m)
    (by rw [noEdge]; intro h e; cases e)

/-- Every frame of a state, active and suspended, with its dead registers erased. -/
noncomputable def eraseAll (core : ssa.SsaProgram) (s : State World) : State World :=
  { frame := { s.frame with regs := keepIf (ProgLive core s.frame.point) s.frame.regs }
    stack := s.stack.map (eraseCont core)
    process := s.process }

theorem forall₂_erase (core : ssa.SsaProgram) :
    ∀ (l : List Continuation), (∀ c ∈ l, c.frame.handlers = [] ∧ c.callHandler = none) →
      List.Forall₂ (ContRel core) l (l.map (eraseCont core))
  | [], _ => .nil
  | c :: rest, h => .cons (ContRel.eraseDead core c (h c List.mem_cons_self).1 (h c List.mem_cons_self).2)
      (forall₂_erase core rest fun c m => h c (List.mem_cons_of_mem _ m))

/-- **Erasing the dead registers of every frame keeps the relation** — the shape a copying
collection that drops all dead slots produces (registers only; the heap is
`gc_preserves_full`'s). -/
theorem StateRel.eraseAll (core : ssa.SsaProgram) (s : State World) (q : NoReferenceHandlers s) :
    StateRel core s (eraseAll core s) :=
  ⟨⟨rfl, rfl, rfl, rfl, forall₂_erase core s.stack q.2, fun r hr => (keepIf_of hr).symm⟩,
    by rw [q.1]; intro h m; cases m⟩

/-! ### Reachability invariants of the current image (fail after D1) -/

/-- In a reachable state of the translated program every handler stack is empty.
Invalid once D1 adds handler terminators / extended rows to `CoreToFullSsa`. -/
theorem reachable_no_handlers {core : ssa.SsaProgram} {external : Exports} {code : FullSsa.Program}
    {runtime : Runtime World} {s : State World}
    (run : BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) core external = some code)
    (reached : ProgramReachable runtime code s) :
    s.frame.handlers = [] ∧ ∀ c ∈ s.stack, c.frame.handlers = [] :=
  have q := BeamcProofs.Opt.FullPassSound.Gvn.empty_reference_handlers run reached
  ⟨q.1, fun c m => (q.2 c m).1⟩

/-- In a reachable state of the translated program no saved caller has a protected call's
exception edge. Invalid once D1 adds caught calls to `CoreToFullSsa`. -/
theorem reachable_no_call_handler {core : ssa.SsaProgram} {external : Exports} {code : FullSsa.Program}
    {runtime : Runtime World} {s : State World}
    (run : BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) core external = some code)
    (reached : ProgramReachable runtime code s) :
    ∀ c ∈ s.stack, c.callHandler = none :=
  have q := BeamcProofs.Opt.FullPassSound.Gvn.empty_reference_handlers run reached
  fun c m => (q.2 c m).2

/-- Both invariants together, in the form the step proof uses. -/
theorem reachable_quiet {core : ssa.SsaProgram} {external : Exports} {code : FullSsa.Program}
    {runtime : Runtime World} {s : State World}
    (run : BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) core external = some code)
    (reached : ProgramReachable runtime code s) : NoReferenceHandlers s :=
  ⟨(reachable_no_handlers run reached).1, fun c m =>
    ⟨(reachable_no_handlers run reached).2 c m, reachable_no_call_handler run reached c m⟩⟩

/-! ### Machine operations on related states -/

section Ops

variable {core : ssa.SsaProgram} {A : Nat → Prop} {s1 s2 : State World}

theorem quiet_stack {l1 l2 : List Continuation} (h : List.Forall₂ (ContRel core) l1 l2)
    (q : ∀ c ∈ l1, c.frame.handlers = [] ∧ c.callHandler = none) :
    ∀ c ∈ l2, c.frame.handlers = [] ∧ c.callHandler = none := by
  induction h with
  | nil => intro c m; cases m
  | @cons a b _ _ hc _ ih =>
    intro c m
    rcases List.mem_cons.mp m with rfl | m
    · have qa := q a List.mem_cons_self
      exact ⟨by rw [← hc.handlers]; exact qa.1, by rw [← hc.callHandler]; exact qa.2⟩
    · exact ih (fun c m => q c (List.mem_cons_of_mem _ m)) c m

theorem Similar.quiet (sim : Similar core A s1 s2) (q : NoReferenceHandlers s1) :
    NoReferenceHandlers s2 :=
  ⟨by rw [← sim.handlers]; exact q.1, quiet_stack sim.stack q.2⟩

theorem raise_done {s : State World} (q : NoReferenceHandlers s) (e : Exception) :
    s.raise e = .done [.evExit e] (.exited e) :=
  unwind_empty_handlers s.process e q.1 q.2

theorem Similar.raiseRel (sim : Similar core A s1 s2) (q : NoReferenceHandlers s1)
    {R : State World → State World → Prop} (e : Exception) : Lift R (s1.raise e) (s2.raise e) := by
  rw [raise_done q, raise_done (sim.quiet q)]
  exact .done _ _

theorem Similar.withProcess (sim : Similar core A s1 s2) (p : Process World) :
    Similar core A { s1 with process := p } { s2 with process := p } :=
  ⟨sim.point, sim.handlers, sim.caught, rfl, sim.stack, sim.regs⟩

theorem charge_eq (s : State World) (runtime : Runtime World) (cost : Nat) :
    s.charge runtime cost = ((Spec.charge runtime.sliceReds s.process.reds cost).1,
      { s with process := { s.process with reds := (Spec.charge runtime.sliceReds s.process.reds cost).2 } }) := by
  unfold State.charge
  generalize Spec.charge runtime.sliceReds s.process.reds cost = p
  cases p
  rfl

/-- Close a relation at the active frame's point from agreement on a larger set. -/
theorem Similar.rel (sim : Similar core A s1 s2) (q : s1.frame.handlers = [])
    (live : ∀ r, ProgLive core s1.frame.point r → A r) : StateRel core s1 s2 :=
  ⟨⟨sim.point, sim.handlers, sim.caught, sim.process, sim.stack, sim.regs.mono live⟩,
    by rw [q]; intro h m; cases m⟩

theorem Similar.atPc (sim : Similar core A s1 s2) (t : Nat) :
    Similar core A (s1.atPc t) (s2.atPc t) :=
  ⟨by simp only [State.atPc, sim.point], sim.handlers, sim.caught, sim.process, sim.stack, sim.regs⟩

theorem Similar.withRegs (sim : Similar core A s1 s2) {B : Nat → Prop} {u1 u2 : RegFile}
    (h : Agree B u1 u2) : Similar core B (s1.withRegs u1) (s2.withRegs u2) :=
  ⟨sim.point, sim.handlers, sim.caught, sim.process, sim.stack, h⟩

theorem Similar.advanceRel (sim : Similar core A s1 s2) (q : NoReferenceHandlers s1)
    (live : ∀ r, ProgLive core ⟨s1.frame.point.modAtom, s1.frame.point.pc + 1⟩ r → A r) :
    StateRel core s1.advance s2.advance := by
  unfold State.advance
  rw [← sim.point]
  exact (sim.atPc _).rel q.1 live

theorem Similar.jumpRel (sim : Similar core A s1 s2) (q : NoReferenceHandlers s1)
    (runtime : Runtime World) (t : Nat)
    (live : ∀ r, ProgLive core ⟨s1.frame.point.modAtom, t⟩ r → A r) :
    Lift (StateRel core) (jump runtime s1 t) (jump runtime s2 t) := by
  unfold jump
  rw [← sim.point]
  split
  · rw [charge_eq, charge_eq, ← sim.process]
    exact .next (((sim.withProcess
      { s1.process with reds := (Spec.charge runtime.sliceReds s1.process.reds 1).2 }).atPc t).rel q.1 live)
  · exact .next ((sim.atPc t).rel q.1 live)

theorem Similar.edgeRel (sim : Similar core A s1 s2) (q : NoReferenceHandlers s1)
    (runtime : Runtime World) (e : Edge)
    (reads : ∀ p ∈ e.arguments, p.2.read s1.frame.regs = p.2.read s2.frame.regs)
    (live : ∀ r, ProgLive core ⟨s1.frame.point.modAtom, e.target⟩ r → r ∉ e.arguments.map Prod.fst → A r) :
    Lift (StateRel core) (execEdge runtime s1 e) (execEdge runtime s2 e) := by
  unfold execEdge
  rw [← mapM_pairs_agree e.arguments reads]
  cases h : e.arguments.mapM (fun (dst, o) => (o.read s1.frame.regs).map (dst, ·)) with
  | none => exact .stuck
  | some vs =>
    have fsts := mapM_pairs_fst e.arguments h
    have agree := sim.regs.fold vs
    refine (sim.withRegs agree).jumpRel q runtime e.target ?_
    intro r hr
    by_cases m : r ∈ e.arguments.map Prod.fst
    · exact Or.inr (fsts ▸ m)
    · exact Or.inl (live r hr m)

/-- Enter a callee: the new frame's registers are equal; a kept caller is saved with its
return slots excluded. -/
theorem Similar.enterRel (sim : Similar core A s1 s2) (q : NoReferenceHandlers s1)
    (pt : FullMachine.Point) (args : List FullVal) (mode : CallMode)
    (adv : mode ≠ .tail → ∀ r, ProgLive core ⟨s1.frame.point.modAtom, s1.frame.point.pc + 1⟩ r →
      r ∉ mode.writes → A r) :
    Lift (StateRel core) (enterCall s1 pt args mode) (enterCall s2 pt args mode) := by
  have saved (dst : Nat) (wd : Option (List Nat)) (hw : wd.getD [dst] = mode.writes)
      (kept : mode ≠ .tail) :
      ContRel core ⟨s1.advance.frame, dst, wd, none⟩ ⟨s2.advance.frame, dst, wd, none⟩ := by
    refine ⟨rfl, rfl, rfl, ?_, sim.handlers, sim.caught, ?_, ?_, ?_⟩
    · simp only [State.advance, State.atPc, sim.point]
    · intro r ⟨hl, hn⟩
      exact sim.regs r (adv kept r hl (hw ▸ hn))
    · intro h m
      simp only [State.advance, State.atPc, q.1] at m
      cases m
    · intro h e
      cases e
  have entered : ∀ (st : List Continuation) (st' : List Continuation),
      List.Forall₂ (ContRel core) st st' →
      StateRel core (⟨⟨pt, fun reg => args[reg]?, [], none⟩, st, s1.process⟩ : State World)
        ⟨⟨pt, fun reg => args[reg]?, [], none⟩, st', s2.process⟩ := by
    intro st st' h
    exact ⟨⟨rfl, rfl, rfl, sim.process, h, fun _ _ => rfl⟩, by intro h m; cases m⟩
  cases mode with
  | tail => exact .next (entered _ _ sim.stack)
  | keep dst => exact .next (entered _ _ (.cons (saved dst none rfl (by simp)) sim.stack))
  | keepMany dsts => exact .next (entered _ _ (.cons (saved 0 (some dsts) rfl (by simp)) sim.stack))

theorem Similar.returnValuesRel (sim : Similar core A s1 s2) (q : NoReferenceHandlers s1)
    (values : List FullVal) :
    Lift (StateRel core) (FullMachine.returnValues s1 values) (FullMachine.returnValues s2 values) := by
  obtain ⟨_, _, _, process, stack, _⟩ := sim
  have qs := q.2
  cases s1 with
  | mk f1 st1 p1 =>
    cases s2 with
    | mk f2 st2 p2 =>
      dsimp only at stack process qs
      cases stack with
      | nil =>
        cases values with
        | nil => exact .stuck
        | cons v tail =>
          cases tail
          · exact .done _ _
          · exact .stuck
      | @cons c1 c2 rest1 rest2 hc hrest =>
        simp only [FullMachine.returnValues]
        rw [← hc.dst, ← hc.workerDsts]
        cases w : c1.frame.regs.writeMany (c1.workerDsts.getD [c1.dst]) values with
        | none =>
          rw [writeMany_none c2.frame.regs w]
          exact .stuck
        | some u1 =>
          obtain ⟨u2, w2, agree⟩ := hc.regs.writeMany w
          rw [w2]
          refine .next ⟨⟨hc.point, hc.handlers, hc.caught, process, hrest, agree.mono ?_⟩, ?_⟩
          · intro r hr
            by_cases m : r ∈ c1.workerDsts.getD [c1.dst]
            · exact Or.inr m
            · exact Or.inl ⟨hr, m⟩
          · have empty := (qs c1 List.mem_cons_self).1
            intro h m
            simp only [empty] at m
            cases m

theorem Similar.returnCallRel (sim : Similar core A s1 s2) (q : NoReferenceHandlers s1)
    (mode : CallMode) (value : FullVal)
    (adv : mode ≠ .tail → ∀ r, ProgLive core ⟨s1.frame.point.modAtom, s1.frame.point.pc + 1⟩ r →
      r ∉ mode.writes → A r) :
    Lift (StateRel core) (returnCallM s1 mode value) (returnCallM s2 mode value) := by
  have written (dst : Nat) (hw : mode.writes = [dst]) (kept : mode ≠ .tail) :
      StateRel core (s1.advance.withRegs (s1.frame.regs.write dst value))
        (s2.advance.withRegs (s2.frame.regs.write dst value)) := by
    refine Similar.rel ⟨?_, sim.handlers, sim.caught, sim.process, sim.stack, sim.regs.write dst value⟩
      q.1 ?_
    · simp only [State.withRegs, State.advance, State.atPc, sim.point]
    · intro r hr
      by_cases m : r = dst
      · exact Or.inr m
      · exact Or.inl (adv kept r hr (by rw [hw]; simpa using m))
  cases mode with
  | tail => exact sim.returnValuesRel q [value]
  | keep dst => exact .next (written dst rfl (by simp))
  | keepMany dsts =>
    match dsts with
    | [] => exact .stuck
    | [dst] => exact .next (written dst rfl (by simp))
    | _ :: _ :: _ => exact .stuck

theorem Similar.resolvedRel (sim : Similar core A s1 s2) (q : NoReferenceHandlers s1)
    (runtime : Runtime World) (exports : Exports) (ma fa : Nat) (args : List FullVal) (mode : CallMode)
    (adv : mode ≠ .tail → ∀ r, ProgLive core ⟨s1.frame.point.modAtom, s1.frame.point.pc + 1⟩ r →
      r ∉ mode.writes → A r) :
    Lift (StateRel core) (invokeResolved runtime exports s1 ma fa args mode)
      (invokeResolved runtime exports s2 ma fa args mode) := by
  cases exported : exports ma fa args.length with
  | function pc =>
    simp only [invokeResolved, exported]
    exact sim.enterRel q _ args mode adv
  | builtin =>
    simp only [invokeResolved, exported, State.currentModule]
    rw [← sim.point, ← sim.process]
    cases actual : runtime.callBif s1.process s1.frame.point.modAtom ma fa args with
    | mk outcome rest =>
      cases rest with
      | mk next event =>
        apply Lift.prepend
        cases outcome with
        | returned value => exact (sim.withProcess next).returnCallRel q mode value adv
        | raised exc => exact (sim.withProcess next).raiseRel q exc
  | undefined =>
    simp only [invokeResolved, exported]
    exact sim.raiseRel q _

theorem Similar.localFunRel {runtime : Runtime World} (sim : Similar core A s1 s2) (q : NoReferenceHandlers s1)
    (funs : FunEntries) (funVal : FullVal) (modAtom id arity : Nat) (captures args : List FullVal)
    (mode : CallMode)
    (adv : mode ≠ .tail → ∀ r, ProgLive core ⟨s1.frame.point.modAtom, s1.frame.point.pc + 1⟩ r →
      r ∉ mode.writes → A r) :
    Lift (StateRel core) (enterLocalFun runtime funs s1 funVal modAtom id arity captures args mode)
      (enterLocalFun runtime funs s2 funVal modAtom id arity captures args mode) := by
  unfold FullMachine.enterLocalFun
  by_cases count : args.length = arity
  · simp only [count, ne_eq, not_true_eq_false, ite_false]
    cases found : funs modAtom id with
    | none => exact sim.raiseRel q _
    | some entry =>
      simp only
      by_cases signature : entry.signature = ⟨arity, captures.length⟩
      · simp only [ite_eq_left signature]
        exact sim.enterRel q _ _ mode adv
      · simp only [ite_eq_right signature]
        exact sim.raiseRel q _
  · simp only [count, ne_eq, not_false_eq_true, ite_true]
    exact sim.raiseRel q _

/-- An external call, `erlang:apply/2,3` unwrapping included: both sides unwrap alike. -/
theorem Similar.invokeRel (sim : Similar core A s1 s2) (q : NoReferenceHandlers s1)
    (runtime : Runtime World) (exports : Exports) (funs : FunEntries) (ma fa : Nat) (args : List FullVal)
    (mode : CallMode)
    (adv : mode ≠ .tail → ∀ r, ProgLive core ⟨s1.frame.point.modAtom, s1.frame.point.pc + 1⟩ r →
      r ∉ mode.writes → A r) :
    Lift (StateRel core) (invokeExport runtime exports funs s1 ma fa args mode)
      (invokeExport runtime exports funs s2 ma fa args mode) := by
  unfold FullMachine.invokeExport
  split
  · cases unwrapApply runtime ma fa args with
    | call m f xs evs cost =>
      dsimp only
      rw [charge_eq, charge_eq, ← sim.process]
      dsimp only
      exact (((sim.withProcess
        { s1.process with reds := (Spec.charge runtime.sliceReds s1.process.reds cost).2 }).resolvedRel
        q runtime exports m f xs mode adv).prepend _).prepend _
    | localFun funVal m id arity captures xs evs cost =>
      dsimp only
      rw [charge_eq, charge_eq, ← sim.process]
      dsimp only
      exact (((sim.withProcess
        { s1.process with reds := (Spec.charge runtime.sliceReds s1.process.reds cost).2 }).localFunRel
        q funs funVal m id arity captures xs mode adv).prepend _).prepend _
    | raise exc evs cost =>
      dsimp only
      rw [charge_eq, charge_eq, ← sim.process]
      dsimp only
      exact (((sim.withProcess
        { s1.process with reds := (Spec.charge runtime.sliceReds s1.process.reds cost).2 }).raiseRel
        q exc).prepend _).prepend _
  · exact sim.resolvedRel q runtime exports ma fa args mode adv

theorem Similar.callLocalRel (sim : Similar core A s1 s2) (q : NoReferenceHandlers s1)
    (runtime : Runtime World) (pc : Nat) (args : List FullVal) (mode : CallMode)
    (adv : mode ≠ .tail → ∀ r, ProgLive core ⟨s1.frame.point.modAtom, s1.frame.point.pc + 1⟩ r →
      r ∉ mode.writes → A r) :
    Lift (StateRel core) (FullMachine.callLocal runtime s1 pc args mode)
      (FullMachine.callLocal runtime s2 pc args mode) := by
  unfold FullMachine.callLocal
  rw [charge_eq, charge_eq, ← sim.process]
  simp only [State.currentModule, ← sim.point]
  exact (Similar.enterRel (sim.withProcess
    { s1.process with reds := (Spec.charge runtime.sliceReds s1.process.reds 1).2 }) q _ args mode adv).prepend _

theorem Similar.callExtRel (sim : Similar core A s1 s2) (q : NoReferenceHandlers s1)
    (runtime : Runtime World) (exports : Exports) (funs : FunEntries) (ma fa : Nat) (args : List FullVal)
    (mode : CallMode)
    (adv : mode ≠ .tail → ∀ r, ProgLive core ⟨s1.frame.point.modAtom, s1.frame.point.pc + 1⟩ r →
      r ∉ mode.writes → A r) :
    Lift (StateRel core) (FullMachine.callExt runtime exports funs s1 ma fa args mode)
      (FullMachine.callExt runtime exports funs s2 ma fa args mode) := by
  unfold FullMachine.callExt
  rw [charge_eq, charge_eq, ← sim.process]
  dsimp only
  exact ((sim.withProcess
    { s1.process with reds := (Spec.charge runtime.sliceReds s1.process.reds 1).2 }).invokeRel
    q runtime exports funs ma fa args mode adv).prepend _

theorem Similar.applyRel (sim : Similar core A s1 s2) (q : NoReferenceHandlers s1)
    (runtime : Runtime World) (exports : Exports) (funs : FunEntries) (modVal funVal : FullVal)
    (args : List FullVal) (mode : CallMode)
    (adv : mode ≠ .tail → ∀ r, ProgLive core ⟨s1.frame.point.modAtom, s1.frame.point.pc + 1⟩ r →
      r ∉ mode.writes → A r) :
    Lift (StateRel core) (FullMachine.apply runtime exports funs s1 modVal funVal args mode)
      (FullMachine.apply runtime exports funs s2 modVal funVal args mode) := by
  unfold FullMachine.apply
  rw [charge_eq, charge_eq, ← sim.process]
  dsimp only
  have sim' := sim.withProcess
    { s1.process with reds := (Spec.charge runtime.sliceReds s1.process.reds 1).2 }
  apply Lift.prepend
  cases modVal <;> try exact sim'.raiseRel q _
  case atom m =>
    cases funVal <;> try exact sim'.raiseRel q _
    case atom n => exact (sim'.invokeRel q runtime exports funs m n args mode adv).prepend _

theorem Similar.callFunRel (sim : Similar core A s1 s2) (q : NoReferenceHandlers s1)
    (runtime : Runtime World) (exports : Exports) (funs : FunEntries) (funVal : FullVal)
    (args : List FullVal) (mode : CallMode)
    (adv : mode ≠ .tail → ∀ r, ProgLive core ⟨s1.frame.point.modAtom, s1.frame.point.pc + 1⟩ r →
      r ∉ mode.writes → A r) :
    Lift (StateRel core) (FullMachine.callFun runtime exports funs s1 funVal args mode)
      (FullMachine.callFun runtime exports funs s2 funVal args mode) := by
  unfold FullMachine.callFun
  rw [charge_eq, charge_eq, ← sim.process]
  dsimp only
  have sim' := sim.withProcess
    { s1.process with reds := (Spec.charge runtime.sliceReds s1.process.reds 1).2 }
  apply Lift.prepend
  cases funVal <;> try exact sim'.raiseRel q _
  case fn handle captures =>
    apply Lift.prepend
    cases handle with
    | legacy _ => exact sim'.raiseRel q _
    | exported modAtom funAtom arity =>
      by_cases arityFits : args.length = arity
      · simp only [ite_eq_left arityFits]
        exact sim'.invokeRel q runtime exports funs modAtom funAtom args mode adv
      · simp only [ite_eq_right arityFits]
        exact sim'.raiseRel q _
    | «local» modAtom id arity =>
      by_cases count : args.length = arity
      · simp only [count, ne_eq, not_true_eq_false, ite_false]
        cases found : funs modAtom id with
        | none => exact sim'.raiseRel q _
        | some entry =>
          simp only
          by_cases signature : entry.signature = ⟨arity, captures.length⟩
          · simp only [ite_eq_left signature]
            exact sim'.enterRel q _ _ mode adv
          · simp only [ite_eq_right signature]
            exact sim'.raiseRel q _
      · simp only [count, ne_eq, not_false_eq_true, ite_true]
        exact sim'.raiseRel q _

theorem bindResults_rel {r1 r2 : RegFile} (h : Agree A r1 r2) (ds : List Nat) (vs : List FullVal) :
    (bindResults r1 ds vs = none ∧ bindResults r2 ds vs = none) ∨
      ∃ u1 u2, bindResults r1 ds vs = some u1 ∧ bindResults r2 ds vs = some u2 ∧
        Agree (fun r => A r ∨ r ∈ ds) u1 u2 := by
  unfold bindResults
  by_cases len : ds.length = vs.length
  · rw [ite_eq_left len, ite_eq_left len]
    refine Or.inr ⟨_, _, rfl, rfl, (h.fold (ds.zip vs)).mono ?_⟩
    intro r hr
    rcases hr with hr | hr
    · exact Or.inl hr
    · refine Or.inr ?_
      rw [List.map_fst_zip (Nat.le_of_eq len)]
      exact hr
  · rw [ite_eq_right len, ite_eq_right len]
    exact Or.inl ⟨rfl, rfl⟩

theorem Similar.primRel (sim : Similar core A s1 s2) (q : NoReferenceHandlers s1)
    (runtime : Runtime World) (pb : PrimBlock)
    (reads : ∀ o ∈ pb.args, o.read s1.frame.regs = o.read s2.frame.regs)
    (adv : ∀ r, ProgLive core ⟨s1.frame.point.modAtom, s1.frame.point.pc + 1⟩ r →
      r ∉ pb.replacements → A r)
    (fail : ∀ t, pb.failBlock = some t → ∀ r, ProgLive core ⟨s1.frame.point.modAtom, t⟩ r → A r) :
    Lift (StateRel core) (execPrim runtime s1 pb) (execPrim runtime s2 pb) := by
  unfold execPrim
  rw [← mapM_read_agree pb.args reads]
  simp only [State.currentModule]
  rw [← sim.point, ← sim.process]
  cases evaluated : pb.args.mapM (Operand.read s1.frame.regs) with
  | none => exact .stuck
  | some args =>
    simp only
    cases outcome : pb.op.eval runtime s1.frame.point.modAtom s1.process args with
    | malformed => exact .stuck
    | values defs process trace =>
      dsimp only
      rcases bindResults_rel sim.regs pb.replacements defs with ⟨n1, n2⟩ | ⟨u1, u2, w1, w2, agree⟩
      · simp only [n1, n2]
        exact .stuck
      · simp only [w1, w2]
        refine .next (Similar.rel ⟨?_, sim.handlers, sim.caught, rfl, sim.stack, agree⟩ q.1 ?_)
        · simp only [State.withRegs, State.advance, State.atPc, sim.point]
        · intro r hr
          by_cases m : r ∈ pb.replacements
          · exact Or.inr m
          · exact Or.inl (adv r hr m)
    | failed exc process trace =>
      apply Lift.prepend
      cases failedAt : pb.failBlock with
      | some t => exact (sim.withProcess process).jumpRel q runtime t (fail t failedAt)
      | none => exact (sim.withProcess process).raiseRel q exc

end Ops

/-! ### Calls -/

section Calls

variable {core : ssa.SsaProgram} {A : Nat → Prop} {s1 s2 : State World}

theorem modeWrites_eq (m : CallMode) : modeWrites m = m.writes := by cases m <;> rfl

theorem call_writes {t : Term} {mode : CallMode} (h : controlCallMode t = some mode) :
    termWrites t = mode.writes := by
  cases t <;> simp only [controlCallMode, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    exact modeWrites_eq _

/-- A call term with related operands. -/
theorem Similar.callRel (sim : Similar core A s1 s2) (q : NoReferenceHandlers s1)
    (runtime : Runtime World) (p : FullSsa.Program) (t : Term) (mode : CallMode)
    (hmode : controlCallMode t = some mode)
    (reads : ∀ o ∈ termReads t, o.read s1.frame.regs = o.read s2.frame.regs)
    (adv : mode ≠ .tail → ∀ r, ProgLive core ⟨s1.frame.point.modAtom, s1.frame.point.pc + 1⟩ r →
      r ∉ mode.writes → A r) :
    Lift (StateRel core) (execTerm runtime p s1 t) (execTerm runtime p s2 t) := by
  cases t <;> simp only [controlCallMode, Option.some.injEq, reduceCtorEq] at hmode <;> subst hmode
  case callDirect target args mode =>
    simp only [execTerm]
    rw [← mapM_read_agree args reads]
    rcases h : args.mapM (Operand.read s1.frame.regs) with _ | vs
    · exact .stuck
    · exact sim.callLocalRel q runtime target vs mode adv
  case callWorker target params args mode =>
    simp only [execTerm]
    rw [← mapM_read_agree args reads]
    rcases h : args.mapM (Operand.read s1.frame.regs) with _ | vs
    · exact .stuck
    · dsimp only
      by_cases acc : CallRep.acceptsAll params vs = true
      · rw [ite_eq_left acc, ite_eq_left acc]
        exact sim.callLocalRel q runtime target vs mode adv
      · rw [ite_eq_right acc, ite_eq_right acc]
        exact .stuck
  case callImport ma fa args mode =>
    simp only [execTerm]
    rw [← mapM_read_agree args reads]
    rcases h : args.mapM (Operand.read s1.frame.regs) with _ | vs
    · exact .stuck
    · exact sim.callExtRel q runtime p.exports p.funs ma fa vs mode adv
  case callClosure fo args mode =>
    simp only [execTerm]
    rw [← reads fo List.mem_cons_self,
      ← mapM_read_agree args (fun o m => reads o (List.mem_cons_of_mem _ m))]
    rcases h1 : fo.read s1.frame.regs with _ | fv <;>
      rcases h2 : args.mapM (Operand.read s1.frame.regs) with _ | vs
    · exact .stuck
    · exact .stuck
    · exact .stuck
    · exact sim.callFunRel q runtime p.exports p.funs fv vs mode adv
  case callApply mo fo args mode =>
    simp only [execTerm]
    rw [← reads mo List.mem_cons_self,
      ← reads fo (List.mem_cons_of_mem _ List.mem_cons_self),
      ← mapM_read_agree args (fun o m => reads o (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)))]
    rcases h1 : mo.read s1.frame.regs with _ | mv <;>
      rcases h2 : fo.read s1.frame.regs with _ | fv <;>
      rcases h3 : args.mapM (Operand.read s1.frame.regs) with _ | vs
    all_goals first
      | exact .stuck
      | exact sim.applyRel q runtime p.exports p.funs mv fv vs mode adv

end Calls

/-! ### Liveness at a code point of a placed function -/

/-- The `lower_rt` transfer functions succeed on every instruction and terminator of `f`. -/
def TransferTotal (f : ssa.SsaFunction) : Prop :=
  ∀ (b : Nat) (blk : ssa.SsaBlock), f.blocks.val[b]? = some blk →
    (∀ ins ∈ blk.instrs.val, (∃ u, lower_rt.instr_uses ins newVals = ok u) ∧
      (∃ d, lower_rt.instr_defs ins newVals = ok d) ∧ ∃ t, lower_rt.instr_side_exit ins = ok t) ∧
    (∃ u, lower_rt.term_uses blk.term newVals = ok u) ∧
    ∃ s, lower_rt.term_succs blk.term newBlocks = ok s

/-- An accepted block walk replays the transfer functions on every instruction and terminator. -/
theorem transfer_total_of_tiled {f : ssa.SsaFunction} {consts : Slice (Option U64)}
    {webs : lower_rt.BsWebs} {lv : lower_rt.Liveness} {sps : Slice BeamcCore.Mach.lower_rt.Safepoint}
    {n : Nat} {pos : Nat → Nat} (nEq : n = f.blocks.val.length)
    (tiled : StackMapCheck.Tiled f consts webs lv sps n pos) : TransferTotal f := by
  intro b blk hb
  have hbL := (List.getElem?_eq_some_iff.mp hb).1
  obtain ⟨bu, buVal, first, _, ⟨rp⟩⟩ := tiled.2 b (by omega)
  have blkEq : rp.blk = blk := by
    have h := rp.atBlock
    rw [buVal, hb] at h
    exact (Option.some.inj h).symm
  refine ⟨?_, ⟨rp.tuses, by rw [← blkEq]; exact rp.tusesRun⟩, ⟨rp.succs, by rw [← blkEq]; exact rp.succsRun⟩⟩
  intro ins hins
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hins
  have jLt : j < blk.instrs.val.length := (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨jj, jjVal, st, st', _, _, ⟨step⟩⟩ := rp.steps j (Nat.zero_le _) (by rw [blkEq]; exact jLt)
  have insEq : step.ins = ins := by
    have h1 := step.atBlock
    rw [buVal, hb] at h1
    have h2 := step.atInstr
    rw [jjVal, show step.blk = blk from (Option.some.inj h1).symm, hj] at h2
    exact (Option.some.inj h2).symm
  subst insEq
  refine ⟨⟨_, step.usesRun⟩, ⟨_, step.defsRun⟩, ?_⟩
  rcases step.sideLive with ⟨h, _⟩ | ⟨t, sl, h, _⟩
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩

/-- A function the `verify_lower_rt` checker accepts satisfies `TransferTotal`. -/
theorem transfer_total_of_verify {f : ssa.SsaFunction} {lv : lower_rt.Liveness}
    {webs : lower_rt.BsWebs} {sps : Slice BeamcCore.Mach.lower_rt.Safepoint}
    (run : lower_rt.stackmap_check.verify_lower_rt f lv webs sps = ok (.Ok ())) :
    TransferTotal f := by
  unfold lower_rt.stackmap_check.verify_lower_rt at run
  simp only [lift, bind_ok] at run
  split at run
  · obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
  rename_i notBig
  have small : f.blocks.val.length < 2 ^ 32 - 1 := by
    have : ¬ (alloc.vec.Vec.len f.blocks ≥ UScalar.cast .Usize core.num.U32.MAX) := notBig
    have c : (UScalar.cast .Usize core.num.U32.MAX).val = 2 ^ 32 - 1 := by
      rw [BeamcProofs.Ssa.cast_usize]; rfl
    scalar_tac
  obtain ⟨smallOk, smallRun, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  split at run
  swap
  · obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
  rename_i smallT
  subst smallT
  obtain ⟨shapeOk, shape, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  split at run
  swap
  · obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
  rename_i shapeT
  subst shapeT
  split at run
  · obtain ⟨s1, read1, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    split at run
    · obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
    obtain ⟨consts, constsRun, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    obtain ⟨mark, markRun, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    obtain ⟨⟨cursor, ok1⟩, loopRun, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    change (if ok1 = true then _ else _) = ok (core.result.Result.Ok ()) at run
    split at run
    swap
    · obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
    rename_i ok1T
    subst ok1T
    have nbEq : (alloc.vec.Vec.len f.blocks).val = f.blocks.val.length := by simp
    obtain ⟨pos, tiled, _⟩ := StackMapCheck.blocks_loop_spec nbEq (by omega)
      (StackMapCheck.fresh_zero markRun) loopRun
    exact transfer_total_of_tiled nbEq tiled
  · rename_i noBlocks
    have nb0 : f.blocks.val.length = 0 := by
      have : ¬ (alloc.vec.Vec.len f.blocks > 0#usize) := noBlocks
      scalar_tac
    intro b blk hb
    have := (List.getElem?_eq_some_iff.mp hb).1
    omega

section Glue

variable {core : ssa.SsaProgram} {external : Exports} {code : FullSsa.Program}

theorem point_eq {p : FullMachine.Point} {m pc : Nat} (h1 : p.modAtom = m) (h2 : p.pc = pc) :
    p = ⟨m, pc⟩ := by
  cases p
  cases h1
  cases h2
  rfl

theorem mem_ids {x : ssa.ValId} {vs : List ssa.ValId} (h : x ∈ vs) : x.val ∈ ids vs := by
  unfold ids
  simp only [List.mem_toFinset, List.mem_map]
  exact ⟨x, h, rfl⟩

theorem not_mem_ids_of_slot {e : List ssa.ValId} {x : ssa.ValId} {defs : List ssa.ValId}
    (h : slot e x ∉ defs.map (slot e)) : x.val ∉ ids defs := by
  unfold ids
  simp only [List.mem_toFinset, List.mem_map, not_exists, not_and]
  intro y hy hyx
  have same : y = x := UScalar.eq_of_val_eq hyx
  subst same
  exact h (List.mem_map_of_mem hy)

theorem prog_live_of {f : ssa.SsaFunction} {base b k : Nat} {blk e : ssa.SsaBlock}
    (fAt : ModuleFunctionAt core f base) (head : f.blocks.val.head? = some e)
    (hb : f.blocks.val[b]? = some blk) (hk : k ≤ blk.instrs.val.length) {x : ssa.ValId}
    (lx : LiveAt f b k x.val) :
    ProgLive core ⟨f.mod_atom.val, blockPc f base b + k⟩ (slot e.params.val x) :=
  ⟨f, base, fAt, rfl, e.params.val, by rw [head]; rfl, b, blk, k, hb, hk, rfl, x, lx, rfl⟩

/-- A code point names one position of one placed function, so the registers live there are
those of that position. -/
theorem prog_live_site (run : BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) core external = some code)
    {f : ssa.SsaFunction} {base b k : Nat} {blk e : ssa.SsaBlock}
    (fAt : ModuleFunctionAt core f base) (head : f.blocks.val.head? = some e)
    (hb : f.blocks.val[b]? = some blk) (hk : k ≤ blk.instrs.val.length) {r : Nat}
    (live : ProgLive core ⟨f.mod_atom.val, blockPc f base b + k⟩ r) :
    ∃ x : ssa.ValId, LiveAt f b k x.val ∧ r = slot e.params.val x := by
  obtain ⟨g, bg, gAt, gMod, entry, gHead, b', blk', k', hb', hk', pcEq, x, lx, rx⟩ := live
  have gMod' : f.mod_atom.val = g.mod_atom.val := gMod
  have pcEq' : blockPc f base b + k = blockPc g bg b' + k' := pcEq
  have fAt' : (f, base) ∈ moduleLayout core f.mod_atom.val := fAt
  have gAt' : (g, bg) ∈ moduleLayout core f.mod_atom.val := by rw [gMod']; exact gAt
  obtain ⟨hbL, hbE⟩ := List.getElem?_eq_some_iff.mp hb
  obtain ⟨hbL', hbE'⟩ := List.getElem?_eq_some_iff.mp hb'
  have fEnd := BeamcProofs.Opt.FullPassSound.Gvn.blockPc_gap' f base (row := b)
    (row' := f.blocks.val.length) hbL (Nat.le_refl _)
  have gEnd := BeamcProofs.Opt.FullPassSound.Gvn.blockPc_gap' g bg (row := b')
    (row' := g.blocks.val.length) hbL' (Nat.le_refl _)
  rw [hbE] at fEnd
  rw [hbE'] at gEnd
  have fStart := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc_eq_add_zero_local f base b
  have gStart := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc_eq_add_zero_local g bg b'
  have same : g = f ∧ bg = base := by
    by_cases order : bg ≤ base
    · exact BeamcProofs.Opt.FullPassSound.Gvn.placeFunctions_owner gAt' fAt'
        (BeamcProofs.Opt.FullPassSound.Gvn.layout_nonempty run fAt') order (by omega)
    · obtain ⟨h1, h2⟩ := BeamcProofs.Opt.FullPassSound.Gvn.placeFunctions_owner fAt' gAt'
        (BeamcProofs.Opt.FullPassSound.Gvn.layout_nonempty run gAt') (by omega) (by omega)
      exact ⟨h1.symm, h2.symm⟩
  obtain ⟨hg, hbg⟩ := same
  subst g
  subst bg
  have hkk : k ≤ (f.blocks.val[b]'hbL).instrs.val.length := by rw [hbE]; exact hk
  have hkk' : k' ≤ (f.blocks.val[b']'hbL').instrs.val.length := by rw [hbE']; exact hk'
  obtain ⟨hrow, hcol⟩ := BeamcProofs.Opt.FullPassSound.Gvn.position_eq f base hbL hbL' hkk hkk' pcEq'
  subst b'
  subst k'
  simp only [head, Option.map_some, Option.some.injEq] at gHead
  subst entry
  exact ⟨x, lx, rx⟩

theorem read_live {f : ssa.SsaFunction} {base b k : Nat} {blk e : ssa.SsaBlock}
    (fAt : ModuleFunctionAt core f base) (head : f.blocks.val.head? = some e)
    (hb : f.blocks.val[b]? = some blk) (hk : k ≤ blk.instrs.val.length)
    {uses : List ssa.ValId} (live : ∀ x ∈ uses, LiveAt f b k x.val)
    {r1 r2 : RegFile} (agree : Agree (ProgLive core ⟨f.mod_atom.val, blockPc f base b + k⟩) r1 r2)
    {o : Operand} (ro : ReadOf e.params.val uses o) : o.read r1 = o.read r2 := by
  rcases ro with ⟨x, hx, rfl⟩ | ⟨c, rfl⟩ | rfl
  · simp only [operand, Operand.read]
    exact agree _ (prog_live_of fAt head hb hk (live x hx))
  · rfl
  · rfl

/-- One instruction of a placed function. -/
theorem instr_step (run : BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) core external = some code)
    (runtime : Runtime World) {s1 s2 : State World}
    (sim : Similar core (ProgLive core s1.frame.point) s1 s2) (q : NoReferenceHandlers s1)
    {f : ssa.SsaFunction} {base row column : Nat} {block : ssa.SsaBlock} {source : ssa.SsaInstr}
    {blk : Block} {e : ssa.SsaBlock} {link : BeamcProofs.Opt.Extracted.CoreToFullSsa.Link}
    (fAt : ModuleFunctionAt core f base) (head : f.blocks.val.head? = some e)
    (hrow : f.blocks.val[row]? = some block) (hcol : block.instrs.val[column]? = some source)
    (here : s1.frame.point = ⟨f.mod_atom.val, blockPc f base row + column⟩)
    (lowered : BeamcProofs.Opt.Extracted.CoreToFullSsa.instr f base e.params.val source link = some blk)
    (tot : TransferTotal f) :
    Lift (StateRel core) (exec runtime code s1 blk) (exec runtime code s2 blk) := by
  obtain ⟨hcolL, _⟩ := List.getElem?_eq_some_iff.mp hcol
  obtain ⟨insTot, _⟩ := tot row block hrow
  obtain ⟨⟨uses, usesRun⟩, ⟨defs, defsRun⟩, ⟨side, sideRun⟩⟩ := insTot source (List.mem_of_getElem? hcol)
  have readOk := instr_uses_faithful f base e.params.val link source blk uses lowered usesRun
  have writesEq := instr_defs_faithful f base e.params.val link source blk defs lowered defsRun
  have sideOk := instr_side_exit_faithful f base e.params.val link source blk side lowered sideRun
  have agree : Agree (ProgLive core ⟨f.mod_atom.val, blockPc f base row + column⟩)
      s1.frame.regs s2.frame.regs := by
    rw [← here]
    exact sim.regs
  have live : ∀ x ∈ uses.val, LiveAt f row column x.val :=
    fun x hx => LiveAt.use hrow hcol usesRun (mem_ids hx)
  have readsAgree : ∀ o ∈ reads blk, o.read s1.frame.regs = o.read s2.frame.regs :=
    fun o ho => read_live fAt head hrow (Nat.le_of_lt hcolL) live agree (readOk o ho)
  -- Fall-through: live after the instruction and not written ⇒ live before it.
  have fall : ∀ r, ProgLive core ⟨s1.frame.point.modAtom, s1.frame.point.pc + 1⟩ r →
      r ∉ writes blk → ProgLive core s1.frame.point r := by
    intro r hr hn
    rw [here] at hr ⊢
    have hr' : ProgLive core ⟨f.mod_atom.val, blockPc f base row + (column + 1)⟩ r := by
      simpa only [Nat.add_assoc] using hr
    obtain ⟨x, lx, rfl⟩ := prog_live_site run fAt head hrow (Nat.succ_le_of_lt hcolL) hr'
    have nd : x.val ∉ ids defs.val := not_mem_ids_of_slot (by rw [← writesEq]; exact hn)
    exact prog_live_of fAt head hrow (Nat.le_of_lt hcolL) (LiveAt.fall hrow hcol defsRun nd lx)
  -- Failure edge: no result is written (`LiveAt.side` keeps the definitions).
  have failLive : ∀ t, failTarget blk = some t → ∀ r, ProgLive core ⟨s1.frame.point.modAtom, t⟩ r →
      ProgLive core s1.frame.point r := by
    intro t ht r hr
    obtain ⟨tgt, params⟩ := sideOk
    rw [tgt] at ht
    cases side with
    | none => cases ht
    | some tb =>
      have tEq : blockPc f base tb.val = t := Option.some.inj ht
      subst tEq
      obtain ⟨tblk, htb, hparams⟩ := params tb rfl
      rw [here] at hr ⊢
      have hr' : ProgLive core ⟨f.mod_atom.val, blockPc f base tb.val + 0⟩ r := by
        simpa only [Nat.add_zero] using hr
      obtain ⟨x, lx, rfl⟩ := prog_live_site run fAt head htb (Nat.zero_le _) hr'
      have np : x.val ∉ ids tblk.params.val := by
        rw [hparams]
        simp [ids]
      exact prog_live_of fAt head hrow (Nat.le_of_lt hcolL) (LiveAt.side hrow hcol sideRun htb lx np)
  cases blk with
  | ext body => exact absurd lowered BeamcProofs.Opt.Extracted.CoreToFullSsa.instr_not_ext
  | prim pb =>
    exact sim.primRel q runtime pb (fun o ho => readsAgree o ho) (fun r hr hn => fall r hr hn)
      (fun t ht => failLive t ht)
  | control ct =>
    have info := (BeamcProofs.Opt.Extracted.CoreToFullSsa.instr_control_info lowered).2
    have callCase : ∀ mode, controlCallMode ct = some mode → mode ≠ .tail →
        Lift (StateRel core) (execTerm runtime code s1 ct) (execTerm runtime code s2 ct) := by
      intro mode hmode kept
      refine sim.callRel q runtime code ct mode hmode (fun o ho => readsAgree o ho) ?_
      intro _ r hr hn
      refine fall r hr ?_
      show r ∉ termWrites ct
      rw [call_writes hmode]
      exact hn
    rcases info with ⟨cost, rfl, _⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
      ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
    · show Lift (StateRel core) (execTerm runtime code s1 (.checkReductions cost))
        (execTerm runtime code s2 (.checkReductions cost))
      simp only [execTerm]
      rw [charge_eq, charge_eq, ← sim.process]
      dsimp only
      exact .next ((sim.withProcess
        { s1.process with reds := (Spec.charge runtime.sliceReds s1.process.reds cost).2 }).advanceRel q
          (fun r hr => fall r hr (by simp [writes, termWrites])))
    all_goals exact callCase _ rfl (by simp)

/-- The terminator of a placed block. -/
theorem term_step (run : BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) core external = some code)
    (runtime : Runtime World) {s1 s2 : State World}
    (sim : Similar core (ProgLive core s1.frame.point) s1 s2) (q : NoReferenceHandlers s1)
    {f : ssa.SsaFunction} {base row : Nat} {block : ssa.SsaBlock} {t : Term}
    {e : ssa.SsaBlock} {link : BeamcProofs.Opt.Extracted.CoreToFullSsa.Link}
    (fAt : ModuleFunctionAt core f base) (head : f.blocks.val.head? = some e)
    (hrow : f.blocks.val[row]? = some block)
    (here : s1.frame.point = ⟨f.mod_atom.val, blockPc f base row + block.instrs.val.length⟩)
    (lowered : BeamcProofs.Opt.Extracted.CoreToFullSsa.term f base e.params.val (fun _ => none)
      block.term link = some t)
    (tot : TransferTotal f) :
    Lift (StateRel core) (execTerm runtime code s1 t) (execTerm runtime code s2 t) := by
  obtain ⟨_, ⟨tuses, tusesRun⟩, ⟨succs, succsRun⟩⟩ := tot row block hrow
  have readOk := term_uses_faithful f base e.params.val (fun _ => none) link block.term t tuses
    lowered tusesRun
  have succOk := term_succs_faithful f base e.params.val (fun _ => none) link block.term t succs
    lowered succsRun
  have agree : Agree (ProgLive core ⟨f.mod_atom.val, blockPc f base row + block.instrs.val.length⟩)
      s1.frame.regs s2.frame.regs := by
    rw [← here]
    exact sim.regs
  have live : ∀ x ∈ tuses.val, LiveAt f row block.instrs.val.length x.val :=
    fun x hx => LiveAt.term hrow tusesRun (mem_ids hx)
  have readsAgree : ∀ o ∈ termReads t, o.read s1.frame.regs = o.read s2.frame.regs :=
    fun o ho => read_live fAt head hrow (Nat.le_refl _) live agree (readOk o ho)
  -- An in-function edge writes exactly its target's parameters.
  have edgeLive : ∀ ed ∈ termEdges t, ∀ r, ProgLive core ⟨s1.frame.point.modAtom, ed.target⟩ r →
      r ∉ ed.arguments.map Prod.fst → ProgLive core s1.frame.point r := by
    intro ed hed r hr hn
    obtain ⟨sb, hsb, sblk, hsblk, htarget, hargs⟩ := succOk.1 ed hed
    rw [here] at hr ⊢
    have hr' : ProgLive core ⟨f.mod_atom.val, blockPc f base sb.val + 0⟩ r := by
      rw [Nat.add_zero, ← htarget]
      simpa only using hr
    obtain ⟨x, lx, rfl⟩ := prog_live_site run fAt head hsblk (Nat.zero_le _) hr'
    have np : x.val ∉ ids sblk.params.val := not_mem_ids_of_slot (by rw [← hargs]; exact hn)
    exact prog_live_of fAt head hrow (Nat.le_refl _) (LiveAt.succ hrow succsRun hsb hsblk lx np)
  rcases BeamcProofs.Opt.Extracted.CoreToFullSsa.term_shape_of_some lowered with
    ⟨vs, rfl⟩ | ⟨v, rfl⟩ | ⟨c, y, n, rfl, _, _⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
    ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · simp only [execTerm]
    rw [← mapM_read_agree vs readsAgree]
    rcases h : vs.mapM (Operand.read s1.frame.regs) with _ | values
    · exact .stuck
    · exact sim.returnValuesRel q values
  · simp only [execTerm]
    rw [← readsAgree v List.mem_cons_self]
    rcases h : v.read s1.frame.regs with _ | value
    · exact .stuck
    · exact sim.returnValuesRel q [value]
  · simp only [execTerm]
    rw [← readsAgree c List.mem_cons_self]
    have edgeReads : ∀ ed ∈ [y, n], ∀ p ∈ ed.arguments, p.2.read s1.frame.regs = p.2.read s2.frame.regs := by
      intro ed hed p hp
      apply readsAgree
      simp only [termReads, List.mem_cons, List.mem_append, List.mem_map]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hed
      rcases hed with rfl | rfl
      · exact Or.inr (Or.inl ⟨p, hp, rfl⟩)
      · exact Or.inr (Or.inr ⟨p, hp, rfl⟩)
    rcases h : c.read s1.frame.regs with _ | cv
    · exact .stuck
    · cases cv
      all_goals try exact .stuck
      rename_i value
      cases value
      · exact sim.edgeRel q runtime n (edgeReads n (by simp))
          (edgeLive n (by simp [termEdges]))
      · exact sim.edgeRel q runtime y (edgeReads y (by simp))
          (edgeLive y (by simp [termEdges]))
  all_goals exact sim.callRel q runtime code _ .tail rfl readsAgree (fun h => absurd rfl h)

/-! ### `LiveStepSound` -/

/-- **`LiveStepSound`.** A reachable state of the translated program and any state related to it
take related steps. The statement carries no handler premise: the current proof derives the
empty handler stacks from reachability (`reachable_quiet`); after D1 only the proof changes. -/
theorem live_step (run : BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) core external = some code)
    (total : ∀ f ∈ core.functions.val, TransferTotal f) (runtime : Runtime World)
    {s1 s2 : State World} (rel : StateRel core s1 s2) (reached : ProgramReachable runtime code s1) :
    StepRel core (FullSsa.step runtime code s1) (FullSsa.step runtime code s2) := by
  have q := reachable_quiet run reached
  have sim := rel.sim
  unfold FullSsa.step
  simp only [State.currentModule]
  rw [← sim.point]
  cases hread : (code.blocks s1.frame.point.modAtom)[s1.frame.point.pc]? with
  | none => exact .stuck
  | some blk =>
    obtain ⟨f, base, rc, fMem, fMod, fAt, resolve, link, baseLe, compiled⟩ :=
      BeamcProofs.Opt.FullPassSound.Gvn.linked_reference_pc_origin run hread
    have size : s1.frame.point.pc - base < rc.compiled.size :=
      (Array.getElem?_eq_some_iff.mp compiled).1
    have inside : rc.cfg.contains s1.frame.point.pc := by
      change base ≤ s1.frame.point.pc ∧ s1.frame.point.pc < base + rc.compiled.size
      omega
    obtain ⟨actual, read', loc⟩ := rc.instruction_location inside
    have same : actual = blk := by
      rw [fMod, hread] at read'
      exact (Option.some.inj read').symm
    subst actual
    have fAt' : ModuleFunctionAt core f base := by
      show (f, base) ∈ moduleLayout core f.mod_atom.val
      rw [fMod]
      exact fAt
    have head := rc.entryRead
    show Lift (StateRel core) (exec runtime code s1 blk) (exec runtime code s2 blk)
    cases loc with
    | instruction row column block source _ hrow hcol hpc lowered =>
      exact instr_step run runtime sim q fAt' head hrow hcol (point_eq fMod.symm hpc) lowered
        (total f fMem)
    | terminator row block term hrow hpc lowered =>
      rw [resolve] at lowered
      exact term_step run runtime sim q fAt' head hrow (point_eq fMod.symm hpc) lowered
        (total f fMem)

/-- `live_step` for a lowered program every function of which the `verify_lower_rt` checker
accepted (what `lower_rt` runs on each function). -/
theorem live_step_of_verify
    (run : BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) core external = some code)
    (checked : ∀ f ∈ core.functions.val, ∃ (lv : lower_rt.Liveness) (webs : lower_rt.BsWebs)
      (sps : Slice BeamcCore.Mach.lower_rt.Safepoint),
      lower_rt.stackmap_check.verify_lower_rt f lv webs sps = ok (.Ok ()))
    (runtime : Runtime World) {s1 s2 : State World} (rel : StateRel core s1 s2)
    (reached : ProgramReachable runtime code s1) :
    StepRel core (FullSsa.step runtime code s1) (FullSsa.step runtime code s2) :=
  live_step run (fun f m => by
    obtain ⟨_, _, _, h⟩ := checked f m
    exact transfer_total_of_verify h) runtime rel reached

/-- `LiveStepSound` as a simulation without stutter: a run that keeps only the live registers
(target) is matched step for step by a reachable run of the translated program (source). -/
def liveSimulation (run : BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) core external = some code)
    (total : ∀ f ∈ core.functions.val, TransferTotal f) (runtime : Runtime World) :
    StutteringSimulation (FullSsa.step runtime code) (FullSsa.step runtime code) where
  related t s := StateRel core s t ∧ ProgramReachable runtime code s
  rank _ _ := 0
  continuing := by
    intro t s related output t' executed
    have step := live_step run total runtime related.1 related.2
    rw [executed] at step
    generalize hs : FullSsa.step runtime code s = result at step
    cases step with
    | next h => exact ⟨1, output ++ [], _, .cons hs (.nil _), ⟨h, .next related.2 hs⟩, by simp, by omega⟩
  finished := by
    intro t s related output final executed
    have step := live_step run total runtime related.1 related.2
    rw [executed] at step
    generalize hs : FullSsa.step runtime code s = result at step
    cases step with
    | done => exact ⟨0, [], output, s, .nil s, hs, by simp⟩
  suspended := by
    intro t s related output t' executed
    have step := live_step run total runtime related.1 related.2
    rw [executed] at step
    generalize hs : FullSsa.step runtime code s = result at step
    cases step with
    | blocked h => exact ⟨0, [], output, s, _, .nil s, hs, ⟨h, .blocked related.2 hs⟩, by simp⟩

/-- `liveSimulation` under scheduler resumption (`Top.resumeStep`). -/
def liveSimulationResumed
    (run : BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) core external = some code)
    (total : ∀ f ∈ core.functions.val, TransferTotal f) (runtime : Runtime World) :
    StutteringSimulation (BeamcProofs.Top.resumeStep (FullSsa.step runtime code))
      (BeamcProofs.Top.resumeStep (FullSsa.step runtime code)) :=
  (liveSimulation run total runtime).resume

/-- A target state that gets stuck is matched by a source that gets stuck at once. -/
theorem live_stuck_matches
    (run : BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) core external = some code)
    (total : ∀ f ∈ core.functions.val, TransferTotal f) (runtime : Runtime World)
    {t s : State World} (related : (liveSimulation run total runtime).related t s)
    (stuck : FullSsa.step runtime code t = .stuck) :
    ∃ n trace s', Segment (BeamcProofs.Top.resumeStep (FullSsa.step runtime code)) s n trace s' ∧
      FullSsa.step runtime code s' = .stuck := by
  have step := live_step run total runtime related.1 related.2
  rw [stuck] at step
  generalize hs : FullSsa.step runtime code s = result at step
  cases step with
  | stuck => exact ⟨0, [], s, .nil s, hs⟩

/-- **`LiveStepSound` as a hop** (`ResumableHop`, rule R9): from a reachable source state and
any target state related to it (for example the source with its dead registers erased,
`StateRel.eraseDead`), the target refines the source resumably. -/
def liveHop (run : BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) core external = some code)
    (total : ∀ f ∈ core.functions.val, TransferTotal f) (runtime : Runtime World)
    {sourceStart targetStart : State World} (reached : ProgramReachable runtime code sourceStart)
    (rel : StateRel core sourceStart targetStart) :
    BeamcProofs.Top.ResumableHop (FullSsa.step runtime code) (FullSsa.step runtime code)
      targetStart sourceStart :=
  .ofStuttering (liveSimulation run total runtime) ⟨rel, reached⟩
    (fun related stuck => live_stuck_matches run total runtime related stuck)

/-- The hop from a valid exported entry: both runs start at the same initial state. -/
def liveHopEntry (run : BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) core external = some code)
    (total : ∀ f ∈ core.functions.val, TransferTotal f) (runtime : Runtime World)
    (call : BeamcProofs.Opt.FullPassSound.ExportedCall) (process : Process World)
    (point : FullMachine.Point) (valid : call.ValidFor code) (entry : call.entry code = some point) :
    BeamcProofs.Top.ResumableHop (FullSsa.step runtime code) (FullSsa.step runtime code)
      (State.initial point process call.args) (State.initial point process call.args) :=
  liveHop run total runtime (.entry call process point valid entry) (StateRel.refl core _)

end Glue

end BeamcProofs.Sim.SsaToMach.StackMapCheck.LiveStep
