import BeamcProofs.Sim.BeamToSsa.LiftReachableUnwind

namespace BeamcProofs.Sim.BeamToSsa.LiftReachableFrames

open BeamcCore.Opt Spec FullMachine LiftMixed
open BeamcProofs.Opt.Extracted.ProgramSimulation

/-- Use the exceptional slot map only for the pairs of landing PCs it
covers. Ordinary continuations keep their original layout. -/
def withLandingSlots (normal : Relocation) (landing : Point → Point → Prop) [DecidableRel landing]
    (slots : Point → Point → Nat → Option Nat)
    (injective : ∀ s t i j k, slots s t i = some k → slots s t j = some k → i = j) : Relocation where
  points := normal.points
  slots s t := if landing s t then slots s t else normal.slots s t
  injective s t i j k left right := by
    by_cases atLanding : landing s t
    · exact injective s t i j k (by simpa only [atLanding, ite_true] using left)
        (by simpa only [atLanding, ite_true] using right)
    · exact normal.injective s t i j k (by simpa only [atLanding, ite_false] using left)
        (by simpa only [atLanding, ite_false] using right)

/-- A layout can keep unchanged register numbers just on its live set. -/
def retainedSlots (live : Nat → Prop) [DecidablePred live] (i : Nat) : Option Nat :=
  if live i then some i else none

theorem retainedSlots_injective {live : Nat → Prop} [DecidablePred live] {i j k : Nat}
    (left : retainedSlots live i = some k) (right : retainedSlots live j = some k) : i = j := by
  unfold retainedSlots at left right
  split at left <;> split at right <;> first | contradiction |
    exact (Option.some.inj left).trans (Option.some.inj right).symm

theorem retainedSlots_registers {live : Nat → Prop} [DecidablePred live] {source target : RegFile}
    (unchanged : ∀ i, live i → source i = target i) : Registers (retainedSlots live) source target := by
  intro i j kept
  unfold retainedSlots at kept
  split at kept
  · obtain rfl := Option.some.inj kept
    exact unchanged _ (by assumption)
  · cases kept

/-- A saved local handler follows the same linked point map as the code
that will receive its exception. Its slot and BEAM handler kind are stable. -/
structure HandlerRelocation (layout : Relocation) (old new : Frame) (left right : Handler) : Prop where
  landing : layout.points ⟨old.point.modAtom, left.target⟩ ⟨new.point.modAtom, right.target⟩
  regs : Registers (layout.slots ⟨old.point.modAtom, left.target⟩ ⟨new.point.modAtom, right.target⟩)
    old.regs new.regs
  slot : left.slot = right.slot
  kind : left.kind = right.kind

/-- A verified optimizer continuation uses its normal-return correspondence
after clearing the registered call handler, and relocates the actual saved
handler separately. The return correspondence includes the result slots. -/
structure SavedContinuationRelocation (layout : Relocation) (before after : LiftSsaExt.Program)
    (old new : Continuation) : Prop where
  resume : ContinuationAgreement layout (before.returnCaller old) (after.returnCaller new)
  handlers : List.Forall₂ (HandlerRelocation layout old.frame new.frame)
    old.frame.handlers new.frame.handlers

/-- At an exceptional successor the live slots belong to the landing PCs.
They can differ from the slots at the normal continuation. -/
structure LandingAcross (layout : Relocation) (before after : Frame) : Prop where
  location : layout.points before.point after.point
  registers : Registers (layout.slots before.point after.point) before.regs after.regs

theorem LandingAcross.read {layout : Relocation} {before after : Frame}
    (landing : LandingAcross layout before after) {i j : Nat}
    (retained : layout.slots before.point after.point i = some j) :
    before.regs i = after.regs j :=
  landing.registers i j retained

theorem LandingAcross.read_through {first second : Relocation} {before middle after : Frame}
    (left : LandingAcross first before middle) (right : LandingAcross second middle after)
    {i j k : Nat} (kept : first.slots before.point middle.point i = some j)
    (keptAgain : second.slots middle.point after.point j = some k) : before.regs i = after.regs k :=
  (left.read kept).trans (right.read keptAgain)

/-- Appending a phase composes its partial slot map at the actual landing
points. Layouts are recorded newest first so an extension names the last
executed pass at the head of the list. -/
inductive LandingChain (origin : Frame) : List Relocation → (Nat → Option Nat) → Frame → Prop where
  | original : LandingChain origin [] some origin
  | relocated (prior : LandingChain origin layouts slots before) (step : LandingAcross layout before after) :
      LandingChain origin (layout :: layouts) (fun i => (slots i).bind (layout.slots before.point after.point)) after

theorem LandingChain.registers {origin target : Frame} {layouts : List Relocation} {slots : Nat → Option Nat}
    (chain : LandingChain origin layouts slots target) : Registers slots origin.regs target.regs := by
  induction chain with
  | original =>
    intro i j mapped
    obtain rfl := Option.some.inj mapped
    rfl
  | relocated _ step ih =>
    intro i j mapped
    obtain ⟨middle, kept, moved⟩ := Option.bind_eq_some_iff.mp mapped
    exact (ih _ _ kept).trans (step.read moved)

theorem LandingChain.injective {origin target : Frame} {layouts : List Relocation} {slots : Nat → Option Nat}
    (chain : LandingChain origin layouts slots target) {i j k : Nat}
    (first : slots i = some k) (second : slots j = some k) : i = j := by
  induction chain generalizing i j k with
  | original => exact (Option.some.inj first).trans (Option.some.inj second).symm
  | @relocated priorLayouts beforeSlots before layout after _ step ih =>
    obtain ⟨left, keptLeft, movedLeft⟩ := Option.bind_eq_some_iff.mp first
    obtain ⟨right, keptRight, movedRight⟩ := Option.bind_eq_some_iff.mp second
    have equal := layout.injective before.point after.point left right k movedLeft movedRight
    subst right
    exact ih keptLeft keptRight

/-- Every requested saved slot is read in order from the final landing. -/
theorem LandingChain.reads {origin target : Frame} {layouts : List Relocation} {slots : Nat → Option Nat}
    (chain : LandingChain origin layouts slots target) {old new : List Nat}
    (retained : List.Forall₂ (fun i j => slots i = some j) old new) :
    old.map origin.regs = new.map target.regs := by
  induction retained with
  | nil => rfl
  | cons mapped _ ih => simp only [List.map_cons, chain.registers _ _ mapped, ih]

/-- A list of slots retained by both phases is retained by their partial map
composition in the same order. -/
theorem compose_landing_slots {first second : Nat → Option Nat} {old middle new : List Nat}
    (kept : List.Forall₂ (fun i j => first i = some j) old middle)
    (moved : List.Forall₂ (fun j k => second j = some k) middle new) :
    List.Forall₂ (fun i k => (first i).bind second = some k) old new := by
  induction kept generalizing new with
  | nil => cases moved; exact .nil
  | cons head _ ih =>
    cases moved with
    | cons step tail => exact .cons (by rw [head, Option.bind_some, step]) (ih tail)

theorem SavedContinuationRelocation.landing {layout : Relocation} {before after : LiftSsaExt.Program}
    {old new : Continuation} (reloc : SavedContinuationRelocation layout before after old new)
    {left right : Handler} (leftHandlers : old.frame.handlers = [left])
    (rightHandlers : new.frame.handlers = [right]) (exc : Exception) :
    LandingAcross layout (LiftSsaExt.handlerLanding old.frame left [] exc)
      (LiftSsaExt.handlerLanding new.frame right [] exc) := by
  have handlers := reloc.handlers
  rw [leftHandlers, rightHandlers] at handlers
  cases handlers with
  | cons head _ => exact ⟨head.landing, head.regs⟩

/-- Fetching each protected call certifies that a normal return clears its
handler. The exceptional path uses the corresponding linked landing point. -/
theorem SavedContinuationRelocation.of_protected {layout : Relocation} {before after : LiftSsaExt.Program}
    {s t : State World} {leftCall rightCall : FullSsa.Term} {leftEdge rightEdge : LiftSsaExt.ExceptionTarget}
    {leftDst rightDst : Nat} {leftDsts rightDsts : Option (List Nat)}
    (left : before.fetch s.frame.point = some (.caughtCall leftCall leftEdge))
    (right : after.fetch t.frame.point = some (.caughtCall rightCall rightEdge))
    (leftClear : s.frame.handlers = []) (rightClear : t.frame.handlers = [])
    (resume : ContinuationAgreement layout ⟨s.advance.frame, leftDst, leftDsts, none⟩
      ⟨t.advance.frame, rightDst, rightDsts, none⟩)
    (landing : HandlerRelocation layout s.advance.frame t.advance.frame
      leftEdge.handler rightEdge.handler) :
    SavedContinuationRelocation layout before after (LiftSsaExt.protectedContinuation s leftEdge leftDst leftDsts)
      (LiftSsaExt.protectedContinuation t rightEdge rightDst rightDsts) := by
  refine ⟨?_, .cons ⟨landing.landing, landing.regs, landing.slot, landing.kind⟩ .nil⟩
  rw [LiftSsaExt.returnCaller_protected before s _ _ left leftClear,
    LiftSsaExt.returnCaller_protected after t _ _ right rightClear]
  exact resume

theorem SavedContinuationRelocation.of_unprotected {layout : Relocation} {before after : LiftSsaExt.Program}
    {old new : Continuation} (relocation : ContinuationAgreement layout old new) :
    SavedContinuationRelocation layout before after old new := by
  have left := relocation.frame.sourceHandlers
  have right := relocation.frame.targetHandlers
  refine ⟨?_, ?_⟩
  · rw [before.returnCaller_clear old left, after.returnCaller_clear new right]
    exact relocation
  · rw [left, right]
    exact .nil

theorem SavedContinuationRelocation.protection {layout : Relocation} {before after : LiftSsaExt.Program}
    {source old new : Continuation} (moved : SavedContinuationRelocation layout before after old new)
    (protection : SavedCallProtection source old) : SavedCallProtection source new := by
  cases protection with
  | unprotected sourceClear oldClear sourcePlain _ =>
    have handlers := moved.handlers
    rw [oldClear] at handlers
    have newPlain : new.callHandler = none := by
      simpa using moved.resume.plain.2
    exact .unprotected sourceClear (List.forall₂_nil_left_iff.mp handlers) sourcePlain newPlain
  | guarded beam ssa outer sourceHandlers oldHandlers kind sourcePlain _ =>
    have handlers := moved.handlers
    rw [oldHandlers] at handlers
    obtain ⟨targetHandler, _, landing, tail, targetHandlers⟩ := List.forall₂_cons_left_iff.mp handlers
    rw [List.forall₂_nil_left_iff.mp tail] at targetHandlers
    have newPlain : new.callHandler = none := by
      simpa using moved.resume.plain.2
    exact .guarded beam targetHandler outer sourceHandlers targetHandlers (kind.trans landing.kind)
      sourcePlain newPlain

def withResult (frame : Frame) (dst : Nat) (value : FullVal) : Frame :=
  { frame with regs := frame.regs.write dst value }

/-- The origin relation is retained across successive program layouts.
Use the full emission relation for normal returns, or just protection
when a trace needs only the exceptional path. -/
inductive SavedFramesAcross (Origin : Continuation → Continuation → Prop) (original : LiftSsaExt.Program) :
    List Relocation → LiftSsaExt.Program → Continuation → Continuation → Prop where
  | emitted (agree : Origin source target) :
      SavedFramesAcross Origin original [] original source target
  | relocated (agree : SavedFramesAcross Origin original layouts before source old)
      (moved : SavedContinuationRelocation layout before after old target) :
      SavedFramesAcross Origin original (layout :: layouts) after source target

/-- Exact production-backed resumption in the lift, followed by the
optimizer's register and location correspondence after writing the result. -/
inductive ResumeAcross (core : ssa.SsaProgram) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] (source : Frame) : List Relocation → Frame → Prop where
  | emitted (site : FrameSite core source target) : ResumeAcross core source [] target
  | relocated (prior : ResumeAcross core source layouts before) (moved : FrameAgreement layout before target) :
      ResumeAcross core source (layout :: layouts) target

theorem SavedFramesAcross.map_origin {Origin Other : Continuation → Continuation → Prop}
    {original program : LiftSsaExt.Program} {layouts : List Relocation} {source target : Continuation}
    (saved : SavedFramesAcross Origin original layouts program source target)
    (convert : ∀ {s t}, Origin s t → Other s t) : SavedFramesAcross Other original layouts program source target := by
  induction saved with
  | emitted anchor => exact .emitted (convert anchor)
  | relocated _ moved ih => exact .relocated ih moved

theorem SavedFramesAcross.protection {Origin : Continuation → Continuation → Prop} {original program : LiftSsaExt.Program}
    {layouts : List Relocation} (initial : ∀ {source target}, Origin source target → SavedCallProtection source target)
    {source target : Continuation} (saved : SavedFramesAcross Origin original layouts program source target) :
    SavedCallProtection source target := by
  induction saved with
  | emitted agree => exact initial agree
  | relocated _ moved prior => exact moved.protection prior

/-- Recover the original protected continuation and all landing-slot maps
from the same saved-frame history that supports ordinary resumption. -/
theorem SavedFramesAcross.landing {Origin : Continuation → Continuation → Prop}
    {original program : LiftSsaExt.Program} {layouts : List Relocation} {source target : Continuation}
    (saved : SavedFramesAcross Origin original layouts program source target)
    {handler : Handler} (registered : target.frame.handlers = [handler]) (exc : Exception) :
    ∃ (first : Continuation) (initialHandler : Handler) (slots : Nat → Option Nat),
      Origin source first ∧ first.frame.handlers = [initialHandler] ∧
      LandingChain (LiftSsaExt.handlerLanding first.frame initialHandler [] exc) layouts slots
        (LiftSsaExt.handlerLanding target.frame handler [] exc) := by
  induction saved generalizing handler with
  | emitted initial => exact ⟨_, handler, some, initial, registered, .original⟩
  | relocated _ moved ih =>
    have handlers := moved.handlers
    rw [registered] at handlers
    obtain ⟨previous, tail, _, pairedTail, beforeHandlers⟩ := List.forall₂_cons_right_iff.mp handlers
    obtain rfl := List.forall₂_nil_right_iff.mp pairedTail
    obtain ⟨first, initialHandler, slots, initial, initialRegistration, chain⟩ := ih beforeHandlers
    exact ⟨first, initialHandler, _, initial, initialRegistration,
      .relocated chain (moved.landing beforeHandlers registered exc)⟩

theorem SavedFramesAcross.resume {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {original program : LiftSsaExt.Program}
    {layouts : List Relocation} {source target : Continuation}
    (saved : SavedFramesAcross (SavedFramesAgree core original) original layouts program source target) :
    source.dst = 0 ∧ source.workerDsts = none ∧ ∃ dst, target.workerDsts.getD [target.dst] = [dst] ∧
      ∀ value, ResumeAcross core (withResult source.frame 0 value) layouts
        (withResult (program.returnCaller target).frame dst value) := by
  induction saved with
  | emitted agree =>
    obtain ⟨dst, sourceDst, sourceDsts, targetDsts, site, _⟩ := agree
    exact ⟨sourceDst, sourceDsts, dst, targetDsts, fun value => .emitted (site value)⟩
  | @relocated layouts before source old layout after target _ moved prior =>
    obtain ⟨sourceDst, sourceDsts, oldDst, oldDsts, path⟩ := prior
    have destinations := moved.resume.destinations
    simp only [LiftSsaExt.Program.returnCaller_workerDsts, LiftSsaExt.Program.returnCaller_dst,
      oldDsts] at destinations
    obtain ⟨dst, _, slot, tail, targetDsts⟩ := List.forall₂_cons_left_iff.mp destinations
    rw [List.forall₂_nil_left_iff.mp tail] at targetDsts
    exact ⟨sourceDst, sourceDsts, dst, targetDsts, fun value => .relocated (path value)
      { moved.resume.frame with regs := moved.resume.frame.regs.write (layout.injective _ _) slot value }⟩

/-- A phase transports every live continuation independently. This is
shared by the relocation certificates from block merging and compaction. -/
theorem SavedFramesAcross.relocate_stack {Origin : Continuation → Continuation → Prop} {original before after : LiftSsaExt.Program}
    {layout : Relocation} {layouts : List Relocation} {source old new : List Continuation}
    (saved : List.Forall₂ (SavedFramesAcross Origin original layouts before) source old)
    (moved : List.Forall₂ (SavedContinuationRelocation layout before after) old new) :
    List.Forall₂ (SavedFramesAcross Origin original (layout :: layouts) after) source new := by
  induction saved generalizing new with
  | nil => cases moved; exact .nil
  | cons head _ tail =>
    cases moved with
    | cons movedHead movedTail => exact .cons (.relocated head movedHead) (tail movedTail)

/-- A first optimizer stage starts from the original production stack. -/
theorem SavedFramesAcross.relocate_once {Origin : Continuation → Continuation → Prop}
    {original after : LiftSsaExt.Program} {layout : Relocation} {source before target : List Continuation}
    (saved : List.Forall₂ Origin source before)
    (moved : List.Forall₂ (SavedContinuationRelocation layout original after) before target) :
    List.Forall₂ (SavedFramesAcross Origin original [layout] after) source target :=
  relocate_stack (saved.imp (fun _ _ agree => .emitted agree)) moved

theorem SavedFramesAcross.relocate_merged_compacted {Origin : Continuation → Continuation → Prop}
    {lifted merged compacted : LiftSsaExt.Program} {merge compact : Relocation}
    {source before middle after : List Continuation}
    (saved : List.Forall₂ Origin source before)
    (mergedStack : List.Forall₂ (SavedContinuationRelocation merge lifted merged) before middle)
    (compactedStack : List.Forall₂ (SavedContinuationRelocation compact merged compacted) middle after) :
    List.Forall₂ (SavedFramesAcross Origin lifted [compact, merge] compacted) source after :=
  relocate_stack (relocate_once saved mergedStack) compactedStack

end BeamcProofs.Sim.BeamToSsa.LiftReachableFrames
