import BeamcProofs.Sim.BeamToSsa.LiftReachableUnwind

namespace BeamcProofs.Sim.BeamToSsa.LiftReachableFrames

open BeamcCore.Opt Spec FullMachine LiftMixed
open BeamcProofs.Opt.Extracted.ProgramSimulation

/-- Restrict a relocation's normal slot correspondence to normal sites and
give a saved value its own slot at a protected landing. -/
def landingSlot (before after : Nat) (i : Nat) : Option Nat :=
  if i = before then some after else none

theorem landingSlot_registers {source target : RegFile} {before after : Nat}
    (value : source before = target after) : Registers (landingSlot before after) source target := by
  intro i j mapped
  unfold landingSlot at mapped
  split at mapped
  · obtain rfl := Option.some.inj mapped
    obtain rfl := ‹i = before›
    exact value
  · cases mapped

def withLandingSlot (normal : Relocation) (landing : Point → Point → Prop) [DecidableRel landing]
    (before after : Nat) : Relocation where
  points := normal.points
  slots s t := if landing s t then landingSlot before after else normal.slots s t
  injective s t i j k left right := by
    by_cases atLanding : landing s t
    · simp only [atLanding, ite_true, landingSlot] at left right
      split at left <;> split at right <;> first | contradiction | omega
    · exact normal.injective s t i j k (by simpa [atLanding] using left) (by simpa [atLanding] using right)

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
    (resume : ContinuationAgreement layout ⟨s.advance.frame, leftDst, leftDsts⟩
      ⟨t.advance.frame, rightDst, rightDsts⟩)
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
  | unprotected sourceClear oldClear =>
    have handlers := moved.handlers
    rw [oldClear] at handlers
    exact .unprotected sourceClear (List.forall₂_nil_left_iff.mp handlers)
  | guarded beam ssa outer sourceHandlers oldHandlers kind =>
    have handlers := moved.handlers
    rw [oldHandlers] at handlers
    obtain ⟨targetHandler, _, landing, tail, targetHandlers⟩ := List.forall₂_cons_left_iff.mp handlers
    rw [List.forall₂_nil_left_iff.mp tail] at targetHandlers
    exact .guarded beam targetHandler outer sourceHandlers targetHandlers (kind.trans landing.kind)

def withResult (frame : Frame) (dst : Nat) (value : FullVal) : Frame :=
  { frame with regs := frame.regs.write dst value }

/-- The origin relation is retained across successive program layouts.
Use the full emission relation for normal returns, or just protection
when a trace needs only the exceptional path. -/
inductive SavedFramesAcross (Origin : Continuation → Continuation → Prop) (original : LiftSsaExt.Program) :
    LiftSsaExt.Program → Continuation → Continuation → Prop where
  | emitted (agree : Origin source target) :
      SavedFramesAcross Origin original original source target
  | relocated (agree : SavedFramesAcross Origin original before source old)
      (moved : SavedContinuationRelocation layout before after old target) :
      SavedFramesAcross Origin original after source target

/-- Exact production-backed resumption in the lift, followed by the
optimizer's register and location correspondence after writing the result. -/
inductive ResumeAcross (core : ssa.SsaProgram) (source : Frame) : Frame → Prop where
  | emitted (site : FrameSite core source target) : ResumeAcross core source target
  | relocated (prior : ResumeAcross core source before) (moved : FrameAgreement layout before target) :
      ResumeAcross core source target

theorem SavedFramesAcross.protection {Origin : Continuation → Continuation → Prop} {original program : LiftSsaExt.Program}
    (initial : ∀ {source target}, Origin source target → SavedCallProtection source target)
    {source target : Continuation} (saved : SavedFramesAcross Origin original program source target) :
    SavedCallProtection source target := by
  induction saved with
  | emitted agree => exact initial agree
  | relocated _ moved prior => exact moved.protection prior

theorem SavedFramesAcross.resume {core : ssa.SsaProgram} {original program : LiftSsaExt.Program}
    {source target : Continuation} (saved : SavedFramesAcross (SavedFramesAgree core original) original program source target) :
    source.dst = 0 ∧ source.workerDsts = none ∧ ∃ dst, target.workerDsts.getD [target.dst] = [dst] ∧
      ∀ value, ResumeAcross core (withResult source.frame 0 value)
        (withResult (program.returnCaller target).frame dst value) := by
  induction saved with
  | emitted agree =>
    obtain ⟨dst, sourceDst, sourceDsts, targetDsts, site, _⟩ := agree
    exact ⟨sourceDst, sourceDsts, dst, targetDsts, fun value => .emitted (site value)⟩
  | @relocated before source old layout after target _ moved prior =>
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
    {layout : Relocation} {source old new : List Continuation}
    (saved : List.Forall₂ (SavedFramesAcross Origin original before) source old)
    (moved : List.Forall₂ (SavedContinuationRelocation layout before after) old new) :
    List.Forall₂ (SavedFramesAcross Origin original after) source new := by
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
    List.Forall₂ (SavedFramesAcross Origin original after) source target :=
  relocate_stack (saved.imp (fun _ _ agree => .emitted agree)) moved

theorem SavedFramesAcross.relocate_merged_compacted {Origin : Continuation → Continuation → Prop}
    {lifted merged compacted : LiftSsaExt.Program} {merge compact : Relocation}
    {source before middle after : List Continuation}
    (saved : List.Forall₂ Origin source before)
    (mergedStack : List.Forall₂ (SavedContinuationRelocation merge lifted merged) before middle)
    (compactedStack : List.Forall₂ (SavedContinuationRelocation compact merged compacted) middle after) :
    List.Forall₂ (SavedFramesAcross Origin lifted compacted) source after :=
  relocate_stack (relocate_once saved mergedStack) compactedStack

end BeamcProofs.Sim.BeamToSsa.LiftReachableFrames
