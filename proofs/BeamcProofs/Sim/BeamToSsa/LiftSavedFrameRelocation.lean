import BeamcProofs.Sim.BeamToSsa.LiftReachableUnwind

namespace BeamcProofs.Sim.BeamToSsa.LiftReachableFrames

open BeamcCore.Opt Spec FullMachine LiftMixed
open BeamcProofs.Opt.Extracted.ProgramSimulation

/-- A saved local handler follows the same linked point map as the code
that will receive its exception. Its slot and BEAM handler kind are stable. -/
structure HandlerRelocation (layout : Relocation) (old new : Point) (left right : Handler) : Prop where
  landing : layout.points ⟨old.modAtom, left.target⟩ ⟨new.modAtom, right.target⟩
  slot : left.slot = right.slot
  kind : left.kind = right.kind

/-- A verified optimizer continuation uses its normal-return correspondence
after clearing the registered call handler, and relocates the actual saved
handler separately. The return correspondence includes the result slots. -/
structure SavedContinuationRelocation (layout : Relocation) (before after : LiftSsaExt.Program)
    (old new : Continuation) : Prop where
  resume : ContinuationAgreement layout (before.returnCaller old) (after.returnCaller new)
  handlers : List.Forall₂ (HandlerRelocation layout old.frame.point new.frame.point)
    old.frame.handlers new.frame.handlers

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
    (landing : HandlerRelocation layout s.advance.frame.point t.advance.frame.point
      leftEdge.handler rightEdge.handler) :
    SavedContinuationRelocation layout before after (LiftSsaExt.protectedContinuation s leftEdge leftDst leftDsts)
      (LiftSsaExt.protectedContinuation t rightEdge rightDst rightDsts) := by
  refine ⟨?_, .cons landing .nil⟩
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

private def withResult (frame : Frame) (dst : Nat) (value : FullVal) : Frame :=
  { frame with regs := frame.regs.write dst value }

/-- Each saved return retains its original emission evidence. The following
links record the resumption layouts of successive optimized programs. -/
inductive SavedFramesAcross (core : ssa.SsaProgram) (original : LiftSsaExt.Program) :
    LiftSsaExt.Program → Continuation → Continuation → Prop where
  | emitted (agree : SavedFramesAgree core original source target) :
      SavedFramesAcross core original original source target
  | relocated (agree : SavedFramesAcross core original before source old)
      (moved : SavedContinuationRelocation layout before after old target) :
      SavedFramesAcross core original after source target

/-- Exact production-backed resumption in the lift, followed by the
optimizer's register and location correspondence after writing the result. -/
inductive ResumeAcross (core : ssa.SsaProgram) (source : Frame) : Frame → Prop where
  | emitted (site : FrameSite core source target) : ResumeAcross core source target
  | relocated (prior : ResumeAcross core source before) (moved : FrameAgreement layout before target) :
      ResumeAcross core source target

theorem SavedFramesAcross.protection {core : ssa.SsaProgram} {original program : LiftSsaExt.Program}
    {source target : Continuation} (saved : SavedFramesAcross core original program source target) :
    SavedCallProtection source target := by
  induction saved with
  | emitted agree =>
    obtain ⟨_, _, _, _, _, protection⟩ := agree
    exact protection
  | relocated _ moved prior => exact moved.protection prior

theorem SavedFramesAcross.resume {core : ssa.SsaProgram} {original program : LiftSsaExt.Program}
    {source target : Continuation} (saved : SavedFramesAcross core original program source target) :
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
theorem SavedFramesAcross.relocate_stack {core : ssa.SsaProgram} {original before after : LiftSsaExt.Program}
    {layout : Relocation} {source old new : List Continuation}
    (saved : List.Forall₂ (SavedFramesAcross core original before) source old)
    (moved : List.Forall₂ (SavedContinuationRelocation layout before after) old new) :
    List.Forall₂ (SavedFramesAcross core original after) source new := by
  induction saved generalizing new with
  | nil => cases moved; exact .nil
  | cons head _ tail =>
    cases moved with
    | cons movedHead movedTail => exact .cons (.relocated head movedHead) (tail movedTail)

theorem SavedFramesAcross.relocate_merged_compacted {core : ssa.SsaProgram}
    {lifted merged compacted : LiftSsaExt.Program} {merge compact : Relocation}
    {source before middle after : List Continuation}
    (saved : List.Forall₂ (SavedFramesAgree core lifted) source before)
    (mergedStack : List.Forall₂ (SavedContinuationRelocation merge lifted merged) before middle)
    (compactedStack : List.Forall₂ (SavedContinuationRelocation compact merged compacted) middle after) :
    List.Forall₂ (SavedFramesAcross core lifted compacted) source after :=
  relocate_stack (relocate_stack (saved.imp (fun _ _ agree => .emitted agree)) mergedStack) compactedStack

end BeamcProofs.Sim.BeamToSsa.LiftReachableFrames
