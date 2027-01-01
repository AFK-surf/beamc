import BeamcProofs.Top.LiftHandlerSites
import BeamcProofs.Top.LiftStacktraceSites

/-! # The family `try` from its instructions (G4 and G5 `try`)

`try_family` and `try_family_stops` are `FamilySites .try` and `FamilyStops .try`: the handler entries and ends, the
raising instructions, `build_stacktrace` and `raw_raise`.

`try_family` has one premise, `CaughtSites`: `try_case` and `catch_end` where an exception is caught. The end of a run
needs none, since both continue there or are stuck.
-/

namespace BeamcProofs.Top.LiftTryFamily

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftCleanEntry (CleanEntry TabledEntry caughtInv_reachable uncaught_placed_or_piece
  resumed_not_stuck)
open BeamcProofs.Top.LiftExecOutcome (ExecOutcome)
open BeamcProofs.Top.LiftFamilySites
open BeamcProofs.Top.LiftFloatFamilySites (float_lowered)
open BeamcProofs.Top.LiftOpcodeOrigin (lowered_origin)
open BeamcProofs.Top.LiftOpcodeSites (PlacedAt)
open BeamcProofs.Top.LiftOpcodeStops
open BeamcProofs.Opt.Extracted.ProgramSimulation (Reachable)

set_option maxHeartbeats 2000000

/-- The source image of an instruction of the family `try` is itself. -/
theorem image_try {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core} {point : Point}
    {first instruction : LiftGuard.SourceInstruction} (image : SourceImage real point first instruction)
    (family : instrFamily instruction = .try) : first = instruction := by
  unfold SourceImage at image
  cases first with
  | reference i =>
    cases i with
    | exec op a w fl =>
      cases op
      case makeFun f =>
        exfalso
        simp only [LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction] at image
        cases h : LiftSourceNames.canonicalPrimitive real.names (.makeFun f) with
        | none => rw [h] at image; subst image; cases family
        | some mapped =>
          rw [h] at image
          subst image
          cases f <;> simp only [LiftSourceNames.canonicalPrimitive, Option.map_eq_some_iff, Option.some.injEq] at h
          all_goals first
            | (subst h; cases family; done)
            | (obtain ⟨_, _, rfl⟩ := h; cases family)
      all_goals first
        | exact image.symm
        | (exfalso; subst image; cases family)
    | callFun fn args mode =>
      exfalso
      simp only [LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction] at image
      subst image
      unfold LiftIndirect.foldInstruction at family
      split at family
      · split at family <;> cases family
      · cases family
    | _ => exact image.symm
  | _ => exact image.symm

variable {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
  {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {entry s t : State World}

/-! ## The handler ends and `try_case` -/

/-- A handler pop continues or is stuck. -/
theorem pop_runs_on (s : State World) (slot : Nat) (kind : HandlerKind) :
    popHandler s slot kind = .stuck ∨ ∃ events s', popHandler s slot kind = .next events s' := by
  unfold popHandler
  split
  · split
    · exact .inr ⟨_, _, rfl⟩
    · exact .inl rfl
  · exact .inl rfl

/-- The instructions that read or close a handler: `try_end`, `try_case` and `catch_end`. -/
def Closes : LiftGuard.SourceInstruction → Prop
  | .reference (.tryEnd _) | .reference (.tryCase _) | .reference (.catchEnd _) => True
  | _ => False

/-- They continue or are stuck. -/
theorem closes_runs_on {instruction : LiftGuard.SourceInstruction}
    (fetched : folded.fetch s.frame.point = some instruction) (closes : Closes instruction) :
    LiftGuard.sourceStep runtime folded s = .stuck ∨
      ∃ events s', LiftGuard.sourceStep runtime folded s = .next events s' := by
  cases instruction with
  | reference i =>
    rw [LiftGuard.source_fetch_reference runtime folded s fetched]
    cases i with
    | tryEnd slot => exact pop_runs_on s slot .tryHandler
    | tryCase slot =>
      simp only [FullBeam.exec, tryCase]
      split
      · split
        · exact .inr ⟨_, _, rfl⟩
        · exact .inl rfl
      · exact .inl rfl
    | catchEnd slot =>
      simp only [FullBeam.exec, catchEnd]
      split
      · split
        · exact .inr ⟨_, _, rfl⟩
        · exact .inl rfl
      · exact pop_runs_on s slot .catchHandler
    | _ => exact closes.elim
  | _ => exact closes.elim

/-! ## The placed instructions -/

/-- **A placed instruction of the family, with nothing caught, continues or raises on both sides.** -/
theorem placed_try {op : Nat} {instruction : LiftGuard.SourceInstruction}
    (p : PlacedAt runtime core real lifted folded entry s t op instruction)
    (family : instrFamily instruction = .try)
    (notStuck : LiftGuard.sourceStep runtime folded s ≠ .stuck) : ExecOutcome runtime folded lifted core s t := by
  cases instruction with
  | raise r => exact LiftRaiseSites.fixed_raise p notStuck
  | reference i =>
    obtain ⟨more, low, -⟩ := float_lowered p.lowered
    have origin := lowered_origin low (first := i) rfl
    rw [p.opcode] at origin
    cases i with
    | exec prim reads writes fail =>
      cases prim
      case reRaise =>
        obtain rfl : op = 108 := origin
        exact LiftRaiseSites.re_raise p notStuck
      case buildStacktrace =>
        obtain rfl : op = 160 := origin
        exact LiftStacktraceSites.build_stacktrace p notStuck
      case rawRaise =>
        obtain rfl : op = 161 := origin
        exact LiftStacktraceSites.raw_raise p notStuck
      all_goals cases family
    | raise cls reason trace =>
      obtain rfl : op = 2 := origin
      exact LiftRaiseSites.func_info_raise p
    | tryCaseEnd arg =>
      obtain rfl : op = 107 := origin
      exact LiftRaiseSites.try_case_end_raise p notStuck
    | catchEnter slot target =>
      obtain rfl : op = 62 := origin
      exact LiftHandlerSites.enter_site (isCatch := true) p
    | tryEnter slot target =>
      obtain rfl : op = 104 := origin
      exact LiftHandlerSites.enter_site (isCatch := false) p
    | catchEnd slot =>
      obtain rfl : op = 63 := origin
      exact .steps (LiftHandlerSites.end_site (isCatch := true) p)
        ((closes_runs_on p.fetched trivial).resolve_left notStuck)
    | tryEnd slot =>
      obtain rfl : op = 105 := origin
      exact .steps (LiftHandlerSites.end_site (isCatch := false) p)
        ((closes_runs_on p.fetched trivial).resolve_left notStuck)
    | tryCase slot =>
      refine absurd ?_ notStuck
      rw [LiftGuard.source_fetch_reference runtime folded s p.fetched]
      simp only [FullBeam.exec, tryCase, p.uncaught]
    | _ => cases family
  | _ => cases family

/-- An agreeing pair at an instruction of the family, with nothing caught, is placed. -/
theorem uncaught_outcome {linkedEntry : State World} {instruction : LiftGuard.SourceInstruction}
    (setting : Setting runtime core real lifted folded) (shape : ProgramShape real.beam)
    (bifs : LiftVisibleExports.BifFirstExactN real.link real.link.names) (clean : CleanEntry entry)
    (exported : TabledEntry folded entry) (safe : SafeFrom (LiftGuard.sourceStep runtime folded) entry)
    (_entryAgree : StatesAgree core lifted entry linkedEntry)
    (reached : Reachable (resumeStep (LiftGuard.sourceStep runtime folded)) entry s)
    (fetched : folded.fetch s.frame.point = some instruction) (family : instrFamily instruction = .try)
    (agree : StatesAgree core lifted s t) (uncaught : s.frame.caught = none) :
    ExecOutcome runtime folded lifted core s t := by
  rcases uncaught_placed_or_piece placementPieces setting uncaught agree fetched
    (by rintro _ rfl; cases family) with placed | label | ⟨_, op, _, _, _, rfl, isPiece⟩
  · obtain ⟨site⟩ := placed
    obtain ⟨ins, first, rest, found, lowered, image⟩ :=
      placementDecodes_of_pieces placementPieces runtime core real lifted folded s t _ setting site fetched
    obtain ⟨stop, stopAt, within⟩ :=
      placementInsideAll runtime core real lifted folded s t _ setting site fetched (by rw [family]; decide)
    obtain rfl := image_try image family
    exact placed_try ⟨setting, shape, bifs, clean, exported, safe,
      LiftCleanEntry.reachableDrain_of_reachable reached,
      LiftCleanEntry.resumed_not_stuck safe reached, agree, uncaught, site, stop, stopAt, within,
      ins, found, rfl, rest, lowered, fetched⟩ family (resumed_not_stuck safe reached)
  · have jumpFamily := pendingBlockLabel_family pendingDecodes setting label fetched
    rw [family] at jumpFamily
    cases jumpFamily
  · change primFamily op = .try at family
    rw [isPiece.binary] at family
    cases family

/-! ## The family -/

/-- **`try_case` and `catch_end` where an exception is caught are continuing sites.** -/
def CaughtSites : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core] (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : State World)
    (handler : Handler) (exc : Exception) (slot : Nat),
    Setting runtime core real lifted folded → LiftCaughtAtHead.CaughtInv folded s →
    StatesAgree core lifted s t → s.frame.caught = some (handler, exc) →
    (folded.fetch s.frame.point = some (.reference (.tryCase slot)) ∨
      folded.fetch s.frame.point = some (.reference (.catchEnd slot))) →
    LiftGuard.sourceStep runtime folded s ≠ .stuck →
    ∃ width, ContinuingSite runtime folded lifted core s t width

/-- **G4 for the `try` family.** -/
theorem try_family (caughtSites : CaughtSites) : FamilySites .try := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape bifs clean exported safe entryAgree
    s t s' events instruction reached _ fetched family agree moves
  have inv := caughtInv_reachable setting clean reached
  cases caught : s.frame.caught with
  | none =>
    exact (uncaught_outcome setting shape bifs clean exported safe entryAgree reached fetched family agree
      caught).continuing
  | some pending =>
    obtain ⟨handler, exc⟩ := pending
    have notStuck : LiftGuard.sourceStep runtime folded s ≠ .stuck := by rw [moves]; exact fun h => by cases h
    by_cases landing : ∃ slot, instruction = .reference (.tryCase slot) ∨ instruction = .reference (.catchEnd slot)
    · obtain ⟨slot, rfl | rfl⟩ := landing
      · exact caughtSites runtime core real lifted folded s t handler exc slot setting inv agree caught (.inl fetched)
          notStuck
      · exact caughtSites runtime core real lifted folded s t handler exc slot setting inv agree caught (.inr fetched)
          notStuck
    · have none := LiftCaughtAtHead.uncaught_of_fetch inv fetched (by rintro _ rfl; cases family)
        (fun slot => ⟨fun same => landing ⟨slot, .inl same⟩, fun same => landing ⟨slot, .inr same⟩⟩)
      rw [caught] at none
      cases none

/-- **G5 for the `try` family.** -/
theorem try_family_stops : FamilyStops .try := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape bifs clean exported safe entryAgree
    s t instruction reached _ fetched family agree noNext
  by_cases closes : Closes instruction
  · exfalso
    rcases closes_runs_on (runtime := runtime) fetched closes with stuck | ⟨events, s', next⟩
    · exact resumed_not_stuck safe reached stuck
    · exact noNext events s' next
  · have uncaught := LiftCaughtAtHead.uncaught_of_fetch (caughtInv_reachable setting clean reached) fetched
      (by rintro _ rfl; cases family)
      (fun slot => ⟨by rintro rfl; exact closes trivial, by rintro rfl; exact closes trivial⟩)
    exact (uncaught_outcome setting shape bifs clean exported safe entryAgree reached fetched family agree
      uncaught).stop agree noNext

/-- **An agreeing pair at an instruction of the family, with nothing caught, is placed**
(generalized to `ReachableDrain` + `notStuck`). -/
theorem uncaught_outcome_drain {linkedEntry : State World} {instruction : LiftGuard.SourceInstruction}
    (setting : Setting runtime core real lifted folded) (shape : ProgramShape real.beam)
    (bifs : LiftVisibleExports.BifFirstExactN real.link real.link.names) (clean : CleanEntry entry)
    (exported : TabledEntry folded entry) (safe : SafeFrom (LiftGuard.sourceStep runtime folded) entry)
    (_entryAgree : StatesAgree core lifted entry linkedEntry)
    (reached : LiftCleanEntry.ReachableDrain (resumeStep (LiftGuard.sourceStep runtime folded)) entry s)
    (notStuck : LiftGuard.sourceStep runtime folded s ≠ .stuck)
    (fetched : folded.fetch s.frame.point = some instruction) (family : instrFamily instruction = .try)
    (agree : StatesAgree core lifted s t) (uncaught : s.frame.caught = none) :
    ExecOutcome runtime folded lifted core s t := by
  rcases uncaught_placed_or_piece placementPieces setting uncaught agree fetched
    (by rintro _ rfl; cases family) with placed | label | ⟨_, op, _, _, _, rfl, isPiece⟩
  · obtain ⟨site⟩ := placed
    obtain ⟨ins, first, rest, found, lowered, image⟩ :=
      placementDecodes_of_pieces placementPieces runtime core real lifted folded s t _ setting site fetched
    obtain ⟨stop, stopAt, within⟩ :=
      placementInsideAll runtime core real lifted folded s t _ setting site fetched (by rw [family]; decide)
    obtain rfl := image_try image family
    exact placed_try ⟨setting, shape, bifs, clean, exported, safe, reached, notStuck, agree, uncaught, site,
      stop, stopAt, within, ins, found, rfl, rest, lowered, fetched⟩ family notStuck
  · have jumpFamily := pendingBlockLabel_family pendingDecodes setting label fetched
    rw [family] at jumpFamily
    cases jumpFamily
  · change primFamily op = .try at family
    rw [isPiece.binary] at family
    cases family

/-- **G4 for the `try` family**, generalized to `ReachableDrain` + `notStuck`. -/
theorem try_family_drain (caughtSites : CaughtSites) : FamilySitesDrain .try := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape bifs clean exported safe entryAgree
    s t s' events instruction reached _ notStuck fetched family agree _
  have inv := LiftCleanEntry.caughtInv_reachableDrain setting clean reached
  cases caught : s.frame.caught with
  | none =>
    exact (uncaught_outcome_drain setting shape bifs clean exported safe entryAgree reached notStuck fetched
      family agree caught).continuing
  | some pending =>
    obtain ⟨handler, exc⟩ := pending
    by_cases landing : ∃ slot, instruction = .reference (.tryCase slot) ∨ instruction = .reference (.catchEnd slot)
    · obtain ⟨slot, rfl | rfl⟩ := landing
      · exact caughtSites runtime core real lifted folded s t handler exc slot setting inv agree caught (.inl fetched)
          notStuck
      · exact caughtSites runtime core real lifted folded s t handler exc slot setting inv agree caught (.inr fetched)
          notStuck
    · have none := LiftCaughtAtHead.uncaught_of_fetch inv fetched (by rintro _ rfl; cases family)
        (fun slot => ⟨fun same => landing ⟨slot, .inl same⟩, fun same => landing ⟨slot, .inr same⟩⟩)
      rw [caught] at none
      cases none

/-- **G5 for the `try` family**, generalized to `ReachableDrain` + `notStuck`. -/
theorem try_family_stops_drain : FamilyStopsDrain .try := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape bifs clean exported safe entryAgree
    s t instruction reached _ notStuck fetched family agree noNext
  by_cases closes : Closes instruction
  · exfalso
    rcases closes_runs_on (runtime := runtime) fetched closes with stuck | ⟨events, s', next⟩
    · exact notStuck stuck
    · exact noNext events s' next
  · have uncaught := LiftCaughtAtHead.uncaught_of_fetch
      (LiftCleanEntry.caughtInv_reachableDrain setting clean reached) fetched
      (by rintro _ rfl; cases family)
      (fun slot => ⟨by rintro rfl; exact closes trivial, by rintro rfl; exact closes trivial⟩)
    exact (uncaught_outcome_drain setting shape bifs clean exported safe entryAgree reached notStuck fetched
      family agree uncaught).stop agree noNext

end BeamcProofs.Top.LiftTryFamily
