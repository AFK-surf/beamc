import BeamcProofs.Top.LiftFamilyWiring
import BeamcProofs.Top.LiftFamilyStops
import BeamcProofs.Top.LiftSelectFamily
import BeamcProofs.Top.LiftMapFamily
import BeamcProofs.Top.LiftBifFamily
import BeamcProofs.Top.LiftHopF0Boot

/-! # `CoverageAll` from the families without a theorem here

Six families are proved for continuing sites (G4) and stops (G5): `arith`, `binary`, `record`, `select`, `map` and
`bif`. `coverageAll_of_rest` uses them and gives `CoverageAll` from the rest, each a premise with a name:

* `FamilySites` and `FamilyStops` of the `openFamilies`: `jump`, `call`, `frame`, `try` and `receive`;
* `EntryAgreeAll`: a booted call's target reaches, silently, a state that agrees with the source's entry (G2b);
* `WaitsAll`: the pairs in which a `receive` waits (G6).

`receive` and `WaitsAll` are proved above this file: `LiftReceiveCoverage.coverageAll_of_open` fills them in,
and `LiftCoverageFamilies.coverage_all` the rest, so `CoverageAll` has no premise left.

A pair that waits need not agree (`StatesAgree`). The source waits at the start of its `wait_timeout`; the target
waits at its `recvWait`, after the instructions that read and check the timeout, and no placement of the
bytecode instruction is there. `WaitsCovered` therefore leaves the relation of such pairs open, and asks that a
continuing step from one ends in a pair that agrees.
-/

namespace BeamcProofs.Top.LiftCoverageRest

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftCleanEntry
open BeamcProofs.Top.LiftFamilySites
open BeamcProofs.Top.LiftOpcodeStops (FamilyStops stops_of_families)
open BeamcProofs.Opt.Extracted.ProgramSimulation (Steps Reachable)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)

/-! ## The families -/

/-- The families that `coverageAll_of_rest` takes as premises. `receive` has its theorems in `LiftReceiveWaitSites`. -/
def openFamilies : List Family := [.jump, .call, .frame, .try, .receive]

/-- G4 of every family from G4 of the `openFamilies`. -/
theorem sites_of_rest (rest : ∀ fam ∈ openFamilies, FamilySites fam) (fam : Family) : FamilySites fam :=
  match fam with
  | .jump => rest .jump (by decide)
  | .arith => LiftFamilyWiring.arith_family
  | .call => rest .call (by decide)
  | .frame => rest .frame (by decide)
  | .try => rest .try (by decide)
  | .receive => rest .receive (by decide)
  | .binary => LiftFamilyWiring.binary_family
  | .map => LiftMapFamily.map_family
  | .select => LiftSelectFamily.select_family
  | .record => recordFamilySites
  | .bif => LiftBifFamily.bif_family

/-- G5 of every family from G5 of the open ones. -/
theorem stops_of_rest (rest : ∀ fam ∈ openFamilies, FamilyStops fam) (fam : Family) : FamilyStops fam :=
  match fam with
  | .jump => rest .jump (by decide)
  | .arith => LiftFamilyStops.arith_family_stops
  | .call => rest .call (by decide)
  | .frame => rest .frame (by decide)
  | .try => rest .try (by decide)
  | .receive => rest .receive (by decide)
  | .binary => LiftFamilyStops.binary_family_stops
  | .map => LiftMapFamily.map_stops
  | .select => LiftSelectFamily.select_stops
  | .record => LiftOpcodeStops.record_stops
  | .bif => LiftBifFamily.bif_stops

/-! ## The entry and the waiting pairs -/

/-- G2b: from the linked entry of a booted call the target reaches, silently, a state that agrees with the source's
entry (`EntryAgreeF0` without the limits of F0). -/
def EntryAgreeAll : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram),
    Setting runtime core real lifted folded → ProgramShape real.beam →
    LiftVisibleExports.BifFirstExactN real.link real.link.names →
    ∀ input, Opt.Extracted.CoreToFullSsa.programExt core (linkExternal real.link) real.funTable = some input →
    ∀ call (process : Process World) start s,
      SourceBoot real.canonical call process start → call.entry input = some s →
      SafeFrom (LiftGuard.sourceStep runtime folded) start →
      ∃ events landed, Steps (LiftSsaExt.step runtime lifted) (State.initial s process call.args) events landed ∧
        eraseInternalEvents events = [] ∧ LiftMixed.StatesAgree core lifted start landed

/-- **The pairs in which a `receive` waits**, for the runs from `entry` and `linkedEntry`, across suspensions
(`resumeStep`). `waiting` relates the two states after a suspension. -/
structure WaitsCovered {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram)
    [LiftMixed.ProgOf core] (folded : LiftGuard.SourceProgram) (lifted : LiftSsaExt.Program)
    (entry linkedEntry : State World) (waiting : State World → State World → Prop) : Prop where
  /-- A suspension leaves a waiting pair, from a pair that agrees and from one that waited already. -/
  suspends : ∀ (s t sourceWait atEnd resumed : State World) (events setup raw : Trace),
    Reachable (resumeStep (LiftGuard.sourceStep runtime folded)) entry s →
    Reachable (resumeStep (LiftSsaExt.step runtime lifted)) linkedEntry t →
    LiftMixed.StatesAgree core lifted s t ∨ waiting s t →
    LiftGuard.sourceStep runtime folded s = .blocked events sourceWait →
    Steps (LiftSsaExt.step runtime lifted) t setup atEnd →
    LiftSsaExt.step runtime lifted atEnd = .blocked raw resumed →
    waiting sourceWait resumed
  /-- A waiting pair goes on to a pair that agrees. -/
  continuing : ∀ (s t s' : State World) (events : Trace),
    Reachable (resumeStep (LiftGuard.sourceStep runtime folded)) entry s →
    Reachable (resumeStep (LiftSsaExt.step runtime lifted)) linkedEntry t →
    waiting s t → LiftGuard.sourceStep runtime folded s = .next events s' →
    ∃ raw t', LiftMixed.ObservedSteps core runtime folded lifted s t events raw s' t' ∧
      LiftMixed.LocalSpan folded (LiftSsaExt.step runtime lifted) s s' t raw t' ∧
      LiftMixed.StatesAgree core lifted s' t'
  /-- A waiting pair whose source does not go on stops alike. -/
  stops : ∀ (s t : State World),
    Reachable (resumeStep (LiftGuard.sourceStep runtime folded)) entry s →
    Reachable (resumeStep (LiftSsaExt.step runtime lifted)) linkedEntry t →
    waiting s t → (∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s') →
    LiftReverse.StopSite runtime lifted t (LiftGuard.sourceStep runtime folded s)

/-- G6: from a booted entry that agrees, the waiting pairs are covered by some relation. -/
def WaitsAll : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram)
    (entry linkedEntry : State World),
    Setting runtime core real lifted folded → ProgramShape real.beam →
    LiftVisibleExports.BifFirstExactN real.link real.link.names → CleanEntry entry → TabledEntry folded entry →
    SafeFrom (LiftGuard.sourceStep runtime folded) entry →
    LiftMixed.StatesAgree core lifted entry linkedEntry →
    ∃ waiting, WaitsCovered runtime core folded lifted entry linkedEntry waiting

/-! ## The resumable coverage -/

/-- A run to a state without a continuing step passes through every state its start reaches. -/
theorem steps_rest {World : Type} {step : State World → TracedStep (State World)} {a b c : State World}
    {first whole : Trace} (toB : Steps step a first b) (toC : Steps step a whole c)
    (ends : ∀ events next, step c ≠ .next events next) : ∃ rest, Steps step b rest c := by
  induction toB generalizing whole with
  | refl => exact ⟨_, toC⟩
  | next here _ ih =>
    cases toC with
    | refl => exact absurd here (ends _ _)
    | next other rest =>
      obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic here other
      exact ih rest

section

variable {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
  {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}

/-- The related pairs of a run: those `joined` relates, with the target reached from the landed entry, and the
booted pair itself. -/
def Pairs (runtime : Runtime World) (lifted : LiftSsaExt.Program) (start booted landed : State World)
    (joined : State World → State World → Prop) (s t : State World) : Prop :=
  (joined s t ∧ Reachable (resumeStep (LiftSsaExt.step runtime lifted)) landed t) ∨ (s = start ∧ t = booted)

/-- What `resumableOf` needs of `joined`, for the runs from `start` and `landed` across suspensions. -/
structure JoinedCovered (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (folded : LiftGuard.SourceProgram) (lifted : LiftSsaExt.Program) (start landed : State World)
    (joined : State World → State World → Prop) : Prop where
  initial : joined start landed
  continuing : ∀ (s t s' : State World) (events : Trace),
    Reachable (resumeStep (LiftGuard.sourceStep runtime folded)) start s →
    Reachable (resumeStep (LiftSsaExt.step runtime lifted)) landed t →
    joined s t → LiftGuard.sourceStep runtime folded s = .next events s' →
    ∃ raw t', LiftMixed.ObservedSteps core runtime folded lifted s t events raw s' t' ∧
      LiftMixed.LocalSpan folded (LiftSsaExt.step runtime lifted) s s' t raw t' ∧ joined s' t'
  stops : ∀ (s t : State World),
    Reachable (resumeStep (LiftGuard.sourceStep runtime folded)) start s →
    Reachable (resumeStep (LiftSsaExt.step runtime lifted)) landed t →
    joined s t → (∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s') →
    LiftReverse.StopSite runtime lifted t (LiftGuard.sourceStep runtime folded s)
  suspends : ∀ (s t sourceWait atEnd resumed : State World) (events setup raw : Trace),
    Reachable (resumeStep (LiftGuard.sourceStep runtime folded)) start s →
    Reachable (resumeStep (LiftSsaExt.step runtime lifted)) landed t →
    joined s t → LiftGuard.sourceStep runtime folded s = .blocked events sourceWait →
    Steps (LiftSsaExt.step runtime lifted) t setup atEnd →
    LiftSsaExt.step runtime lifted atEnd = .blocked raw resumed → joined sourceWait resumed

/-- The coverage from any related pair `e`, `l` whose source is reached from the booted entry. -/
def coupledFrom {start booted landed : State World} {joined : State World → State World → Prop}
    {prefixEvents : Trace} (prefixSteps : Steps (LiftSsaExt.step runtime lifted) booted prefixEvents landed)
    (quiet : eraseInternalEvents prefixEvents = [])
    (covered : JoinedCovered runtime core folded lifted start landed joined) {e l : State World}
    (sourceFrom : Reachable (resumeStep (LiftGuard.sourceStep runtime folded)) start e)
    (initial : Pairs runtime lifted start booted landed joined e l) :
    LiftReverse.CoupledCoverage core runtime folded lifted e l where
  related := Pairs runtime lifted start booted landed joined
  initial := initial
  continuing := by
    intro s t s' events reached _ related moves
    rcases related with ⟨joins, fromLanded⟩ | ⟨atStart, atBoot⟩
    · obtain ⟨raw, t', observed, span, joins'⟩ :=
        covered.continuing s t s' events (resumed_extend sourceFrom reached) fromLanded joins moves
      exact ⟨raw, t', observed, span, Or.inl ⟨joins', resumed_extend fromLanded ⟨_, observed.runs.2⟩⟩⟩
    · rw [atStart] at moves
      rw [atStart, atBoot]
      obtain ⟨raw, t', observed, span, joins'⟩ :=
        covered.continuing start landed s' events ⟨[], .refl _⟩ ⟨[], .refl _⟩ covered.initial moves
      have prefixObserved :
          LiftMixed.ObservedSteps core runtime folded lifted start booted [] prefixEvents start landed :=
        .ordinary (.refl _) prefixSteps (by rw [quiet]; rfl)
      exact ⟨prefixEvents ++ raw, t', by simpa only [List.nil_append] using prefixObserved.append observed,
        LiftReverse.LocalSpan.behindPrefix prefixSteps quiet span,
        Or.inl ⟨joins', resumed_extend ⟨[], .refl _⟩ ⟨_, observed.runs.2⟩⟩⟩
  stops := by
    intro s t reached _ related noNext
    rcases related with ⟨joins, fromLanded⟩ | ⟨atStart, atBoot⟩
    · exact covered.stops s t (resumed_extend sourceFrom reached) fromLanded joins noNext
    · rw [atStart] at noNext
      rw [atStart, atBoot]
      exact LiftReverse.StopSite.behindPrefix prefixSteps quiet
        (covered.stops start landed ⟨[], .refl _⟩ ⟨[], .refl _⟩ covered.initial noNext)

/-- **A resumable coverage of a booted call.** Its entries are the related pairs whose source is reached from the
booted entry across suspensions. -/
def resumableOf {start booted landed : State World} {joined : State World → State World → Prop}
    {prefixEvents : Trace} (prefixSteps : Steps (LiftSsaExt.step runtime lifted) booted prefixEvents landed)
    (quiet : eraseInternalEvents prefixEvents = [])
    (covered : JoinedCovered runtime core folded lifted start landed joined) :
    LiftResumable.ResumableCoverage core runtime folded lifted where
  Entry e l := Reachable (resumeStep (LiftGuard.sourceStep runtime folded)) start e ∧
    Pairs runtime lifted start booted landed joined e l
  cover entry := coupledFrom prefixSteps quiet covered entry.1 entry.2
  resumes := by
    intro e l entry s t events sourceWait setup raw atEnd resumed reached _ related blocked setupSteps last
    have fromStart := resumed_extend entry.1 reached
    have paired : Pairs runtime lifted start booted landed joined s t := related
    refine ⟨resumed_blocked fromStart blocked, Or.inl ?_⟩
    rcases paired with ⟨joins, fromLanded⟩ | ⟨atStart, atBoot⟩
    · exact ⟨covered.suspends s t sourceWait atEnd resumed events setup raw fromStart fromLanded joins blocked
        setupSteps last, resumed_blocked (resumed_extend fromLanded ⟨_, setupSteps⟩) last⟩
    · rw [atStart] at blocked
      rw [atBoot] at setupSteps
      obtain ⟨rest, fromLanding⟩ := steps_rest prefixSteps setupSteps
        (fun events next continues => by rw [last] at continues; cases continues)
      exact ⟨covered.suspends start landed sourceWait atEnd resumed events rest raw ⟨[], .refl _⟩ ⟨[], .refl _⟩
        covered.initial blocked fromLanding last,
        resumed_blocked (resumed_extend ⟨[], .refl _⟩ ⟨_, fromLanding⟩) last⟩

end

/-! ## `CoverageAll` -/

/-- **The coverage from one entry**: any clean entry at a function of the tables, once the target reaches, silently, a
state that agrees with it. -/
theorem coverage_of_entry (sites : ∀ fam ∈ openFamilies, FamilySites fam)
    (stops : ∀ fam ∈ openFamilies, FamilyStops fam) (waits : WaitsAll) {World : Type} {runtime : Runtime World}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program}
    {folded : LiftGuard.SourceProgram} (setting : Setting runtime core real lifted folded)
    (shape : ProgramShape real.beam) (bifs : LiftVisibleExports.BifFirstExactN real.link real.link.names)
    {start booted landed : State World} {prefixEvents : Trace} (clean : CleanEntry start)
    (exported : TabledEntry folded start) (safe : SafeFrom (LiftGuard.sourceStep runtime folded) start)
    (prefixSteps : Steps (LiftSsaExt.step runtime lifted) booted prefixEvents landed)
    (quiet : eraseInternalEvents prefixEvents = [])
    (agreement : LiftMixed.StatesAgree core lifted start landed) :
    ∃ rc : LiftResumable.ResumableCoverage core runtime folded lifted, rc.Entry start booted := by
  obtain ⟨waiting, waited⟩ :=
    waits runtime core real lifted folded start landed setting shape bifs clean exported safe agreement
  have covered : JoinedCovered runtime core folded lifted start landed
      (fun s t => LiftMixed.StatesAgree core lifted s t ∨ waiting s t) := {
    initial := .inl agreement
    continuing := by
      intro s t s' events reached targetReached joins moves
      rcases joins with agree | waitsHere
      · obtain ⟨width, site⟩ := continuing_of_families (sites_of_rest sites) setting shape bifs clean exported safe
          agreement reached targetReached s t s' events ⟨[], .refl _⟩ ⟨[], .refl _⟩ agree moves
        obtain ⟨raw, t', observed, span, agree', _⟩ := site.simulate_span agree moves
        exact ⟨raw, t', observed, span, .inl agree'⟩
      · obtain ⟨raw, t', observed, span, agree'⟩ :=
          waited.continuing s t s' events reached targetReached waitsHere moves
        exact ⟨raw, t', observed, span, .inl agree'⟩
    stops := by
      intro s t reached targetReached joins noNext
      rcases joins with agree | waitsHere
      · exact stops_of_families (stops_of_rest stops) setting shape bifs clean exported safe agreement reached
          targetReached s t ⟨[], .refl _⟩ ⟨[], .refl _⟩ agree noNext
      · exact waited.stops s t reached targetReached waitsHere noNext
    suspends := fun s t sourceWait atEnd resumed events setup raw reached targetReached joins blocked run last =>
      .inr (waited.suspends s t sourceWait atEnd resumed events setup raw reached targetReached joins blocked run
        last) }
  exact ⟨resumableOf prefixSteps quiet covered, ⟨[], .refl _⟩, Or.inr ⟨rfl, rfl⟩⟩

/-- **`CoverageAll` from the open families, the entry and the waiting pairs.** -/
theorem coverageAll_of_rest (sites : ∀ fam ∈ openFamilies, FamilySites fam)
    (stops : ∀ fam ∈ openFamilies, FamilyStops fam) (entries : EntryAgreeAll) (waits : WaitsAll) : CoverageAll := by
  intro World runtime core _ real lifted folded setting shape bifs input projected call process start s boot entry
    safe
  obtain ⟨prefixEvents, landed, prefixSteps, quiet, agreement⟩ :=
    entries runtime core real lifted folded setting shape bifs input projected call process start s boot entry safe
  have clean : CleanEntry start := by
    obtain ⟨_, _, rfl⟩ := boot
    exact cleanEntry_initial _ _ _
  have exported : TabledEntry folded start := by
    obtain ⟨_, exports, rfl⟩ := boot
    rw [setting.fold]
    exact tabledEntry_boot real exports
  exact coverage_of_entry sites stops waits setting shape bifs clean exported safe prefixSteps quiet agreement

end BeamcProofs.Top.LiftCoverageRest
