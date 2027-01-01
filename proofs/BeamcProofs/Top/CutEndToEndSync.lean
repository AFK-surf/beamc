import BeamcProofs.Top.CutSelHopSync
import BeamcProofs.Top.CutStmtSync
import BeamcProofs.Top.SyncRefines
import BeamcProofs.Top.LiftSyncCaught
import BeamcProofs.Top.LiftCoverageFamilies
import BeamcProofs.Top.LiftEntryAgree
import BeamcProofs.Top.LiftHopGeneral
import BeamcProofs.Top.ComposeX86Narrow

/-!
# CUT-route end-to-end Sync assembly helpers (`Wall 1 A2`)

Bridges the verified GREEN modules without modifying `Stmt.endToEndStrict` or `OpenObligations`:

* `lowCut_eq_addSyncEdgeAt`: `FollowCut.lowCut` equals `addSyncEdgeAt` guarded by `isSyncCallSite`
  over `resumeStep (FullSsa.step runtime code)`.
* `relSeg_lowCut_strip`: strips events along any `RelSeg (lowCut ...)` into
  `RelSeg (addSyncEdgeAt ... (isSyncCallSite code) (resumeStep (stripStep (FullSsa.step ...))))`.
* `nativeRefinesCut_of_runFactsRel`: turns `FirstHopI`, `FirstLocal`, `RunFactsRel`, and a
  per-infinite-run positive `RelSeg` chain (`CutSelHopSync.chain_of_boundariesCut`) into
  `NativeRefinesCut` on the lowered program (`SyncRefines.nativeRefinesCut_of_chain`).
* `liftHopSyncAt_of_shape`: `Sync`-preserving analogue of `LiftHopGeneral.liftHop_of_shape`,
  composing `LiftEntryAgree.entry_agree_all`, `LiftSyncCaught.joinedCoveredSync_of_entry`,
  `LiftSyncCaught.midHopSyncAt_of_sync`, and `CutLiftChainSync.liftHopSyncAt_of_mid`.
-/

namespace BeamcProofs.Top.CutEndToEndSync

open Aeneas Aeneas.Std
open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.BeamToSsa
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.Checker.CutWhole (isSyncCallSite)
open BeamcProofs.RouteB.Checker.FollowCut (lowCut RunFactsRel)
open BeamcProofs.Top
open BeamcProofs.Top.General
open BeamcProofs.Top.ComposeX86
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftFamilySites (ProgramShape)
open BeamcProofs.Top.LiftSyncCaught
open BeamcProofs.Top.CutLiftChainSync
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append VisiblePrefix)
open BeamcProofs.Opt.Extracted

variable {World : Type}

/-- `FollowCut.lowCut` is definitionally identical to `addSyncEdgeAt` guarded by `isSyncCallSite`
over `resumeStep (FullSsa.step runtime code)`. -/
theorem lowCut_eq_addSyncEdgeAt (runtime : Runtime World) (f0Adm : Nat → Nat → Nat → Prop)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (code : FullSsa.Program) :
    lowCut runtime f0Adm drainPrefix code =
      addSyncEdgeAt runtime f0Adm drainPrefix (isSyncCallSite code)
        (resumeStep (FullSsa.step runtime code)) := by
  funext s tr s'
  apply propext
  constructor
  · rintro (h | ⟨hat, rfl, pending, w', hs, rfl⟩)
    · exact .inl h
    · exact .inr ⟨hat, rfl, pending, w', hs, rfl⟩
  · rintro (h | ⟨hat, rfl, pending, w', hs, rfl⟩)
    · exact .inl h
    · exact .inr ⟨hat, rfl, pending, w', hs, rfl⟩

/-- Map a `RelSeg` of `lowCut` to a `RelSeg` of `addSyncEdgeAt` over the stripped resumed step. -/
theorem relSeg_lowCut_strip {runtime : Runtime World} {f0Adm : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {code : FullSsa.Program} {a b : State World} {k : Nat} {tr : Trace}
    (seg : RelSeg (lowCut runtime f0Adm drainPrefix code) a k tr b) :
    RelSeg (addSyncEdgeAt runtime f0Adm drainPrefix (isSyncCallSite code)
      (resumeStep (stripStep (FullSsa.step runtime code)))) a k (tr.map Event.strip) b := by
  induction seg with
  | nil s => exact .nil s
  | @cons x y z n hd tl step rest ih =>
    rw [List.map_append]
    rcases step with base | ⟨hat, rfl, pending, w', hs, rfl⟩
    · refine .cons (.inl ?_) ih
      rw [resumeStep_stripStep]
      exact stripStep_next.mpr ⟨hd, base, rfl⟩
    · exact .cons (.inr ⟨hat, rfl, pending, w', hs, rfl⟩) ih

/-- Map an `EndsUpTo (stepEnds (resumeStep (FullSsa.step ...)))` to its stripped counterpart. -/
theorem endsUpTo_strip {runtime : Runtime World} {code : FullSsa.Program}
    {s : State World} {last : Trace} {final : Final}
    (h : EndsUpTo (fun s last final => CutCompose.low runtime code s = .done last final) s last final) :
    EndsUpTo (stepEnds (resumeStep (stripStep (FullSsa.step runtime code))))
      s (last.map Event.strip) final := by
  obtain ⟨final', hd, eq⟩ := h
  refine ⟨final', ?_, eq⟩
  rw [resumeStep_stripStep]
  exact stripStep_done.mpr ⟨last, hd, rfl⟩

/-- `eraseInternalEvents` commutes with `Event.strip`. -/
theorem eraseInternalEvents_map_strip (tr : Trace) :
    eraseInternalEvents (tr.map Event.strip) = (eraseInternalEvents tr).map Event.strip := by
  induction tr with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | internal tag => simp [eraseInternalEvents, Event.strip, ih]
    | _ => simp [eraseInternalEvents, Event.strip, ih]

/-- Build `NativeRefinesCut` on the lowered program directly from `FirstHopI`, `FirstLocal`,
`RunFactsRel`, and a per-infinite-run positive `RelSeg` chain over `lowCut`. -/
theorem nativeRefinesCut_of_runFactsRel
    {isa : Spec.Mach.LTS} {reds : RedsBackend isa.St}
    {model : NativeModel isa.St World} {obj : Image}
    {i : MachEvInst} {guard : MachEv.State World → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {f0Adm : Nat → Nat → Nat → Prop}
    {lowered : FullSsa.Program}
    {native : EventState isa.St World} {s0 : MachEv.State World} {σ0 : State World}
    (outer : FirstHopI isa reds model obj i guard)
    (rel0 : outer.related native s0 [])
    (rf : RunFactsRel
      (MachEvStep i.arch i.abi i.prog (i.tbl World) model.runtime)
      (Ends i.arch i.abi i.prog (i.tbl World))
      (lowCut model.runtime f0Adm drainPrefix lowered)
      (fun s last final => CutCompose.low model.runtime lowered s = .done last final)
      (fun s => CutCompose.low model.runtime lowered s = .stuck)
      guard (MidStop i.arch i.abi i.prog (i.tbl World)) s0 σ0)
    (hprog : ∀ trace reached, EventPath (stripEdge (NativeEdge isa reds model obj)) native trace reached →
      (∃ events next, stripEdge (NativeEdge isa reds model obj) reached events next) ∨
        (∃ last final, EventFinal model.abi.strip reached last final) ∨
        model.abi.strip.failStopAt reached.cpu ∨
        ∃ e, model.abi.strip.envEndAt reached.cpu reached.world e)
    (hdiv : ∀ states events,
      NativeInfiniteRun (stripEdge (NativeEdge isa reds model obj)) native states events →
      ∃ (s : Nat → State World) (m : Nat → Nat) (y : Nat → Trace),
        s 0 = σ0 ∧ (∀ j, 0 < m j) ∧
        (∀ j, RelSeg (lowCut model.runtime f0Adm drainPrefix lowered) (s j) (m j) (y j) (s (j + 1))) ∧
        ∀ visible, VisiblePrefix (fun j => (y j).map Event.strip) visible ↔
          VisiblePrefix events visible) :
    NativeRefinesCut
      (stripEdge (NativeEdge isa reds model obj))
      model.abi.strip
      native
      (addSyncEdgeAt model.runtime f0Adm drainPrefix (isSyncCallSite lowered)
        (resumeStep (stripStep (FullSsa.step model.runtime lowered))))
      (stepEnds (resumeStep (stripStep (FullSsa.step model.runtime lowered))))
      (fun s tr s' => stripStep (FullSsa.step model.runtime lowered) s = .blocked tr s')
      σ0 := by
  refine nativeRefinesCut_of_chain ?_ ?_ hprog ?_
  · intro trace reached path
    have pathUnstrip : ∃ raw, EventPath (NativeEdge isa reds model obj) native raw reached ∧
        raw.map Event.strip = trace := by
      clear hprog hdiv rf rel0 outer
      induction path with
      | nil => exact ⟨[], .nil _, rfl⟩
      | @step tr r nxt ev p hstep ih =>
        obtain ⟨raw, praw, rfl⟩ := ih
        obtain ⟨evRaw, hs, rfl⟩ := hstep
        exact ⟨raw ++ evRaw, .step praw hs, by rw [List.map_append]⟩
    obtain ⟨raw, praw, rfl⟩ := pathUnstrip
    have outerS := outer.replay praw.toPath rel0
    obtain ⟨n, mtr, t, segM, _, eqM⟩ := outerS
    obtain ⟨k, evs, σ', segS, rest⟩ := rf.emits segM
    refine ⟨k, evs.map Event.strip, σ', relSeg_lowCut_strip segS, ?_⟩
    rw [eraseInternalEvents_map_strip, eraseInternalEvents_map_strip]
    rcases rest with hp | ⟨last, final, hend, hp⟩
    · left
      rw [eqM]
      exact hp.map Event.strip
    · right
      refine ⟨last.map Event.strip, final, endsUpTo_strip hend, ?_⟩
      rw [← List.map_append, eraseInternalEvents_map_strip, eqM]
      exact hp.map Event.strip
  · intro trace reached last final path ended
    have pathUnstrip : ∃ raw, EventPath (NativeEdge isa reds model obj) native raw reached ∧
        raw.map Event.strip = trace := by
      clear hprog hdiv rf rel0 outer ended
      induction path with
      | nil => exact ⟨[], .nil _, rfl⟩
      | @step tr r nxt ev p hstep ih =>
        obtain ⟨raw, praw, rfl⟩ := ih
        obtain ⟨evRaw, hs, rfl⟩ := hstep
        exact ⟨raw ++ evRaw, .step praw hs, by rw [List.map_append]⟩
    obtain ⟨raw, praw, rfl⟩ := pathUnstrip
    obtain ⟨lastRaw, hlast, rfl⟩ := ended
    obtain ⟨n, mtr, t, segM, relM, eqM⟩ := outer.replay praw.toPath rel0
    obtain ⟨m, before, last', t', seg2, endM, eq2⟩ := outer.finished relM hlast
    obtain ⟨k, sBefore, σ', sLast, segS, endS, eqS⟩ := rf.finishes (segM.append seg2) endM
    refine ⟨k, sBefore.map Event.strip, σ', sLast.map Event.strip,
      relSeg_lowCut_strip segS, endsUpTo_strip endS, ?_⟩
    rw [← List.map_append, ← List.map_append,
      eraseInternalEvents_map_strip, eraseInternalEvents_map_strip, eqS]
    simp only [eraseInternalEvents_append, List.append_assoc] at eqM eq2 ⊢
    rw [eqM, eq2]
  · intro states events run
    obtain ⟨s, m, y, h0, hpos, hseg, hvis⟩ := hdiv states events run
    exact ⟨s, m, fun j => (y j).map Event.strip, h0, hpos,
      fun j => relSeg_lowCut_strip (hseg j), hvis⟩

/-- **`Sync`-preserving lift hop** (`Wall 1 A2`): mirror of `LiftHopGeneral.liftHop_of_shape`
producing a guarded `ResumableHopSyncAt` from `FullSsa.step runtime input` to
`LiftGuard.sourceStep runtime real.canonical` using the verified GREEN `Sync` modules. -/
theorem liftHopSyncAt_of_shape (runtime : Runtime World)
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core) (shape : ProgramShape real.beam)
    (atoms : RuntimeAtomsAgree real.link.names runtime)
    (bifs : LiftVisibleExports.BifFirstExactN real.link real.link.names)
    {lifted : LiftSsaExt.Program} {input : FullSsa.Program}
    (linked : LiftSsaExt.program core (linkExternal real.link) real.funTable = some lifted)
    (full : Opt.Extracted.CoreToFullSsa.programExt core (linkExternal real.link) real.funTable = some input)
    {call : BeamcProofs.Opt.FullPassSound.ExportedCall} {process : Process World} {start : State World}
    {s : Point} (boot : SourceBoot real.canonical call process start) (entry : call.entry input = some s)
    (safe : SafeFrom (LiftGuard.sourceStep runtime real.canonical) start)
    (safeCut : ∀ n tr s'',
      RelSeg (addSyncEdge runtime commutes drainPrefix
        (resumeStep (LiftGuard.sourceStep runtime (LiftIndirect.foldClosureTails real.tailSites real.canonical))))
        start n tr s'' →
      LiftGuard.sourceStep runtime (LiftIndirect.foldClosureTails real.tailSites real.canonical) s'' ≠ .stuck)
    {canSyncIn : State World → Prop}
    (hcsMid : ∀ (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted)
        (State.initial s process call.args) _ _)
      (quiet : eraseInternalEvents _ = [])
      (covered : JoinedCoveredSync runtime commutes drainPrefix core
        (LiftIndirect.foldClosureTails real.tailSites real.canonical) lifted start _ _),
      ∀ {t u},
        (Classical.choice (LiftProjectStep.projectHopSync (commutes := commutes)
          (drainPrefix := drainPrefix) runtime linked full s process call.args)).hop.sim.related t u →
        canSyncIn t → canSyncOfSync prefixSteps quiet covered u) :
    Nonempty (ResumableHopSyncAt runtime commutes drainPrefix canSyncIn (fun _ => True)
      (FullSsa.step runtime input) (LiftGuard.sourceStep runtime real.canonical)
      (State.initial s process call.args) start) := by
  letI : LiftMixed.ProgOf core := real.progOf
  have setting : Setting runtime core real lifted real.folded := ⟨linked, rfl, atoms, rfl⟩
  have safeFold : SafeFrom (LiftGuard.sourceStep runtime real.folded) start := by
    let fold := Classical.choice (LiftTailSource.folded_resumableHop_sync (commutes := commutes)
      (drainPrefix := drainPrefix) runtime real.tailSites real.canonical start)
    exact fold.hop.safe safe
  obtain ⟨prefixEvents, landed, prefixSteps, quiet, agreement⟩ :=
    LiftEntryAgree.entry_agree_all runtime core real lifted real.folded setting shape bifs input full
      call process start s boot entry safeFold
  have clean : LiftCleanEntry.CleanEntry start := by
    obtain ⟨_, _, rfl⟩ := boot
    exact LiftCleanEntry.cleanEntry_initial _ _ _
  have exported : LiftCleanEntry.TabledEntry real.folded start := by
    obtain ⟨_, ⟨_, found⟩, rfl⟩ := boot
    exact LiftEntryAgree.tabledEntry_of_export real.folded found
  have covered := joinedCoveredSync_of_entry setting shape bifs clean exported safeFold safeCut agreement
  let mid := midHopSyncAt_of_sync prefixSteps quiet covered (fun _ _ => trivial)
  exact liftHopSyncAt_of_mid runtime real.tailSites real.canonical linked full s process call.args start
    (fun _ _ => trivial) (hcsMid prefixSteps quiet covered) mid

end BeamcProofs.Top.CutEndToEndSync
