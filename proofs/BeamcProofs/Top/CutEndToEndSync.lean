import BeamcProofs.Top.CutSelHopSync
import BeamcProofs.Top.CutStmtSync
import BeamcProofs.Top.SyncRefines
import BeamcProofs.Top.LiftSyncCaught
import BeamcProofs.Top.LiftCoverageFamilies
import BeamcProofs.Top.LiftEntryAgree
import BeamcProofs.Top.LiftHopGeneral
import BeamcProofs.Top.ComposeX86Narrow
import BeamcProofs.Sim.SsaToMach.LowerRtReductionTrace
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideStepExt

/-!
# CUT-route end-to-end Sync assembly helpers (`Wall 1 A2`)

Bridges the verified GREEN modules without modifying `Stmt.endToEndStrict` or `OpenObligations`:

* `lowCut_eq_addSyncEdgeAt`: `FollowCut.lowCut` equals `addSyncEdgeAt` guarded by `isSyncCallSite`
  over `resumeStep (FullSsa.step runtime code)`.
* `relSeg_lowCut_strip`: strips events along any `RelSeg (lowCut ...)` into
  `RelSeg (addSyncEdgeAt ... (isSyncCallSite code) (resumeStep (stripStep (FullSsa.step ...))))`.
* `nativeRefinesCut_of_runFactsRel`: turns `FirstHopI`, `RunFactsRel`, and a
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
open BeamcProofs.Sim.F0 (MidStop)
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.Checker.CutWhole (isSyncCallSite)
open BeamcProofs.RouteB.Checker.FollowCut (lowCut)
open BeamcProofs.RouteB.Checker.FollowCutRuns (RunFactsRel)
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
    {code : FullSsa.Program} {a b : FullMachine.State World} {k : Nat} {tr : Trace}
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

/-- Map an `EndsUpTo` over unstripped `CutCompose.low` to `stepEnds` over the stripped resumed step. -/
theorem endsUpTo_strip {runtime : Runtime World} {code : FullSsa.Program}
    {s : FullMachine.State World} {last : Trace} {final : Final}
    (h : EndsUpTo (fun s last final => CutCompose.low runtime code s = .done last final) s last final) :
    stepEnds (resumeStep (stripStep (FullSsa.step runtime code)))
      s (last.map Event.strip) final.strip := by
  obtain ⟨last', final', hd, hlast, hfinal⟩ := h
  change resumeStep (stripStep (FullSsa.step runtime code)) s = .done (last.map Event.strip) final.strip
  rw [resumeStep_stripStep, hlast, hfinal]
  exact stripStep_done.mpr ⟨last', final', hd, rfl, rfl⟩

/-- Unstrip a `RelSeg` through `outer : FirstHopI` directly into a `RelSeg` of `MachEvStep`. -/
private theorem relSeg_unstrip_of_eventPath {S : Type} {edge : S → Trace → S → Prop}
    {a b : S} {trace : Trace} (path : EventPath (stripEdge edge) a trace b) :
    ∃ k raw, RelSeg edge a k raw b ∧ raw.map Event.strip = trace := by
  induction path with
  | refl s => exact ⟨0, [], .nil s, rfl⟩
  | step hstep _ ih =>
    obtain ⟨evRaw, hs, rfl⟩ := hstep
    obtain ⟨k, raw, seg, rfl⟩ := ih
    exact ⟨k + 1, evRaw ++ raw, .cons hs seg, by rw [List.map_append]⟩

/-- Unstrip a `RelSeg` through `outer : FirstHopI` directly into a `RelSeg` of `MachEvStep`. -/
private theorem replay_relSeg {M S : Type} {e1 : M → Trace → M → Prop} {f1 : M → Trace → Final → Prop}
    {e2 : S → Trace → S → Prop} {f2 : S → Trace → Final → Prop}
    {guard : S → Prop} (sim : RankedSimulationRel e1 f1 e2 f2 guard)
    {s0 : S} (hg : ∀ {n tr t}, RelSeg e2 s0 n tr t → guard t)
    {m m' : M} {s : S} {k n0 : Nat} {tr tr0 : Trace} {owed : Trace}
    (reach : RelSeg e2 s0 n0 tr0 s)
    (seg : RelSeg e1 m k tr m') (rel : sim.related m s owed) :
    ∃ n raw s' owed', RelSeg e2 s n raw s' ∧ sim.related m' s' owed' ∧
      eraseInternalEvents (owed ++ tr) = eraseInternalEvents (raw ++ owed') := by
  induction seg generalizing s n0 tr0 owed with
  | nil _ => exact ⟨0, [], s, owed, .nil s, rel, by simp⟩
  | @cons x y z len hd tl step rest ih =>
    obtain ⟨n1, raw1, s1, owed1, seg1, rel1, eq1, _⟩ := sim.continuing rel (hg reach) step
    obtain ⟨n2, raw2, s2, owed2, seg2, rel2, eq2⟩ := ih (reach.append seg1) rel1
    refine ⟨n1 + n2, raw1 ++ raw2, s2, owed2, seg1.append seg2, rel2, ?_⟩
    rw [← List.append_assoc, eraseInternalEvents_append, eq1,
      ← eraseInternalEvents_append, List.append_assoc, eraseInternalEvents_append, eq2]
    simp only [eraseInternalEvents_append, List.append_assoc]

/-- Build `NativeRefinesCut` on the lowered program directly from `FirstHopI`, `RunFactsRel`,
and a per-infinite-run positive `RelSeg` chain over `lowCut`. -/
theorem nativeRefinesCut_of_runFactsRel
    {isa : Spec.Mach.LTS} {reds : RedsBackend isa.St}
    {model : NativeModel isa.St World} {obj : Image}
    {i : MachEvInst} {guard : MachEv.State World → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {f0Adm : Nat → Nat → Nat → Prop}
    {lowered : FullSsa.Program}
    {native : EventState isa.St World} {s0 : MachEv.State World} {σ0 : FullMachine.State World}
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
      ∃ (s : Nat → FullMachine.State World) (m : Nat → Nat) (y : Nat → Trace),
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
    obtain ⟨_, raw, segN, rfl⟩ := relSeg_unstrip_of_eventPath path
    obtain ⟨n, mtr, t, owed, segM, relM, eqM⟩ := replay_relSeg outer rf.guarded (.nil s0) segN rel0
    obtain ⟨n', more, t', segM2, restM⟩ := outer.realized relM (rf.guarded segM)
    have hraw_eq : eraseInternalEvents raw = eraseInternalEvents mtr ++ eraseInternalEvents owed := by
      simpa only [List.nil_append, eraseInternalEvents_append] using eqM
    rcases restM with hcov | ⟨lastM, finalM, hendM, hcov⟩
    · obtain ⟨k, evs, σ', segS, rest⟩ := rf.emits (segM.append segM2)
      have hpre : eraseInternalEvents raw <+: eraseInternalEvents (mtr ++ more) := by
        rw [hraw_eq, eraseInternalEvents_append]
        exact (List.prefix_append_right_inj _).mpr hcov
      refine ⟨k, evs.map Event.strip, σ', relSeg_lowCut_strip segS, ?_⟩
      rcases rest with hp | ⟨last, final, hend, hp⟩
      · left
        rw [eraseInternalEvents_map_strip, eraseInternalEvents_map_strip]
        exact (hpre.trans hp).map Event.strip
      · right
        refine ⟨last.map Event.strip, final.strip, endsUpTo_strip hend, ?_⟩
        rw [← List.map_append, eraseInternalEvents_map_strip, eraseInternalEvents_map_strip]
        exact (hpre.trans hp).map Event.strip
    · obtain ⟨lastM', finalM', hendExact, hlastM, _⟩ := hendM
      obtain ⟨k, before, σ', last, segS, endS, eqS⟩ := rf.finishes (segM.append segM2) hendExact
      have hlastStrip : (eraseInternalEvents lastM).map Event.strip = (eraseInternalEvents lastM').map Event.strip := by
        rw [← eraseInternalEvents_map_strip, ← eraseInternalEvents_map_strip, hlastM]
      have hpre : eraseInternalEvents raw <+: eraseInternalEvents (mtr ++ (more ++ lastM)) := by
        rw [hraw_eq, eraseInternalEvents_append]
        exact (List.prefix_append_right_inj _).mpr hcov
      refine ⟨k, before.map Event.strip, σ', relSeg_lowCut_strip segS, .inr ⟨last.map Event.strip, finalM'.strip,
        endsUpTo_strip endS, ?_⟩⟩
      rw [← List.map_append, eraseInternalEvents_map_strip, eraseInternalEvents_map_strip, eqS]
      have hpreStrip : (eraseInternalEvents raw).map Event.strip <+:
          (eraseInternalEvents ((mtr ++ more) ++ lastM)).map Event.strip := by
        rw [List.append_assoc]
        exact hpre.map Event.strip
      have heqStrip : (eraseInternalEvents ((mtr ++ more) ++ lastM)).map Event.strip =
          (eraseInternalEvents ((mtr ++ more) ++ lastM')).map Event.strip := by
        simp only [eraseInternalEvents_append, List.map_append, hlastStrip]
      rw [heqStrip] at hpreStrip
      exact hpreStrip
  · intro trace reached last final path ended
    obtain ⟨_, raw, segN, rfl⟩ := relSeg_unstrip_of_eventPath path
    rw [eventFinal_strip] at ended
    obtain ⟨lastRaw, finalRaw, hendN, rfl, rfl⟩ := ended
    obtain ⟨n, mtr, t, owed, segM, relM, eqM⟩ := replay_relSeg outer rf.guarded (.nil s0) segN rel0
    obtain ⟨m, before, t', last', seg2, endM, eq2⟩ := outer.finished relM (rf.guarded segM) hendN
    obtain ⟨lastM', finalM', endExact, hlastM, hfinalM⟩ := endM
    obtain ⟨k, sBefore, σ', sLast, segS, endS, eqS⟩ := rf.finishes (segM.append seg2) endExact
    refine ⟨k, sBefore.map Event.strip, σ', sLast.map Event.strip,
      relSeg_lowCut_strip segS, ?_, ?_⟩
    · have hstrip := endsUpTo_strip endS
      rwa [← hfinalM] at hstrip
    · rw [← List.map_append, ← List.map_append,
        eraseInternalEvents_map_strip, eraseInternalEvents_map_strip, eqS]
      have hlastStrip : (eraseInternalEvents last').map Event.strip = (eraseInternalEvents lastM').map Event.strip := by
        rw [← eraseInternalEvents_map_strip, ← eraseInternalEvents_map_strip, hlastM]
      have hsum : eraseInternalEvents (mtr ++ before ++ last') = eraseInternalEvents (raw ++ lastRaw) := by
        simp only [List.nil_append, eraseInternalEvents_append, List.append_assoc] at eqM eq2 ⊢
        rw [eq2, eqM, List.append_assoc]
      calc (eraseInternalEvents (mtr ++ before ++ lastM')).map Event.strip
          = ((eraseInternalEvents mtr ++ eraseInternalEvents before) ++ eraseInternalEvents lastM').map Event.strip := by
              simp only [eraseInternalEvents_append]
        _ = (eraseInternalEvents mtr ++ eraseInternalEvents before).map Event.strip ++ (eraseInternalEvents lastM').map Event.strip :=
              List.map_append ..
        _ = (eraseInternalEvents mtr ++ eraseInternalEvents before).map Event.strip ++ (eraseInternalEvents last').map Event.strip := by
              rw [hlastStrip]
        _ = (eraseInternalEvents (mtr ++ before ++ last')).map Event.strip := by
              rw [← List.map_append]; simp only [eraseInternalEvents_append]
        _ = (eraseInternalEvents (raw ++ lastRaw)).map Event.strip := by
              rw [hsum]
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
    {call : BeamcProofs.Opt.FullPassSound.ExportedCall} {process : Process World}
    {start : FullMachine.State World} {s : Point}
    (boot : SourceBoot real.canonical call process start) (entry : call.entry input = some s)
    (safe : SafeFrom (LiftGuard.sourceStep runtime real.canonical) start)
    (safeCut : ∀ n tr s'',
      RelSeg (addSyncEdge runtime commutes drainPrefix
        (resumeStep (LiftGuard.sourceStep runtime (LiftIndirect.foldClosureTails real.tailSites real.canonical))))
        start n tr s'' →
      LiftGuard.sourceStep runtime (LiftIndirect.foldClosureTails real.tailSites real.canonical) s'' ≠ .stuck)
    {canSyncIn : FullMachine.State World → Prop}
    (hcsMid : ∀ (prefixEvents : Trace) (landed : FullMachine.State World)
      (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted)
        (FullMachine.State.initial s process call.args) prefixEvents landed)
      (quiet : eraseInternalEvents prefixEvents = [])
      (covered : @JoinedCoveredSync World runtime commutes drainPrefix core real.progOf
        (LiftIndirect.foldClosureTails real.tailSites real.canonical) lifted start landed
        (fun a b => @LiftMixed.StatesAgree World core real.progOf lifted a b ∨
          @LiftReceiveWait.WaitPair World runtime
            (LiftIndirect.foldClosureTails real.tailSites real.canonical) lifted core real.progOf a b)),
      ∀ {t u},
        (Classical.choice (LiftProjectStep.projectHopSync (commutes := commutes)
          (drainPrefix := drainPrefix) runtime linked full s process call.args)).hop.sim.related t u →
        canSyncIn t → @canSyncOfSync World runtime commutes drainPrefix core real.progOf
          (LiftIndirect.foldClosureTails real.tailSites real.canonical) lifted
          start (FullMachine.State.initial s process call.args) landed
          (fun a b => @LiftReceiveWait.WaitPair World runtime
            (LiftIndirect.foldClosureTails real.tailSites real.canonical) lifted core real.progOf a b)
          prefixEvents prefixSteps quiet covered u) :
    Nonempty (ResumableHopSyncAt runtime commutes drainPrefix canSyncIn (fun _ => True)
      (FullSsa.step runtime input) (LiftGuard.sourceStep runtime real.canonical)
      (FullMachine.State.initial s process call.args) start) := by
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
    obtain ⟨_, exported, rfl⟩ := boot
    exact LiftCleanEntry.tabledEntry_boot real exported
  have covered := joinedCoveredSync_of_entry setting shape bifs clean exported safeFold safeCut agreement
  let mid := midHopSyncAt_of_sync prefixSteps quiet covered (fun _ _ => trivial)
  exact liftHopSyncAt_of_mid runtime real.tailSites real.canonical linked full s process call.args start
    (fun _ _ => trivial) (hcsMid prefixEvents landed prefixSteps quiet covered) mid

/-- **Eliminate `hsusp` completely** when the lowered `NativeRefinesCut` comes from
`nativeRefinesCut_of_chain` (its `diverges` branch is always an infinite run `.inl`, never `.inr`). -/
theorem refinesCut_of_chain_and_hop {isa : Spec.Mach.LTS} {reds : RedsBackend isa.St}
    (model : NativeModel isa.St World) (obj : Image)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    {canSyncLow canSyncSrc : FullMachine.State World → Prop}
    {lowered : FullSsa.Program} {source : BeamToSsa.LiftGuard.SourceProgram}
    {native : EventState isa.St World} {lowStart srcStart : FullMachine.State World}
    (hpref : ∀ trace reached, EventPath (stripEdge (NativeEdge isa reds model obj)) native trace reached →
      ∃ k events s',
        RelSeg (addSyncEdgeAt model.runtime (CutStmtSync.commutesOf model.link.names) drainPrefix canSyncLow
          (resumeStep (stripStep (FullSsa.step model.runtime lowered)))) lowStart k events s' ∧
        (eraseInternalEvents trace <+: eraseInternalEvents events ∨
         ∃ last final,
           stepEnds (resumeStep (stripStep (FullSsa.step model.runtime lowered))) s' last final ∧
           eraseInternalEvents trace <+: eraseInternalEvents (events ++ last)))
    (hterm : ∀ trace reached last final, EventPath (stripEdge (NativeEdge isa reds model obj)) native trace reached →
      EventFinal model.abi.strip reached last final →
      ∃ k before s' last',
        RelSeg (addSyncEdgeAt model.runtime (CutStmtSync.commutesOf model.link.names) drainPrefix canSyncLow
          (resumeStep (stripStep (FullSsa.step model.runtime lowered)))) lowStart k before s' ∧
        stepEnds (resumeStep (stripStep (FullSsa.step model.runtime lowered))) s' last' final ∧
        eraseInternalEvents (before ++ last') = eraseInternalEvents (trace ++ last))
    (hprog : ∀ trace reached, EventPath (stripEdge (NativeEdge isa reds model obj)) native trace reached →
      (∃ events next, stripEdge (NativeEdge isa reds model obj) reached events next) ∨
        (∃ last final, EventFinal model.abi.strip reached last final) ∨
        model.abi.strip.failStopAt reached.cpu ∨
        ∃ e, model.abi.strip.envEndAt reached.cpu reached.world e)
    (hdiv : ∀ states events, NativeInfiniteRun (stripEdge (NativeEdge isa reds model obj)) native states events →
      ∃ (s : Nat → FullMachine.State World) (m : Nat → Nat) (y : Nat → Trace),
        s 0 = lowStart ∧ (∀ j, 0 < m j) ∧
        (∀ j, RelSeg (addSyncEdgeAt model.runtime (CutStmtSync.commutesOf model.link.names) drainPrefix canSyncLow
          (resumeStep (stripStep (FullSsa.step model.runtime lowered)))) (s j) (m j) (y j) (s (j + 1))) ∧
        ∀ visible, VisiblePrefix y visible ↔ VisiblePrefix events visible)
    (hop : SafeHopSyncAt model.runtime (CutStmtSync.commutesOf model.link.names) drainPrefix
      canSyncLow canSyncSrc
      (FullSsa.step model.runtime lowered)
      (BeamToSsa.LiftGuard.sourceStep model.runtime source)
      lowStart srcStart)
    (safe : SafeFromCut (sourceStepCutResumed model.runtime model.link.names drainPrefix source)
      (BeamToSsa.LiftGuard.sourceStep model.runtime source) srcStart) :
    NativeRefinesCut
      (stripEdge (NativeEdge isa reds model obj))
      model.abi.strip
      native
      (sourceStepCutResumed model.runtime model.link.names drainPrefix source)
      (sourceDoneCut model.runtime source)
      (fun s tr s' => stripStep (BeamToSsa.LiftGuard.sourceStep model.runtime source) s = .blocked tr s')
      srcStart := by
  have safeSrc : ∀ n tr s,
      RelSeg (addSyncEdgeAt model.runtime (CutStmtSync.commutesOf model.link.names) drainPrefix canSyncSrc
        (resumeStep (BeamToSsa.LiftGuard.sourceStep model.runtime source))) srcStart n tr s →
      BeamToSsa.LiftGuard.sourceStep model.runtime source s ≠ .stuck := by
    intro n tr s seg
    have go : ∀ {a b : FullMachine.State World} {m : Nat} {t : Trace},
        RelSeg (addSyncEdgeAt model.runtime (CutStmtSync.commutesOf model.link.names) drainPrefix canSyncSrc
          (resumeStep (BeamToSsa.LiftGuard.sourceStep model.runtime source))) a m t b →
        RelSeg (addSyncEdge model.runtime (CutStmtSync.commutesOf model.link.names) drainPrefix
          (resumeStep (stripStep (BeamToSsa.LiftGuard.sourceStep model.runtime source)))) a m
          (t.map Event.strip) b := by
      intro a b m t hs
      induction hs with
      | nil => exact .nil _
      | @cons x y z len hd tl step rest ih =>
        rw [List.map_append]
        rcases step with base | ⟨_, rfl, pending, w', hsync, rfl⟩
        · refine .cons (.inl ?_) ih
          rw [resumeStep_stripStep]
          exact stripStep_next.mpr ⟨hd, base, rfl⟩
        · refine .cons (.inr ⟨rfl, pending, w', hsync, rfl⟩) ih
    have segCut : RelSeg (sourceStepCutResumed model.runtime model.link.names drainPrefix source)
        srcStart n (tr.map Event.strip) s := by
      rw [sourceStepCutResumed_eq_addSyncEdge]
      exact go seg
    exact safe n (tr.map Event.strip) s segCut
  obtain ⟨hs⟩ := hop safeSrc
  have hs' := hs.strip
  have composed : NativeRefinesCut
      (stripEdge (NativeEdge isa reds model obj))
      model.abi.strip
      native
      (addSyncEdgeAt model.runtime (CutStmtSync.commutesOf model.link.names) drainPrefix canSyncSrc
        (resumeStep (stripStep (BeamToSsa.LiftGuard.sourceStep model.runtime source))))
      (stepEnds (resumeStep (stripStep (BeamToSsa.LiftGuard.sourceStep model.runtime source))))
      (fun s tr s' => stripStep (BeamToSsa.LiftGuard.sourceStep model.runtime source) s = .blocked tr s')
      srcStart :=
    { prefixes := fun trace reached path => by
        obtain ⟨k, events, t', seg, hrest⟩ := hpref trace reached path
        obtain ⟨k', srcTr, s', seg', rel', eq⟩ := hs'.replay seg hs'.hop.initial
        rcases hrest with hp | ⟨last, final, done, hp⟩
        · exact ⟨k', srcTr, s', seg', .inl (by rwa [eq])⟩
        · obtain ⟨m, before, last', s'', seg2, done', eq2⟩ := hs'.hop.sim.finished rel' done
          refine ⟨k' + m, srcTr ++ before, s'', seg'.append seg2.toAddSyncEdgeAt,
            .inr ⟨last', final, done', ?_⟩⟩
          simp only [eraseInternalEvents_append, List.append_assoc] at eq eq2 hp ⊢
          rwa [eq, eq2]
      terminal := fun trace reached last final path ended => by
        obtain ⟨k, before, t', last', seg, done, eq⟩ := hterm trace reached last final path ended
        obtain ⟨k', srcTr, s', seg', rel', eq1⟩ := hs'.replay seg hs'.hop.initial
        obtain ⟨m, srcMid, srcLast, s'', seg2, done', eq2⟩ := hs'.hop.sim.finished rel' done
        refine ⟨k' + m, srcTr ++ srcMid, s'', srcLast, seg'.append seg2.toAddSyncEdgeAt, done', ?_⟩
        simp only [eraseInternalEvents_append, List.append_assoc] at eq eq1 eq2 ⊢
        rw [eq1, eq2, eq]
      progress := hprog
      diverges := fun states events run => by
        obtain ⟨s, m, y, h0, hpos, hseg, hvis⟩ := hdiv states events run
        obtain ⟨os, oe, ⟨hos0, hstep⟩, hvis'⟩ := relInfiniteRun_of_pos_chain s m y h0 hpos hseg
        obtain ⟨ss, se, hs0, hss, hvis''⟩ := replay_infinite_syncAt hs' os oe hos0 hstep
        exact .inl ⟨ss, se, ⟨hs0, hss⟩, fun visible => ((hvis'' visible).trans (hvis' visible)).trans (hvis visible)⟩ }
  exact NativeRefinesCut.congr_srcEdge
    (sourceStepCutResumed_eq_addSyncEdge model.runtime model.link.names drainPrefix source).symm
    (NativeRefinesCut.mono_srcEdge addSyncEdgeAt_le_addSyncEdge composed)

/-- `LiftProjectStep.projectState` only rewrites saved stack frames, leaving `currentModule` and
`frame.point.pc` unchanged, so `isSyncCallSite` is strictly preserved (`Iff.rfl`). -/
theorem isSyncCallSite_projectState_iff (p : LiftSsaExt.Program) (code : FullSsa.Program)
    (s : FullMachine.State World) :
    isSyncCallSite code (LiftProjectStep.projectState p s) ↔ isSyncCallSite code s :=
  Iff.rfl

/-- `isSyncCallSite` is invariant under replacing `s.process` (it inspects only `currentModule`
and `frame.point.pc`). -/
theorem isSyncCallSite_with_process (code : FullSsa.Program) (s : FullMachine.State World)
    (q : Process World) :
    isSyncCallSite code { s with process := q } ↔ isSyncCallSite code s :=
  Iff.rfl

/-- On an `isSyncCallSite`, `FullSsa.step` matches one of the five call constructors; it is never
a `recvWait` setup instruction. -/
theorem isSyncCallSite_block_cases {code : FullSsa.Program} {s : FullMachine.State World}
    (h : isSyncCallSite code s) :
    (∃ fn args dst cont ty, (code.blocks s.currentModule)[s.frame.point.pc]? = some (.prim ⟨.callBif fn args, dst, cont, ty⟩)) ∨
    (∃ m fn args cont, (code.blocks s.currentModule)[s.frame.point.pc]? = some (.control (.callImport m fn args cont))) ∨
    (∃ m fn args cont, (code.blocks s.currentModule)[s.frame.point.pc]? = some (.control (.callApply m fn args cont))) ∨
    (∃ fn args cont, (code.blocks s.currentModule)[s.frame.point.pc]? = some (.control (.callClosure fn args cont))) ∨
    (∃ a b, (code.blocks s.currentModule)[s.frame.point.pc]? = some (.ext (.caughtCall a b))) := by
  unfold isSyncCallSite at h
  cases hk : (code.blocks s.currentModule)[s.frame.point.pc]? with
  | none => simp [hk] at h
  | some blk =>
    rw [hk] at h
    cases blk with
    | prim p =>
      cases p with
      | mk op a b c =>
        cases op <;> simp at h
        exact .inl ⟨_, _, _, _, _, rfl⟩
    | control c =>
      cases c <;> simp at h
      · exact .inr (.inl ⟨_, _, _, _, rfl⟩)
      · exact .inr (.inr (.inr (.inl ⟨_, _, _, rfl⟩)))
      · exact .inr (.inr (.inl ⟨_, _, _, _, rfl⟩))
    | ext e =>
      cases e <;> simp at h
      exact .inr (.inr (.inr (.inr ⟨_, _, rfl⟩)))

/-- A `WaitPair` target state always fetches `.recvWaitForever` or `.recvWait`, never a call
constructor (`callBif`, `callImport`, `callApply`, `callClosure`, `caughtCall`). -/
theorem not_waitPair_of_fetch_call
    {runtime : Runtime World} {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {s r : FullMachine.State World}
    (hcall : program.fetch r.frame.point ≠ some .recvWaitForever ∧
      ∀ v to_, program.fetch r.frame.point ≠ some (.recvWait v to_))
    (wp : LiftReceiveWait.WaitPair runtime source program core s r) : False := by
  obtain @⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, atWait⟩ := wp
  rcases atWait with h | ⟨v, to_, h⟩
  · exact hcall.1 h
  · exact hcall.2 v to_ h

/-- A `WaitPair` target state always fetches `.recvWaitForever` or `.recvWait`, whose vertical
projection in `LiftVertical.project program` is never an `isSyncCallSite`. -/
theorem not_waitPair_of_isSyncCallSite_project
    {runtime : Runtime World} {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {s r : FullMachine.State World}
    (hsync : isSyncCallSite (LiftVertical.project program) r)
    (wp : LiftReceiveWait.WaitPair runtime source program core s r) : False := by
  refine not_waitPair_of_fetch_call ⟨?_, ?_⟩ wp
  · intro hfetch
    cases program with
    | reference code =>
      simp [LiftSsaExt.Program.fetch] at hfetch
    | extended tables blocks =>
      simp only [LiftSsaExt.Program.fetch] at hfetch
      unfold isSyncCallSite LiftVertical.project at hsync
      have hidx : ((blocks r.frame.point.modAtom).mapIdx (LiftVertical.projectRow (blocks r.frame.point.modAtom)))[r.frame.point.pc]? =
          some (LiftVertical.projectRow (blocks r.frame.point.modAtom) r.frame.point.pc .recvWaitForever) := by
        rw [Array.getElem?_mapIdx, hfetch]; rfl
      change match ((blocks r.frame.point.modAtom).mapIdx (LiftVertical.projectRow (blocks r.frame.point.modAtom)))[r.frame.point.pc]? with
        | some (.prim ⟨.callBif _ _, _, _, _⟩)
        | some (.control (.callImport _ _ _ _))
        | some (.control (.callApply _ _ _ _))
        | some (.control (.callClosure _ _ _))
        | some (.ext (.caughtCall _ _)) => True
        | _ => False at hsync
      rw [hidx] at hsync
      unfold LiftVertical.projectRow LiftVertical.rowOf LiftVertical.lowerBlock LiftVertical.extRow at hsync
      cases hres : LiftVertical.resumeOf (blocks r.frame.point.modAtom)[r.frame.point.pc + 1]? <;>
        simp [hres] at hsync
  · intro v to_ hfetch
    cases program with
    | reference code =>
      simp [LiftSsaExt.Program.fetch] at hfetch
    | extended tables blocks =>
      simp only [LiftSsaExt.Program.fetch] at hfetch
      unfold isSyncCallSite LiftVertical.project at hsync
      have hidx : ((blocks r.frame.point.modAtom).mapIdx (LiftVertical.projectRow (blocks r.frame.point.modAtom)))[r.frame.point.pc]? =
          some (LiftVertical.projectRow (blocks r.frame.point.modAtom) r.frame.point.pc (.recvWait v to_)) := by
        rw [Array.getElem?_mapIdx, hfetch]; rfl
      change match ((blocks r.frame.point.modAtom).mapIdx (LiftVertical.projectRow (blocks r.frame.point.modAtom)))[r.frame.point.pc]? with
        | some (.prim ⟨.callBif _ _, _, _, _⟩)
        | some (.control (.callImport _ _ _ _))
        | some (.control (.callApply _ _ _ _))
        | some (.control (.callClosure _ _ _))
        | some (.ext (.caughtCall _ _)) => True
        | _ => False at hsync
      rw [hidx] at hsync
      unfold LiftVertical.projectRow LiftVertical.rowOf LiftVertical.lowerBlock LiftVertical.extRow at hsync
      cases hres : LiftVertical.resumeOf (blocks r.frame.point.modAtom)[r.frame.point.pc + 1]? <;>
        simp [hres] at hsync

/-- `Opt.FullPassSound.rewriteBlock` preserves `isSyncCallSite` constructors identically. -/
theorem isSyncCallSite_rewriteBlock_iff (loc : Nat → Nat) (use : FullSsa.Operand → FullSsa.Operand)
    (blk : FullSsa.Block) :
    (match Opt.FullPassSound.rewriteBlock loc use blk with
      | .prim ⟨.callBif _ _, _, _, _⟩
      | .control (.callImport _ _ _ _)
      | .control (.callApply _ _ _ _)
      | .control (.callClosure _ _ _)
      | .ext (.caughtCall _ _) => True
      | _ => False) ↔
    (match blk with
      | .prim ⟨.callBif _ _, _, _, _⟩
      | .control (.callImport _ _ _ _)
      | .control (.callApply _ _ _ _)
      | .control (.callClosure _ _ _)
      | .ext (.caughtCall _ _) => True
      | _ => False) := by
  cases blk with
  | prim p =>
    cases p with
    | mk op a b c => cases op <;> simp [Opt.FullPassSound.rewriteBlock]
  | control c =>
    cases c <;> exact Iff.rfl
  | ext e =>
    cases e <;> simp [Opt.FullPassSound.rewriteBlock, FullSsa.ExtBlock.relocate]

/-- An `isSyncCallSite` is never an `ErasableCheck`, so `RemovesOnlyChecks` retains it. -/
theorem retained_of_isSyncCallSite
    {retained : Nat → Nat → Bool} {program : FullSsa.Program}
    (safe : Sim.SsaToMach.LowerRtReductionTrace.RemovesOnlyChecks retained program)
    {s : FullMachine.State World} (hs : isSyncCallSite program s) :
    retained s.currentModule s.frame.point.pc = true := by
  cases h : retained s.currentModule s.frame.point.pc with
  | true => rfl
  | false =>
    obtain ⟨blk, hblk, her⟩ := safe _ _ h
    unfold isSyncCallSite at hs
    rw [hblk] at hs
    cases her <;> simp at hs

/-- On any retained position, `LowerRtReductionTrace.compact` strictly preserves `isSyncCallSite`
under `(LowerRtReductionTrace.layout retained).state`. -/
theorem isSyncCallSite_compact_of_retained
    {retained : Nat → Nat → Bool} {program : FullSsa.Program}
    {s : FullMachine.State World}
    (hret : retained s.currentModule s.frame.point.pc = true) :
    isSyncCallSite (Sim.SsaToMach.LowerRtReductionTrace.compact retained program)
      ((Sim.SsaToMach.LowerRtReductionTrace.layout retained).state s) ↔ isSyncCallSite program s := by
  have hlook := Opt.FullPassSound.Compaction.apply_lookup retained (fun _ _ => id) program
    s.currentModule s.frame.point.pc hret
  unfold isSyncCallSite Sim.SsaToMach.LowerRtReductionTrace.compact Sim.SsaToMach.LowerRtReductionTrace.layout
  simp only [Opt.FullPassSound.PcLayout.state, Opt.FullPassSound.PcLayout.frame,
    Opt.FullPassSound.PcLayout.point]
  dsimp only [FullMachine.State.currentModule] at hlook ⊢
  rw [hlook]
  cases hblk : (program.blocks s.frame.point.modAtom)[s.frame.point.pc]? with
  | none => exact Iff.rfl
  | some blk =>
    cases blk with
    | prim p => cases p with | mk op _ _ _ => cases op <;> exact Iff.rfl
    | control c => cases c <;> exact Iff.rfl
    | ext e => cases e <;> exact Iff.rfl

/-- `RemovesOnlyChecks` implies `isSyncCallSite` is preserved forward into `compact`. -/
theorem isSyncCallSite_compact_of_sync
    {retained : Nat → Nat → Bool} {program : FullSsa.Program}
    (safe : Sim.SsaToMach.LowerRtReductionTrace.RemovesOnlyChecks retained program)
    {s : FullMachine.State World} (hs : isSyncCallSite program s) :
    isSyncCallSite (Sim.SsaToMach.LowerRtReductionTrace.compact retained program)
      ((Sim.SsaToMach.LowerRtReductionTrace.layout retained).state s) :=
  (isSyncCallSite_compact_of_retained (retained_of_isSyncCallSite safe hs)).mpr hs

/-- `isSyncCallSite` propagates through any `compactHopSync` step (`target → compact → source`)
when `s` is at a retained position of `sourceKeep`. -/
theorem isSyncCallSite_compact_fwd_bwd
    {source target : FullSsa.Program}
    {sourceKeep targetKeep : Nat → Nat → Bool}
    (targetSafe : Sim.SsaToMach.LowerRtReductionTrace.RemovesOnlyChecks targetKeep target)
    (code : Sim.SsaToMach.LowerRtReductionTrace.compact targetKeep target =
      Sim.SsaToMach.LowerRtReductionTrace.compact sourceKeep source)
    {t s : FullMachine.State World}
    (hretS : sourceKeep s.currentModule s.frame.point.pc = true)
    (hrel : (Sim.SsaToMach.LowerRtReductionTrace.layout targetKeep).state
        (Opt.FullPassSound.Licm.withBudget t 0) =
      (Sim.SsaToMach.LowerRtReductionTrace.layout sourceKeep).state
        (Opt.FullPassSound.Licm.withBudget s 0))
    (hs : isSyncCallSite target t) :
    isSyncCallSite source s := by
  have h1 := isSyncCallSite_compact_of_sync targetSafe
    (s := Opt.FullPassSound.Licm.withBudget t 0) hs
  rw [code, hrel] at h1
  exact (isSyncCallSite_compact_of_retained
    (s := Opt.FullPassSound.Licm.withBudget s 0) hretS).mp h1

/-- Either an `isSyncCallSite` or an `ErasableCheck` (`checkReductions` / `gcSafepoint`), which
is the exact invariant preserved unconditionally backwards across `compactHopSync`. -/
def isSyncOrCheck (code : FullSsa.Program) (s : FullMachine.State World) : Prop :=
  isSyncCallSite code s ∨
    ∃ blk, (code.blocks s.currentModule)[s.frame.point.pc]? = some blk ∧
      Sim.SsaToMach.LowerRtReductionTrace.ErasableCheck blk

/-- `isSyncCallSite` in `target` maps unconditionally through `compactHopSync` to
`isSyncOrCheck` in `source` (no `hretS` assumption required). -/
theorem isSyncOrCheck_of_compact_fwd_bwd
    {source target : FullSsa.Program}
    {sourceKeep targetKeep : Nat → Nat → Bool}
    (targetSafe : Sim.SsaToMach.LowerRtReductionTrace.RemovesOnlyChecks targetKeep target)
    (sourceSafe : Sim.SsaToMach.LowerRtReductionTrace.RemovesOnlyChecks sourceKeep source)
    (code : Sim.SsaToMach.LowerRtReductionTrace.compact targetKeep target =
      Sim.SsaToMach.LowerRtReductionTrace.compact sourceKeep source)
    {t s : FullMachine.State World}
    (hrel : (Sim.SsaToMach.LowerRtReductionTrace.layout targetKeep).state
        (Opt.FullPassSound.Licm.withBudget t 0) =
      (Sim.SsaToMach.LowerRtReductionTrace.layout sourceKeep).state
        (Opt.FullPassSound.Licm.withBudget s 0))
    (hs : isSyncCallSite target t) :
    isSyncOrCheck source s := by
  by_cases hretS : sourceKeep s.currentModule s.frame.point.pc = true
  · exact .inl (isSyncCallSite_compact_fwd_bwd targetSafe code hretS hrel hs)
  · have hfalse : sourceKeep s.currentModule s.frame.point.pc = false := by
      cases h : sourceKeep s.currentModule s.frame.point.pc <;> simp_all
    exact .inr (sourceSafe _ _ hfalse)

/-- Neither an `isSyncCallSite` nor an `ErasableCheck` (`checkReductions` / `gcSafepoint`) can be
a `WaitPair` target state in `LiftVertical.project program`. -/
theorem not_waitPair_of_isSyncOrCheck_project
    {runtime : Runtime World} {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {s r : FullMachine.State World}
    (hsync : isSyncOrCheck (LiftVertical.project program) r)
    (wp : LiftReceiveWait.WaitPair runtime source program core s r) : False := by
  rcases hsync with hcall | ⟨blk, hblk, her⟩
  · exact not_waitPair_of_isSyncCallSite_project hcall wp
  · refine not_waitPair_of_fetch_call ⟨?_, ?_⟩ wp
    · intro hfetch
      cases program with
      | reference code => simp [LiftSsaExt.Program.fetch] at hfetch
      | extended tables blocks =>
        simp only [LiftSsaExt.Program.fetch] at hfetch
        unfold LiftVertical.project at hblk
        have hidx : ((blocks r.frame.point.modAtom).mapIdx (LiftVertical.projectRow (blocks r.frame.point.modAtom)))[r.frame.point.pc]? =
            some (LiftVertical.projectRow (blocks r.frame.point.modAtom) r.frame.point.pc .recvWaitForever) := by
          rw [Array.getElem?_mapIdx, hfetch]; rfl
        dsimp only [FullMachine.State.currentModule] at hblk
        rw [hidx] at hblk
        cases Option.some.inj hblk
        unfold LiftVertical.projectRow LiftVertical.rowOf LiftVertical.lowerBlock LiftVertical.extRow at her
        cases hres : LiftVertical.resumeOf (blocks r.frame.point.modAtom)[r.frame.point.pc + 1]? <;>
          simp [hres] at her <;> cases her
    · intro v to_ hfetch
      cases program with
      | reference code => simp [LiftSsaExt.Program.fetch] at hfetch
      | extended tables blocks =>
        simp only [LiftSsaExt.Program.fetch] at hfetch
        unfold LiftVertical.project at hblk
        have hidx : ((blocks r.frame.point.modAtom).mapIdx (LiftVertical.projectRow (blocks r.frame.point.modAtom)))[r.frame.point.pc]? =
            some (LiftVertical.projectRow (blocks r.frame.point.modAtom) r.frame.point.pc (.recvWait v to_)) := by
          rw [Array.getElem?_mapIdx, hfetch]; rfl
        dsimp only [FullMachine.State.currentModule] at hblk
        rw [hidx] at hblk
        cases Option.some.inj hblk
        unfold LiftVertical.projectRow LiftVertical.rowOf LiftVertical.lowerBlock LiftVertical.extRow at her
        cases hres : LiftVertical.resumeOf (blocks r.frame.point.modAtom)[r.frame.point.pc + 1]? <;>
          simp [hres] at her <;> cases her

/-- A `PureChainOp` primitive block is never an `isSyncCallSite` or an `ErasableCheck`. -/
theorem not_isSyncOrCheck_of_pureChainOp
    {code : FullSsa.Program} {s : FullMachine.State World} {pb : FullSsa.PrimBlock}
    (hblk : (code.blocks s.currentModule)[s.frame.point.pc]? = some (.prim pb))
    (hpure : Sim.SsaToMach.LowerRtSplitWide.StepExt.PureChainOp pb.op) :
    ¬ isSyncOrCheck code s := by
  intro hs
  rcases hs with hcall | ⟨blk', hblk', her⟩
  · unfold isSyncCallSite at hcall
    rw [hblk] at hcall
    cases pb with
    | mk op a b c =>
      cases op <;> simp [Sim.SsaToMach.LowerRtSplitWide.StepExt.PureChainOp] at hpure hcall
  · rw [hblk] at hblk'
    cases Option.some.inj hblk'
    cases her with
    | heap words =>
      simp [Sim.SsaToMach.LowerRtSplitWide.StepExt.PureChainOp] at hpure

/-- `isSyncOrCheck` propagates through `LowerRtSplitWide.StepExt.RelatedSync` (`T → U`). -/
theorem isSyncOrCheck_of_relatedSync
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {T U : FullSsa.Program} {chains : Sim.SsaToMach.LowerRtSplitWide.Step.ChainSite → Prop}
    {In : FullMachine.Point → Prop} {F : Nat → Prop}
    (code : Sim.SsaToMach.LowerRtSplitWide.StepExt.SplitCodeExt runtime T U chains In F)
    (pureRows : ∀ c, chains c →
      (∀ i (h : i < c.rows.length),
        Sim.SsaToMach.LowerRtSplitWide.StepExt.PureChainOp (c.rows[i]'h).op) ∧
      Sim.SsaToMach.LowerRtSplitWide.StepExt.PureChainOp c.wide.op)
    {t u : FullMachine.State World}
    (hrel : Sim.SsaToMach.LowerRtSplitWide.StepExt.RelatedSync runtime commutes drainPrefix U chains In F t u)
    (hs : isSyncOrCheck T t) :
    isSyncOrCheck U u := by
  rcases hrel with ⟨-, -, ⟨heq, notInt⟩ | ⟨c, i, t0, u0, hc, -, -, ins⟩⟩
  · have hpt : t.frame.point = u.frame.point := by
      have := congrArg (fun s : FullMachine.State World => s.frame.point) heq
      simpa [Sim.SsaToMach.LowerRtSplitWide.Scrub.state, Sim.SsaToMach.LowerRtSplitWide.Scrub.frame] using this
    by_cases hrange : ∃ c, chains c ∧ c.InRange t.frame.point
    · obtain ⟨c, hc, hm, hlo, hhi⟩ := hrange
      have heqA : t.frame.point.pc = c.a := by
        by_contra hne
        exact notInt c hc ⟨hm, by omega, hhi⟩
      have h0lt : 0 < c.rows.length := by omega
      have hrow := code.tRow c hc 0 h0lt
      rw [Nat.add_zero] at hrow
      have hblkT : (T.blocks t.currentModule)[t.frame.point.pc]? = some (.prim c.rows[0]) := by
        change (T.blocks t.frame.point.modAtom)[t.frame.point.pc]? = _
        rw [hm, heqA]; exact hrow
      exact absurd hs (not_isSyncOrCheck_of_pureChainOp hblkT ((pureRows c hc).1 0 h0lt))
    · have hsh : (T.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
          (U.blocks u.frame.point.modAtom)[u.frame.point.pc]? := by
        rw [← hpt]
        exact code.shared _ _ (fun c hc hr => hrange ⟨c, hc, hr⟩)
      rcases hs with hcall | ⟨blk, hblk, her⟩
      · left
        unfold isSyncCallSite at hcall ⊢
        change match (T.blocks t.frame.point.modAtom)[t.frame.point.pc]? with
          | some (.prim ⟨.callBif _ _, _, _, _⟩)
          | some (.control (.callImport _ _ _ _))
          | some (.control (.callApply _ _ _ _))
          | some (.control (.callClosure _ _ _))
          | some (.ext (.caughtCall _ _)) => True
          | _ => False at hcall
        rw [hsh] at hcall
        exact hcall
      · right
        refine ⟨blk, ?_, her⟩
        change (U.blocks u.frame.point.modAtom)[u.frame.point.pc]? = some blk
        rw [← hsh]
        exact hblk
  · obtain ⟨regs, p, -, rfl⟩ := ins.tState
    have hrow := code.tRow c hc i ins.lt
    have hmod : (Sim.SsaToMach.LowerRtSplitWide.Step.place t0 (c.a + i) regs p).currentModule = c.m := by
      change t0.frame.point.modAtom = c.m
      rw [ins.t0At]
    have hpc : (Sim.SsaToMach.LowerRtSplitWide.Step.place t0 (c.a + i) regs p).frame.point.pc = c.a + i := rfl
    have hblkT : (T.blocks (Sim.SsaToMach.LowerRtSplitWide.Step.place t0 (c.a + i) regs p).currentModule)[
        (Sim.SsaToMach.LowerRtSplitWide.Step.place t0 (c.a + i) regs p).frame.point.pc]? = some (.prim (c.rows[i]'ins.lt)) := by
      rw [hmod, hpc]; exact hrow
    exact absurd hs (not_isSyncOrCheck_of_pureChainOp hblkT ((pureRows c hc).1 i ins.lt))

/-- **True first-principles invariant for `hcsLow`**: `pc` in module `m` is either directly at an
`isSyncCallSite`, or at an `ErasableCheck` (`checkReductions` / `gcSafepoint`) that falls through
to another `AtSyncChain` point. Closed under `compact` forward & backward, `splitHopSync`, and
`.trans`, and strictly disjoint from `WaitPair`. -/
inductive AtSyncChain (code : FullSsa.Program) : Nat → Nat → Prop where
  | call {m pc : Nat} :
      (match (code.blocks m)[pc]? with
        | some (.prim ⟨.callBif _ _, _, _, _⟩)
        | some (.control (.callImport _ _ _ _))
        | some (.control (.callApply _ _ _ _))
        | some (.control (.callClosure _ _ _))
        | some (.ext (.caughtCall _ _)) => True
        | _ => False) →
      AtSyncChain code m pc
  | check {m pc : Nat} {blk : FullSsa.Block} :
      (code.blocks m)[pc]? = some blk →
      Sim.SsaToMach.LowerRtReductionTrace.ErasableCheck blk →
      AtSyncChain code m (pc + 1) →
      AtSyncChain code m pc

theorem atSyncChain_of_isSyncCallSite {code : FullSsa.Program} {s : FullMachine.State World}
    (hs : isSyncCallSite code s) : AtSyncChain code s.currentModule s.frame.point.pc :=
  .call hs

theorem isSyncOrCheck_of_atSyncChain {code : FullSsa.Program} {s : FullMachine.State World}
    (h : AtSyncChain code s.currentModule s.frame.point.pc) : isSyncOrCheck code s := by
  cases h with
  | call hc => exact .inl hc
  | check hblk her _ => exact .inr ⟨_, hblk, her⟩

/-- `AtSyncChain` propagates forward into `LowerRtReductionTrace.compact` at every `pc`. -/
theorem atSyncChain_compact_fwd
    {retained : Nat → Nat → Bool} {program : FullSsa.Program}
    (safe : Sim.SsaToMach.LowerRtReductionTrace.RemovesOnlyChecks retained program)
    {m pc : Nat} (h : AtSyncChain program m pc) :
    AtSyncChain (Sim.SsaToMach.LowerRtReductionTrace.compact retained program) m
      (Opt.FullPassSound.Compaction.position (retained m) pc) := by
  induction h with
  | call hc =>
    rename_i pc
    have hret : retained m pc = true := by
      cases hr : retained m pc with
      | true => rfl
      | false =>
        obtain ⟨blk, hblk, her⟩ := safe m pc hr
        rw [hblk] at hc
        cases her <;> simp at hc
    have hlook := Opt.FullPassSound.Compaction.apply_lookup retained (fun _ _ => id) program m pc hret
    refine .call ?_
    unfold Sim.SsaToMach.LowerRtReductionTrace.compact
    rw [hlook]
    cases hblk : (program.blocks m)[pc]? with
    | none => rw [hblk] at hc; exact hc
    | some blk =>
      rw [hblk] at hc
      cases blk with
      | prim p => cases p with | mk op _ _ _ => cases op <;> exact hc
      | control c => cases c <;> exact hc
      | ext e => cases e <;> exact hc
  | @check pc blk hblk her hnext ih =>
    cases hr : retained m pc with
    | false =>
      have hpos : Opt.FullPassSound.Compaction.position (retained m) (pc + 1) =
          Opt.FullPassSound.Compaction.position (retained m) pc := by
        simp [Opt.FullPassSound.Compaction.position_next, hr]
      rwa [hpos] at ih
    | true =>
      have hpos : Opt.FullPassSound.Compaction.position (retained m) (pc + 1) =
          Opt.FullPassSound.Compaction.position (retained m) pc + 1 := by
        simp [Opt.FullPassSound.Compaction.position_next, hr]
      rw [hpos] at ih
      have hlook := Opt.FullPassSound.Compaction.apply_lookup retained (fun _ _ => id) program m pc hr
      rw [hblk] at hlook
      cases her with
      | reductions cost =>
        exact .check hlook (.reductions cost) ih
      | heap words =>
        exact .check hlook (.heap words) ih

/-- `AtSyncChain` propagates backward from `LowerRtReductionTrace.compact` at every `pc`. -/
theorem atSyncChain_compact_bwd
    {retained : Nat → Nat → Bool} {program : FullSsa.Program}
    (safe : Sim.SsaToMach.LowerRtReductionTrace.RemovesOnlyChecks retained program)
    {m pc : Nat}
    (h : AtSyncChain (Sim.SsaToMach.LowerRtReductionTrace.compact retained program) m
      (Opt.FullPassSound.Compaction.position (retained m) pc)) :
    AtSyncChain program m pc := by
  have go : ∀ d pc, (program.blocks m).size - pc ≤ d →
      AtSyncChain (Sim.SsaToMach.LowerRtReductionTrace.compact retained program) m
        (Opt.FullPassSound.Compaction.position (retained m) pc) →
      AtSyncChain program m pc := by
    intro d
    induction d with
    | zero =>
      intro pc hbd hc
      have hnone : (program.blocks m)[pc]? = none := Array.getElem?_eq_none (by omega)
      have hret : retained m pc = true := safe.keep_outside m pc (by omega)
      have hlook := Opt.FullPassSound.Compaction.apply_lookup retained (fun _ _ => id) program m pc hret
      rw [hnone] at hlook
      cases hc with
      | call hcall =>
        unfold Sim.SsaToMach.LowerRtReductionTrace.compact at hcall
        rw [hlook] at hcall
        exact absurd hcall id
      | check hblk' _ _ =>
        unfold Sim.SsaToMach.LowerRtReductionTrace.compact at hblk'
        rw [hlook] at hblk'
        cases hblk'
    | succ d ih =>
      intro pc hbd hc
      cases hr : retained m pc with
      | false =>
        obtain ⟨blk, hblk, her⟩ := safe m pc hr
        have hlt : pc < (program.blocks m).size := (Array.getElem?_eq_some_iff.mp hblk).1
        have hpos : Opt.FullPassSound.Compaction.position (retained m) (pc + 1) =
            Opt.FullPassSound.Compaction.position (retained m) pc := by
          simp [Opt.FullPassSound.Compaction.position_next, hr]
        refine .check hblk her (ih (pc + 1) (by omega) ?_)
        rwa [hpos]
      | true =>
        have hpos : Opt.FullPassSound.Compaction.position (retained m) (pc + 1) =
            Opt.FullPassSound.Compaction.position (retained m) pc + 1 := by
          simp [Opt.FullPassSound.Compaction.position_next, hr]
        have hlook := Opt.FullPassSound.Compaction.apply_lookup retained (fun _ _ => id) program m pc hr
        cases hc with
        | call hcall =>
          unfold Sim.SsaToMach.LowerRtReductionTrace.compact at hcall
          rw [hlook] at hcall
          refine .call ?_
          cases hblk : (program.blocks m)[pc]? with
          | none => rw [hblk] at hcall; exact hcall
          | some blk =>
            rw [hblk] at hcall
            cases blk with
            | prim p => cases p with | mk op _ _ _ => cases op <;> exact hcall
            | control c => cases c <;> exact hcall
            | ext e => cases e <;> exact hcall
        | check hblk' her' hnext =>
          unfold Sim.SsaToMach.LowerRtReductionTrace.compact at hblk'
          rw [hlook] at hblk'
          cases hblk : (program.blocks m)[pc]? with
          | none => rw [hblk] at hblk'; cases hblk'
          | some blk =>
            rw [hblk] at hblk'
            have hlt : pc < (program.blocks m).size := (Array.getElem?_eq_some_iff.mp hblk).1
            have heq := Option.some.inj hblk'
            rw [← hpos] at hnext
            cases blk with
            | prim p =>
              cases p with
              | mk op args repl fail =>
                cases her' with
                | reductions _ => simp [Opt.FullPassSound.rewriteBlock] at heq
                | heap words =>
                  cases op <;> simp [Opt.FullPassSound.rewriteBlock] at heq
                  obtain ⟨rfl, hargs, hrepl, hfail⟩ := heq
                  have hargs' : args = [] := by simpa [List.map_eq_nil_iff] using hargs
                  have hrepl' : repl = [] := hrepl
                  have hfail' : fail = none := by simpa [Option.map_eq_none_iff] using hfail
                  cases hargs'; cases hrepl'; cases hfail'
                  exact .check hblk (.heap _) (ih (pc + 1) (by omega) hnext)
            | control c =>
              cases her' with
              | heap _ => simp [Opt.FullPassSound.rewriteBlock] at heq
              | reductions cost =>
                cases c <;> first
                  | (change FullSsa.Block.control _ = FullSsa.Block.control _ at heq; cases heq;
                     exact .check hblk (.reductions _) (ih (pc + 1) (by omega) hnext))
                  | (change FullSsa.Block.control _ = FullSsa.Block.control _ at heq; cases heq)
            | ext e =>
              cases her' <;> cases e <;> simp [Opt.FullPassSound.rewriteBlock] at heq
  exact go ((program.blocks m).size - pc) pc (Nat.le_refl _) h

/-- `AtSyncChain` in `LiftVertical.project program` is strictly disjoint from `WaitPair`. -/
theorem not_waitPair_of_atSyncChain_project
    {runtime : Runtime World} {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {s r : FullMachine.State World}
    (h : AtSyncChain (LiftVertical.project program) r.currentModule r.frame.point.pc)
    (wp : LiftReceiveWait.WaitPair runtime source program core s r) : False :=
  not_waitPair_of_isSyncOrCheck_project (isSyncOrCheck_of_atSyncChain h) wp

/-- `AtSyncChain` transfers unconditionally from `T` to `U` across `SplitCodeExt` (every row in
any chain range is a `PureChainOp`, which is disjoint from `isSyncOrCheck`). -/
theorem atSyncChain_of_splitCodeExt
    {runtime : Runtime World}
    {T U : FullSsa.Program} {chains : Sim.SsaToMach.LowerRtSplitWide.Step.ChainSite → Prop}
    {In : FullMachine.Point → Prop} {F : Nat → Prop}
    (code : Sim.SsaToMach.LowerRtSplitWide.StepExt.SplitCodeExt runtime T U chains In F)
    (pureRows : ∀ c, chains c →
      (∀ i (h : i < c.rows.length),
        Sim.SsaToMach.LowerRtSplitWide.StepExt.PureChainOp (c.rows[i]'h).op) ∧
      Sim.SsaToMach.LowerRtSplitWide.StepExt.PureChainOp c.wide.op)
    {m pc : Nat} (h : AtSyncChain T m pc) : AtSyncChain U m pc := by
  have not_in_range : ∀ {q}, AtSyncChain T m q → ∀ c, chains c → ¬ c.InRange ⟨m, q⟩ := by
    intro q hq c hc ⟨hm, hlo, hhi⟩
    dsimp only at hm hlo hhi
    have hidx : q - c.a < c.rows.length := by omega
    have hrow := code.tRow c hc (q - c.a) hidx
    rw [show c.a + (q - c.a) = q by omega] at hrow
    have hpure := (pureRows c hc).1 (q - c.a) hidx
    have hblkT : (T.blocks m)[q]? = some (.prim (c.rows[q - c.a]'hidx)) := by
      rw [hm]; exact hrow
    cases hq with
    | call hcall =>
      rw [hblkT] at hcall
      cases hp : (c.rows[q - c.a]'hidx) with
      | mk op _ _ _ =>
        rw [hp] at hpure hcall
        cases op <;> simp [Sim.SsaToMach.LowerRtSplitWide.StepExt.PureChainOp] at hpure hcall
    | check hblk' her _ =>
      rw [hblkT] at hblk'
      cases her with
      | reductions _ => cases Option.some.inj hblk'
      | heap words =>
        have hprim := FullSsa.Block.prim.inj (Option.some.inj hblk')
        have hop := congrArg FullSsa.PrimBlock.op hprim
        rw [hop] at hpure
        simp [Sim.SsaToMach.LowerRtSplitWide.StepExt.PureChainOp] at hpure
  induction h with
  | call hc =>
    rename_i pc
    have hsh := code.shared m pc (not_in_range (.call hc))
    refine .call ?_
    rw [← hsh]
    exact hc
  | @check pc blk hblk her hnext ih =>
    have hsh := code.shared m pc (not_in_range (.check hblk her hnext))
    rw [hsh] at hblk
    exact .check hblk her ih

/-- `AtSyncChain` propagates through `LowerRtSplitWide.StepExt.RelatedSync` (`T → U`). -/
theorem atSyncChain_of_relatedSync
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {T U : FullSsa.Program} {chains : Sim.SsaToMach.LowerRtSplitWide.Step.ChainSite → Prop}
    {In : FullMachine.Point → Prop} {F : Nat → Prop}
    (code : Sim.SsaToMach.LowerRtSplitWide.StepExt.SplitCodeExt runtime T U chains In F)
    (pureRows : ∀ c, chains c →
      (∀ i (h : i < c.rows.length),
        Sim.SsaToMach.LowerRtSplitWide.StepExt.PureChainOp (c.rows[i]'h).op) ∧
      Sim.SsaToMach.LowerRtSplitWide.StepExt.PureChainOp c.wide.op)
    {t u : FullMachine.State World}
    (hrel : Sim.SsaToMach.LowerRtSplitWide.StepExt.RelatedSync runtime commutes drainPrefix U chains In F t u)
    (hs : AtSyncChain T t.currentModule t.frame.point.pc) :
    AtSyncChain U u.currentModule u.frame.point.pc := by
  rcases hrel with ⟨-, -, ⟨heq, _⟩ | ⟨c, i, t0, u0, hc, -, -, ins⟩⟩
  · have hpt : t.frame.point = u.frame.point := by
      have := congrArg (fun s : FullMachine.State World => s.frame.point) heq
      simpa [Sim.SsaToMach.LowerRtSplitWide.Scrub.state, Sim.SsaToMach.LowerRtSplitWide.Scrub.frame] using this
    have hmod : t.currentModule = u.currentModule := by
      change t.frame.point.modAtom = u.frame.point.modAtom
      rw [hpt]
    have hpc : t.frame.point.pc = u.frame.point.pc := congrArg FullMachine.Point.pc hpt
    rw [← hmod, ← hpc]
    exact atSyncChain_of_splitCodeExt code pureRows hs
  · obtain ⟨regs, p, -, rfl⟩ := ins.tState
    have hrow := code.tRow c hc i ins.lt
    have hmod : (Sim.SsaToMach.LowerRtSplitWide.Step.place t0 (c.a + i) regs p).currentModule = c.m := by
      change t0.frame.point.modAtom = c.m
      rw [ins.t0At]
    have hpc : (Sim.SsaToMach.LowerRtSplitWide.Step.place t0 (c.a + i) regs p).frame.point.pc = c.a + i := rfl
    have hblkT : (T.blocks (Sim.SsaToMach.LowerRtSplitWide.Step.place t0 (c.a + i) regs p).currentModule)[
        (Sim.SsaToMach.LowerRtSplitWide.Step.place t0 (c.a + i) regs p).frame.point.pc]? = some (.prim (c.rows[i]'ins.lt)) := by
      rw [hmod, hpc]; exact hrow
    exact absurd (isSyncOrCheck_of_atSyncChain hs) (not_isSyncOrCheck_of_pureChainOp hblkT ((pureRows c hc).1 i ins.lt))

/-- **Unconditional `AtSyncChain` transfer through any `compactHopSync` step** (`target → compact → source`),
combining `atSyncChain_compact_fwd` and `atSyncChain_compact_bwd` with zero `hretS` assumption. -/
theorem atSyncChain_compact_fwd_bwd
    {source target : FullSsa.Program}
    {sourceKeep targetKeep : Nat → Nat → Bool}
    (targetSafe : Sim.SsaToMach.LowerRtReductionTrace.RemovesOnlyChecks targetKeep target)
    (sourceSafe : Sim.SsaToMach.LowerRtReductionTrace.RemovesOnlyChecks sourceKeep source)
    (code : Sim.SsaToMach.LowerRtReductionTrace.compact targetKeep target =
      Sim.SsaToMach.LowerRtReductionTrace.compact sourceKeep source)
    {t s : FullMachine.State World}
    (hrel : (Sim.SsaToMach.LowerRtReductionTrace.layout targetKeep).state
        (Opt.FullPassSound.Licm.withBudget t 0) =
      (Sim.SsaToMach.LowerRtReductionTrace.layout sourceKeep).state
        (Opt.FullPassSound.Licm.withBudget s 0))
    (hs : AtSyncChain target t.currentModule t.frame.point.pc) :
    AtSyncChain source s.currentModule s.frame.point.pc := by
  have h1 := atSyncChain_compact_fwd targetSafe hs
  have hmod : t.currentModule = s.currentModule := by
    have := congrArg (fun x : FullMachine.State World => x.frame.point.modAtom) hrel
    simpa [Opt.FullPassSound.PcLayout.state, Opt.FullPassSound.PcLayout.frame,
      Opt.FullPassSound.PcLayout.point, Sim.SsaToMach.LowerRtReductionTrace.layout,
      Opt.FullPassSound.Licm.withBudget, FullMachine.State.currentModule] using this
  have hpc : Opt.FullPassSound.Compaction.position (targetKeep t.currentModule) t.frame.point.pc =
      Opt.FullPassSound.Compaction.position (sourceKeep s.currentModule) s.frame.point.pc := by
    have := congrArg (fun x : FullMachine.State World => x.frame.point.pc) hrel
    simpa [Opt.FullPassSound.PcLayout.state, Opt.FullPassSound.PcLayout.frame,
      Opt.FullPassSound.PcLayout.point, Sim.SsaToMach.LowerRtReductionTrace.layout,
      Opt.FullPassSound.Licm.withBudget, FullMachine.State.currentModule] using this
  rw [code, hpc, hmod] at h1
  exact atSyncChain_compact_bwd sourceSafe h1

/-- Bridge between `Top.AtSyncChainOf ErasableCheck` (used by `lowHop_generic_syncAt`) and
`CutEndToEndSync.AtSyncChain`. -/
theorem atSyncChain_of_atSyncChainOf {code : FullSsa.Program} {m pc : Nat}
    (h : AtSyncChainOf Sim.SsaToMach.LowerRtReductionTrace.ErasableCheck code m pc) :
    AtSyncChain code m pc := by
  induction h with
  | @call pc blk hblk hc =>
    refine .call ?_
    rw [hblk]
    cases blk with
    | prim p => cases p with | mk op _ _ _ => cases op <;> exact hc
    | control c => cases c <;> exact hc
    | ext e => cases e <;> exact hc
  | @check pc blk hblk her _ ih =>
    exact .check hblk her ih

/-- Bridge from `CutEndToEndSync.AtSyncChain` to `Top.AtSyncChainOf ErasableCheck`. -/
theorem atSyncChainOf_of_atSyncChain {code : FullSsa.Program} {m pc : Nat}
    (h : AtSyncChain code m pc) :
    AtSyncChainOf Sim.SsaToMach.LowerRtReductionTrace.ErasableCheck code m pc := by
  induction h with
  | @call pc hcall =>
    unfold isSyncCallSite at hcall
    cases hblk : (code.blocks m)[pc]? with
    | none => rw [hblk] at hcall; exact absurd hcall id
    | some blk =>
      rw [hblk] at hcall
      refine .call hblk ?_
      cases blk with
      | prim p => cases p with | mk op _ _ _ => cases op <;> exact hcall
      | control c => cases c <;> exact hcall
      | ext e => cases e <;> exact hcall
  | @check pc blk hblk her _ ih =>
    exact .check hblk her ih

/-- `isSyncCallSite` transfers unconditionally across `lowHop_generic_syncAt`'s simulation
relation into `AtSyncChain` on `input`. -/
theorem atSyncChain_of_lowHop_sync
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {lowered input : FullSsa.Program} {lowStart inStart : FullMachine.State World}
    {low : ResumableHopSync runtime commutes drainPrefix
      (FullSsa.step runtime lowered) (FullSsa.step runtime input) lowStart inStart}
    (pres : ∀ {u v}, low.hop.sim.related u v →
      AtSyncChainOf Sim.SsaToMach.LowerRtReductionTrace.ErasableCheck lowered u.currentModule u.frame.point.pc →
      AtSyncChainOf Sim.SsaToMach.LowerRtReductionTrace.ErasableCheck input v.currentModule v.frame.point.pc)
    {u v : FullMachine.State World}
    (rel : low.hop.sim.related u v)
    (hs : isSyncCallSite lowered u) :
    AtSyncChain input v.currentModule v.frame.point.pc :=
  atSyncChain_of_atSyncChainOf (pres rel (atSyncChainOf_of_atSyncChain (atSyncChain_of_isSyncCallSite hs)))

/-- **End-to-end `hcsLow` closed**: `isSyncCallSite` in `lowered` transfers through
`lowHop_generic_syncAt` + `LiftProjectStep.projectHopSync` and strictly rules out `WaitPair`. -/
theorem not_waitPair_of_lowHop_and_project
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {lowered input : FullSsa.Program} {lowStart inStart : FullMachine.State World}
    {low : ResumableHopSync runtime commutes drainPrefix
      (FullSsa.step runtime lowered) (FullSsa.step runtime input) lowStart inStart}
    (pres : ∀ {u v}, low.hop.sim.related u v →
      AtSyncChainOf Sim.SsaToMach.LowerRtReductionTrace.ErasableCheck lowered u.currentModule u.frame.point.pc →
      AtSyncChainOf Sim.SsaToMach.LowerRtReductionTrace.ErasableCheck input v.currentModule v.frame.point.pc)
    {u v r s : FullMachine.State World}
    (relLow : low.hop.sim.related u v)
    (hs : isSyncCallSite lowered u)
    (hpt : v.currentModule = r.currentModule ∧ v.frame.point.pc = r.frame.point.pc)
    (heq : LiftVertical.project program = input)
    (wp : LiftReceiveWait.WaitPair runtime source program core s r) : False := by
  have hc := atSyncChain_of_lowHop_sync pres relLow hs
  rw [← heq, hpt.1, hpt.2] at hc
  exact not_waitPair_of_atSyncChain_project hc wp

/-- `runEvents ev n` equals `Opt.FullPassSound.accumulated ev n`. -/
theorem runEvents_eq_accumulated (ev : Nat → Trace) (n : Nat) :
    runEvents ev n = Opt.FullPassSound.accumulated ev n := by
  induction n with
  | zero => simp [runEvents, Opt.FullPassSound.accumulated]
  | succ n ih =>
    simp [runEvents, List.range_succ, List.flatMap_append, Opt.FullPassSound.accumulated] at ih ⊢
    exact ih

/-- Unstrip a `NativeInfiniteRun` and lift it through `outer : FirstHopI` into a `RelInfiniteRun`
of `MachEvStep`, reusing `SyncRefines.flatten_relSegs`. -/
theorem lift_nativeInfiniteRun_to_machEv
    {M S : Type} {e1 : M → Trace → M → Prop} {f1 : M → Trace → Final → Prop}
    {e2 : S → Trace → S → Prop} {f2 : S → Trace → Final → Prop}
    {guard : S → Prop} (sim : RankedSimulationRel e1 f1 e2 f2 guard)
    {m0 : M} {s0 : S} (rel0 : sim.related m0 s0 [])
    (hg : ∀ {n tr s}, RelSeg e2 s0 n tr s → guard s)
    {states : Nat → M} {events : Nat → Trace}
    (h0 : states 0 = m0) (hsteps : ∀ i, e1 (states i) (events i) (states (i + 1))) :
    ∃ (mSeq : Nat → M) (sSeq : Nat → S) (kSeq : Nat → Nat) (trSeq : Nat → Trace)
      (owedSeq : Nat → Trace),
      sSeq 0 = s0 ∧ owedSeq 0 = [] ∧
      (∀ i, RelSeg e2 (sSeq i) (kSeq i) (trSeq i) (sSeq (i + 1))) ∧
      (∀ i, sim.related (states i) (sSeq i) (owedSeq i)) ∧
      (∀ i, eraseInternalEvents (owedSeq i ++ events i) =
        eraseInternalEvents (trSeq i ++ owedSeq (i + 1))) ∧
      (∀ i, ∃ t, 0 < kSeq (i + t)) := by
  classical
  let St := Σ (i : Nat) (s : S) (owed : Trace),
    PLift (sim.related (states i) s owed ∧ ∃ n acc, RelSeg e2 s0 n acc s)
  have step_ex : ∀ (st : St), ∃ (k : Nat) (tr : Trace) (st' : St),
      st'.1 = st.1 + 1 ∧
      RelSeg e2 st.2.1 k tr st'.2.1 ∧
      eraseInternalEvents (st.2.2.1 ++ events st.1) = eraseInternalEvents (tr ++ st'.2.2.1) ∧
      (k = 0 → sim.lt (sim.rank (states st'.1) st'.2.1 st'.2.2.1)
        (sim.rank (states st.1) st.2.1 st.2.2.1)) := by
    intro ⟨i, s, owed, ⟨hrel, hreach⟩⟩
    obtain ⟨n, acc, hr⟩ := hreach
    obtain ⟨k, tr, s', owed', seg, rel', eq, lt⟩ := sim.continuing hrel (hg hr) (hsteps i)
    exact ⟨k, tr, ⟨i + 1, s', owed', ⟨rel', n + k, acc ++ tr, hr.append seg⟩⟩,
      rfl, seg, eq, lt⟩
  let nextK : St → Nat := fun st => (step_ex st).choose
  let nextTr : St → Trace := fun st => (step_ex st).choose_spec.choose
  let nextSt : St → St := fun st => (step_ex st).choose_spec.choose_spec.choose
  have next_spec : ∀ st,
      (nextSt st).1 = st.1 + 1 ∧
      RelSeg e2 st.2.1 (nextK st) (nextTr st) (nextSt st).2.1 ∧
      eraseInternalEvents (st.2.2.1 ++ events st.1) =
        eraseInternalEvents (nextTr st ++ (nextSt st).2.2.1) ∧
      (nextK st = 0 → sim.lt (sim.rank (states (nextSt st).1) (nextSt st).2.1 (nextSt st).2.2.1)
        (sim.rank (states st.1) st.2.1 st.2.2.1)) :=
    fun st => (step_ex st).choose_spec.choose_spec.choose_spec
  let seq : Nat → St := Nat.rec
    ⟨0, s0, [], ⟨h0 ▸ rel0, 0, [], .nil s0⟩⟩
    (fun _ cur => nextSt cur)
  have seq_succ : ∀ i, seq (i + 1) = nextSt (seq i) := fun _ => rfl
  have idx_eq : ∀ i, (seq i).1 = i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [seq_succ, (next_spec (seq i)).1, ih]
  have progress : ∀ i, ∃ t, 0 < nextK (seq (i + t)) := by
    intro i
    by_contra hall
    push_neg at hall
    have hzero : ∀ t, nextK (seq (i + t)) = 0 := fun t => Nat.eq_zero_of_le_zero (hall t)
    let rk : Nat → sim.Rank := fun t =>
      sim.rank (states (seq (i + t)).1) (seq (i + t)).2.1 (seq (i + t)).2.2.1
    have hdesc : ∀ t, sim.lt (rk (t + 1)) (rk t) := by
      intro t
      have := (next_spec (seq (i + t))).2.2.2 (hzero t)
      have heq : seq (i + (t + 1)) = nextSt (seq (i + t)) := by
        rw [show i + (t + 1) = (i + t) + 1 by omega, seq_succ]
      dsimp only [rk]
      rw [heq]
      exact this
    obtain ⟨_, ⟨t, rfl⟩, hmin⟩ := sim.wf.has_min { r | ∃ t, rk t = r } ⟨rk 0, 0, rfl⟩
    exact hmin (rk (t + 1)) ⟨t + 1, rfl⟩ (hdesc t)
  refine ⟨states, fun i => (seq i).2.1, fun i => nextK (seq i), fun i => nextTr (seq i),
    fun i => (seq i).2.2.1, rfl, rfl,
    fun i => (next_spec (seq i)).2.1,
    fun i => by
      have aux : ∀ (st : St), st.1 = i → sim.related (states i) st.2.1 st.2.2.1 := by
        rintro ⟨j, s, owed, ⟨hr, _⟩⟩ rfl; exact hr
      exact aux (seq i) (idx_eq i),
    fun i => by
      have aux : ∀ (st : St), st.1 = i →
          eraseInternalEvents (st.2.2.1 ++ events i) =
            eraseInternalEvents (nextTr st ++ (nextSt st).2.2.1) := by
        intro st h; rw [← h]; exact (next_spec st).2.2.1
      exact aux (seq i) (idx_eq i),
    progress⟩

/-- Split `accumulated ev (n + d)` into the first `n` steps plus the next `d` steps. -/
theorem accumulated_add (ev : Nat → Trace) (n d : Nat) :
    Opt.FullPassSound.accumulated ev (n + d) =
      Opt.FullPassSound.accumulated ev n ++
        Opt.FullPassSound.accumulated (fun j => ev (n + j)) d := by
  induction d with
  | zero => simp [Opt.FullPassSound.accumulated]
  | succ d ih =>
    rw [show n + (d + 1) = (n + d) + 1 by omega]
    simp only [Opt.FullPassSound.accumulated, ih, List.append_assoc]

/-- Running invariant from step-wise owed-lag equations:
`eraseInternalEvents (accumulated a n) = eraseInternalEvents (accumulated b n) ++ eraseInternalEvents (owed n)`. -/
theorem erase_accumulated_eq_of_owed {a b owed : Nat → Trace}
    (h0 : owed 0 = [])
    (hstep : ∀ i, eraseInternalEvents (owed i ++ a i) =
      eraseInternalEvents (b i ++ owed (i + 1))) (n : Nat) :
    eraseInternalEvents (Opt.FullPassSound.accumulated a n) =
      eraseInternalEvents (Opt.FullPassSound.accumulated b n) ++
        eraseInternalEvents (owed n) := by
  induction n with
  | zero => simp [Opt.FullPassSound.accumulated, h0, eraseInternalEvents]
  | succ n ih =>
    calc eraseInternalEvents (Opt.FullPassSound.accumulated a (n + 1))
        = eraseInternalEvents (Opt.FullPassSound.accumulated a n) ++
            eraseInternalEvents (a n) := by
            simp only [Opt.FullPassSound.accumulated, eraseInternalEvents_append]
      _ = eraseInternalEvents (Opt.FullPassSound.accumulated b n) ++
            (eraseInternalEvents (owed n) ++ eraseInternalEvents (a n)) := by
            rw [ih, List.append_assoc]
      _ = eraseInternalEvents (Opt.FullPassSound.accumulated b n) ++
            eraseInternalEvents (owed n ++ a n) := by
            rw [eraseInternalEvents_append]
      _ = eraseInternalEvents (Opt.FullPassSound.accumulated b n) ++
            eraseInternalEvents (b n ++ owed (n + 1)) := by
            rw [hstep n]
      _ = eraseInternalEvents (Opt.FullPassSound.accumulated b (n + 1)) ++
            eraseInternalEvents (owed (n + 1)) := by
            simp only [Opt.FullPassSound.accumulated, eraseInternalEvents_append, List.append_assoc]

/-- `VisiblePrefix` equivalence from step-wise owed-lag equations plus eventual flush of `owed`. -/
theorem visiblePrefix_iff_of_owed {a b owed : Nat → Trace}
    (h0 : owed 0 = [])
    (hstep : ∀ i, eraseInternalEvents (owed i ++ a i) =
      eraseInternalEvents (b i ++ owed (i + 1)))
    (hflush : ∀ n, ∃ d, eraseInternalEvents (owed n) <+:
      eraseInternalEvents (Opt.FullPassSound.accumulated (fun j => b (n + j)) d)) :
    ∀ visible, VisiblePrefix b visible ↔ VisiblePrefix a visible := by
  intro visible
  constructor
  · rintro ⟨n, suf, h⟩
    refine ⟨n, suf ++ eraseInternalEvents (owed n), ?_⟩
    rw [erase_accumulated_eq_of_owed h0 hstep n, h, List.append_assoc]
  · rintro ⟨n, suf, h⟩
    obtain ⟨d, ext, hext⟩ := hflush n
    have hpre : visible <+:
        eraseInternalEvents (Opt.FullPassSound.accumulated b n) ++
          eraseInternalEvents (owed n) := by
      rw [← erase_accumulated_eq_of_owed h0 hstep n, h]
      exact ⟨suf, rfl⟩
    have hpre2 : visible <+:
        eraseInternalEvents (Opt.FullPassSound.accumulated b (n + d)) := by
      rw [accumulated_add b n d, eraseInternalEvents_append]
      exact hpre.trans ((List.prefix_append_right_inj _).mpr ⟨ext, hext⟩)
    obtain ⟨suf2, hsuf2⟩ := hpre2
    exact ⟨n + d, suf2, hsuf2.symm⟩

/-- Wrap a `RelInfiniteRun` as an infinite `Traj` (`len = none`). -/
def relInfiniteRun_to_traj {S : Type} {edge : S → Trace → S → Prop} {s0 : S}
    {st : Nat → S} {ev : Nat → Trace} (run : RelInfiniteRun edge s0 st ev) :
    Traj edge s0 where
  st := st
  ev := ev
  len := none
  start := run.1
  step k _ := run.2 k

/-- Unstrip a `RelInfiniteRun (stripEdge edge)` into a `RelInfiniteRun edge` with raw traces
whose `.map Event.strip` equals the stripped traces. -/
theorem unstrip_relInfiniteRun {S : Type} {edge : S → Trace → S → Prop} {s0 : S}
    {st : Nat → S} {ev : Nat → Trace} (run : RelInfiniteRun (stripEdge edge) s0 st ev) :
    ∃ raw : Nat → Trace,
      RelInfiniteRun edge s0 st raw ∧
      (∀ i, (raw i).map Event.strip = ev i) := by
  classical
  let raw : Nat → Trace := fun i => (run.2 i).choose
  have hspec : ∀ i, edge (st i) (raw i) (st (i + 1)) ∧ (raw i).map Event.strip = ev i :=
    fun i => let h := (run.2 i).choose_spec; ⟨h.1, h.2.symm⟩
  exact ⟨raw, ⟨run.1, fun i => (hspec i).1⟩, fun i => (hspec i).2⟩

/-- Assemble the `hdiv` obligation of `nativeRefinesCut_of_runFactsRel` from `outer : FirstHopI`,
`CutSelHopSync.chain_of_boundariesCut`, and eventual flush of both owed lags. -/
theorem hdiv_of_boundariesCut
    {isa : Spec.Mach.LTS} {reds : RedsBackend isa.St}
    {model : NativeModel isa.St World} {obj : Image}
    {i : MachEvInst} {guard : MachEv.State World → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {f0Adm : Nat → Nat → Nat → Prop}
    {lowered : FullSsa.Program}
    {native : EventState isa.St World} {s0 : MachEv.State World} {σ0 : FullMachine.State World}
    (outer : FirstHopI isa reds model obj i guard)
    (rel0 : outer.related native s0 [])
    (hguard : ∀ {n tr s}, RelSeg (MachEvStep i.arch i.abi i.prog (i.tbl World) model.runtime) s0 n tr s → guard s)
    (mkBound : ∀ (τ : Traj (MachEvStep i.arch i.abi i.prog (i.tbl World) model.runtime) s0),
      τ.len = none →
      Σ (D : RouteB.Checker.FollowCut.BoundariesCut
          (MachEvStep i.arch i.abi i.prog (i.tbl World) model.runtime)
          (Ends i.arch i.abi i.prog (i.tbl World))
          (lowCut model.runtime f0Adm drainPrefix lowered)
          (fun s last final => CutCompose.low model.runtime lowered s = .done last final) σ0 τ),
        PLift (RouteB.Checker.FollowCutRuns.MacroStepsCut D))
    (hflushOuter : ∀ {raw trSeq owed : Nat → Trace},
      owed 0 = [] →
      (∀ j, eraseInternalEvents (owed j ++ raw j) = eraseInternalEvents (trSeq j ++ owed (j + 1))) →
      ∀ n, ∃ d, eraseInternalEvents (owed n) <+:
        eraseInternalEvents (Opt.FullPassSound.accumulated (fun j => trSeq (n + j)) d))
    (hflushInner : ∀ (τ : Traj (MachEvStep i.arch i.abi i.prog (i.tbl World) model.runtime) s0)
      (k : Nat → Nat) (y o : Nat → Trace),
      (∀ j, k j < k (j + 1)) →
      (∀ j, eraseInternalEvents (runEvents τ.ev (k j)) =
        eraseInternalEvents (Opt.FullPassSound.accumulated y j ++ o j)) →
      ∀ visible, VisiblePrefix y visible ↔ VisiblePrefix τ.ev visible) :
    ∀ states events,
      NativeInfiniteRun (stripEdge (NativeEdge isa reds model obj)) native states events →
      ∃ (s : Nat → FullMachine.State World) (m : Nat → Nat) (y : Nat → Trace),
        s 0 = σ0 ∧ (∀ j, 0 < m j) ∧
        (∀ j, RelSeg (lowCut model.runtime f0Adm drainPrefix lowered) (s j) (m j) (y j) (s (j + 1))) ∧
        ∀ visible, VisiblePrefix (fun j => (y j).map Event.strip) visible ↔
          VisiblePrefix events visible := by
  intro states events run
  obtain ⟨raw, rawRun, hmap⟩ := unstrip_relInfiniteRun run
  obtain ⟨_, sSeq, kSeq, trSeq, owedSeq, hs0, howed0, hseg, _, heq, hprog⟩ :=
    lift_nativeInfiniteRun_to_machEv outer rel0 hguard rawRun.1 rawRun.2
  have hvis1 : ∀ visible, VisiblePrefix trSeq visible ↔ VisiblePrefix raw visible :=
    visiblePrefix_iff_of_owed howed0 heq (hflushOuter howed0 heq)
  obtain ⟨originStates, originEvents, machRun, hvis2⟩ :=
    flatten_relSegs sSeq kSeq trSeq hseg hprog
  rw [hs0] at machRun
  let τ := relInfiniteRun_to_traj machRun
  obtain ⟨D, ⟨M⟩⟩ := mkBound τ rfl
  obtain ⟨k, K, trAcc, σ, o, w, m, y, hσ0, htr0, hk, hm, hsegY, htrSucc, hat, _⟩ :=
    CutSelHopSync.chain_of_boundariesCut M rfl
  have htrEq : ∀ j, trAcc j = Opt.FullPassSound.accumulated y j := by
    intro j
    induction j with
    | zero => exact htr0
    | succ j ih => simp only [htrSucc, ih, Opt.FullPassSound.accumulated]
  have hvis3 : ∀ visible, VisiblePrefix y visible ↔ VisiblePrefix τ.ev visible :=
    hflushInner τ k y o hk (fun j => by rw [← htrEq j]; exact (hat j).2.2)
  refine ⟨σ, m, y, hσ0, hm, hsegY, fun visible => ?_⟩
  have hvisAll : ∀ w, VisiblePrefix y w ↔ VisiblePrefix raw w :=
    fun w => (hvis3 w).trans ((hvis2 w).trans (hvis1 w))
  have visiblePrefix_strip_iff : ∀ (evs : Nat → Trace) vis,
      VisiblePrefix (fun j => (evs j).map Event.strip) vis ↔
        ∃ w, w.map Event.strip = vis ∧ VisiblePrefix evs w := by
    intro evs vis
    have hacc : ∀ n, Opt.FullPassSound.accumulated (fun j => (evs j).map Event.strip) n =
        (Opt.FullPassSound.accumulated evs n).map Event.strip := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => simp [Opt.FullPassSound.accumulated, ih, List.map_append]
    constructor
    · rintro ⟨n, suf, h⟩
      rw [hacc, eraseInternalEvents_map_strip] at h
      obtain ⟨w, s, hw, hwm, _⟩ := List.map_eq_append_iff.mp h
      exact ⟨w, hwm, n, s, hw⟩
    · rintro ⟨w, rfl, n, s, hw⟩
      exact ⟨n, s.map Event.strip, by rw [hacc, eraseInternalEvents_map_strip, hw, List.map_append]⟩
  have hstripY : VisiblePrefix (fun j => (y j).map Event.strip) visible ↔
      VisiblePrefix (fun j => (raw j).map Event.strip) visible := by
    rw [visiblePrefix_strip_iff, visiblePrefix_strip_iff]
    constructor
    · rintro ⟨w, rfl, hw⟩; exact ⟨w, rfl, (hvisAll w).mp hw⟩
    · rintro ⟨w, rfl, hw⟩; exact ⟨w, rfl, (hvisAll w).mpr hw⟩
  simpa only [hmap] using hstripY

/-- Weakened `canSync` guard for `midHopSyncAt_of_sync` capturing exactly the three properties
`ResumableCoverage.hopSyncAt` consumes (`pid_eq`, `world_eq`, `drain` preserving `sim.related`),
allowing `RelR.{pre, post, stop, erased}` proofs without requiring `StatesAgree` at the exact
mid-span state. -/
def canSyncOfSyncWeak
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {start booted landed : FullMachine.State World}
    {waiting : FullMachine.State World → FullMachine.State World → Prop}
    {prefixEvents : Trace}
    (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted)
      booted prefixEvents landed)
    (quiet : eraseInternalEvents prefixEvents = [])
    (covered : JoinedCoveredSync runtime commutes drainPrefix core folded lifted start landed
      (fun a b => LiftMixed.StatesAgree core lifted a b ∨ waiting a b))
    (t : FullMachine.State World) : Prop :=
  ∀ s, (resumableSyncOf prefixSteps quiet covered).simulation.related t s →
    t.process.pid = s.process.pid ∧
    t.process.world = s.process.world ∧
    ∀ pending w',
      SyncStep runtime s.process.pid commutes drainPrefix s.process.world pending w' →
      (resumableSyncOf prefixSteps quiet covered).simulation.related
        (drainState t pending w') (drainState s pending w')

/-- Any state satisfying `LiftSyncCaught.canSyncOfSync` immediately satisfies `canSyncOfSyncWeak`. -/
theorem canSyncOfSyncWeak_of_canSyncOfSync
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {start booted landed : FullMachine.State World}
    {waiting : FullMachine.State World → FullMachine.State World → Prop}
    {prefixEvents : Trace}
    (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted)
      booted prefixEvents landed)
    (quiet : eraseInternalEvents prefixEvents = [])
    (covered : JoinedCoveredSync runtime commutes drainPrefix core folded lifted start landed
      (fun a b => LiftMixed.StatesAgree core lifted a b ∨ waiting a b))
    {t : FullMachine.State World}
    (h : canSyncOfSync prefixSteps quiet covered t) :
    canSyncOfSyncWeak prefixSteps quiet covered t := by
  intro s rel
  obtain ⟨agree, srcR, tgtR⟩ := h s rel
  refine ⟨(statesAgree_pid_eq agree).symm, (statesAgree_world_eq agree).symm, ?_⟩
  intro pending w' hsync
  have hsyncT : SyncStep runtime t.process.pid commutes drainPrefix t.process.world pending w' := by
    rw [← statesAgree_pid_eq agree, ← statesAgree_world_eq agree]
    exact hsync
  let rc := resumableSyncOf prefixSteps quiet covered
  let entry' : rc.Entry (drainState s pending w') (drainState t pending w') :=
    ⟨.drain srcR hsync, pairsSync_drain_agree agree tgtR hsyncT⟩
  exact (rc.hop entry').initial

/-- Build the middle `ResumableHopSyncAt` directly from `canSyncOfSyncWeak`. -/
noncomputable def midHopSyncAt_of_syncWeak
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {start booted landed : FullMachine.State World}
    {waiting : FullMachine.State World → FullMachine.State World → Prop}
    {prefixEvents : Trace}
    (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted)
      booted prefixEvents landed)
    (quiet : eraseInternalEvents prefixEvents = [])
    (covered : JoinedCoveredSync runtime commutes drainPrefix core folded lifted start landed
      (fun a b => LiftMixed.StatesAgree core lifted a b ∨ waiting a b))
    {canSyncFolded : FullMachine.State World → Prop}
    (hcs : ∀ {t s}, (resumableSyncOf prefixSteps quiet covered).simulation.related t s →
      canSyncOfSyncWeak prefixSteps quiet covered t → canSyncFolded s) :
    ResumableHopSyncAt runtime commutes drainPrefix
      (canSyncOfSyncWeak prefixSteps quiet covered) canSyncFolded
      (LiftSsaExt.step runtime lifted)
      (LiftGuard.sourceStep runtime folded)
      booted start := by
  let rc := resumableSyncOf prefixSteps quiet covered
  let entry0 : rc.Entry start booted := ⟨.refl, Or.inr ⟨rfl, rfl⟩⟩
  refine rc.hopSyncAt entry0 ?_ ?_ ?_ ?_
  · intro t s rel hct; exact (hct s rel).1
  · intro t s rel hct; exact (hct s rel).2.1
  · intro t s rel hct; exact hcs rel hct
  · intro t s pending w' rel hct hsync; exact (hct s rel).2.2 pending w' hsync

/-- From a `PairsSync` pair outside the boot state and strictly outside `WaitPair`
(as guaranteed by `not_waitPair_of_lowHop_and_project`), extract `StatesAgree` and `ReachableSync`. -/
theorem statesAgree_of_pairsSync_not_wait
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {start booted landed s t : FullMachine.State World}
    (hp : PairsSync runtime commutes drainPrefix lifted start booted landed
      (fun a b => LiftMixed.StatesAgree core lifted a b ∨
        LiftReceiveWait.WaitPair runtime folded lifted core a b) s t)
    (hnotWait : ¬ LiftReceiveWait.WaitPair runtime folded lifted core s t)
    (hnotBoot : ¬ (s = start ∧ t = booted)) :
    LiftMixed.StatesAgree core lifted s t ∧
      ReachableSync runtime commutes drainPrefix
        (resumeStep (LiftSsaExt.step runtime lifted)) landed t := by
  rcases hp with ⟨hagree | hwait, tgtR⟩ | hboot
  · exact ⟨hagree, tgtR⟩
  · exact absurd hwait hnotWait
  · exact absurd hboot hnotBoot

/-- Direct `SyncStep` transfer for any `StatesAgree` pair reached via `ReachableSync`. -/
theorem sync_of_statesAgree_reachable
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {start booted landed s t : FullMachine.State World}
    {waiting : FullMachine.State World → FullMachine.State World → Prop}
    {prefixEvents : Trace}
    (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted)
      booted prefixEvents landed)
    (quiet : eraseInternalEvents prefixEvents = [])
    (covered : JoinedCoveredSync runtime commutes drainPrefix core folded lifted start landed
      (fun a b => LiftMixed.StatesAgree core lifted a b ∨ waiting a b))
    (agree : LiftMixed.StatesAgree core lifted s t)
    (srcR : ReachableSync runtime commutes drainPrefix
      (resumeStep (LiftGuard.sourceStep runtime folded)) start s)
    (tgtR : ReachableSync runtime commutes drainPrefix
      (resumeStep (LiftSsaExt.step runtime lifted)) landed t) :
    t.process.pid = s.process.pid ∧
    t.process.world = s.process.world ∧
    ∀ pending w',
      SyncStep runtime s.process.pid commutes drainPrefix s.process.world pending w' →
      (resumableSyncOf prefixSteps quiet covered).simulation.related
        (drainState t pending w') (drainState s pending w') := by
  refine ⟨(statesAgree_pid_eq agree).symm, (statesAgree_world_eq agree).symm, ?_⟩
  intro pending w' hsync
  have hsyncT : SyncStep runtime t.process.pid commutes drainPrefix t.process.world pending w' := by
    rw [← statesAgree_pid_eq agree, ← statesAgree_world_eq agree]
    exact hsync
  let rc := resumableSyncOf prefixSteps quiet covered
  let entry' : rc.Entry (drainState s pending w') (drainState t pending w') :=
    ⟨.drain srcR hsync, pairsSync_drain_agree agree tgtR hsyncT⟩
  exact (rc.hop entry').initial

/-- Executing any `ErasableCheck` block (`checkReductions` / `gcSafepoint`) in `FullSsa.step`
commutes identically with `drainState` and leaves `process.pid` and `process.world` unchanged. -/
theorem erasableCheck_fullSsa_drain
    {runtime : Runtime World} {code : FullSsa.Program}
    {s : FullMachine.State World} {blk : FullSsa.Block}
    (hblk : (code.blocks s.currentModule)[s.frame.point.pc]? = some blk)
    (her : Sim.SsaToMach.LowerRtReductionTrace.ErasableCheck blk)
    (pending : List (Bool × FullVal)) (w' : World) :
    ∃ tr s',
      FullSsa.step runtime code s = .next tr s' ∧
      FullSsa.step runtime code (drainState s pending w') = .next tr (drainState s' pending w') ∧
      eraseInternalEvents tr = [] ∧
      s'.process.pid = s.process.pid ∧
      s'.process.world = s.process.world ∧
      s'.currentModule = s.currentModule ∧
      s'.frame.point.pc = s.frame.point.pc + 1 := by
  cases her with
  | reductions cost =>
    have hstep : FullSsa.step runtime code s =
        let (tr, next) := s.charge runtime cost; .next tr next.advance := by
      simp [FullSsa.step, hblk, FullSsa.exec, FullSsa.execTerm]
    have hstepD : FullSsa.step runtime code (drainState s pending w') =
        let (tr, next) := (drainState s pending w').charge runtime cost; .next tr next.advance := by
      have hblkD : (code.blocks (drainState s pending w').currentModule)[
          (drainState s pending w').frame.point.pc]? = some (.control (.checkReductions cost)) := hblk
      simp [FullSsa.step, hblkD, FullSsa.exec, FullSsa.execTerm]
    refine ⟨(s.charge runtime cost).1, (s.charge runtime cost).2.advance, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hstep]
    · rw [hstepD]; rfl
    · exact Opt.FullPassSound.eraseInternalEvents_charge _ _ _
    · unfold FullMachine.State.charge; split <;> rfl
    · unfold FullMachine.State.charge; split <;> rfl
    · unfold FullMachine.State.charge; split <;> rfl
    · unfold FullMachine.State.charge; split <;> rfl
  | heap words =>
    refine ⟨[.evGcSafepoint words], s.advance, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
    · simp [FullSsa.step, hblk, FullSsa.exec, FullSsa.execPrim, Spec.Prim.eval]; rfl
    · have hblkD : (code.blocks (drainState s pending w').currentModule)[
          (drainState s pending w').frame.point.pc]? =
          some (.prim { op := .gcSafepoint words, args := [], replacements := [], failBlock := none }) := hblk
      simp [FullSsa.step, hblkD, FullSsa.exec, FullSsa.execPrim, Spec.Prim.eval]; rfl
    · simp [eraseInternalEvents]

/-- Lifting `erasableCheck_fullSsa_drain` to `LiftSsaExt.step` on `.extended` programs whose
current block is `.reference blk` with `ErasableCheck blk`. -/
theorem erasableCheck_liftSsaExt_drain
    {runtime : Runtime World} {p : LiftSsaExt.Program}
    {s : FullMachine.State World} {blk : FullSsa.Block}
    (her : Sim.SsaToMach.LowerRtReductionTrace.ErasableCheck blk)
    (hstep : match p with
      | .reference code => (code.blocks s.currentModule)[s.frame.point.pc]? = some blk
      | .extended _ blocks => (blocks s.currentModule)[s.frame.point.pc]? = some (.reference blk))
    (pending : List (Bool × FullVal)) (w' : World) :
    ∃ tr s',
      LiftSsaExt.step runtime p s = .next tr s' ∧
      LiftSsaExt.step runtime p (drainState s pending w') = .next tr (drainState s' pending w') ∧
      eraseInternalEvents tr = [] ∧
      s'.process.pid = s.process.pid ∧
      s'.process.world = s.process.world ∧
      s'.currentModule = s.currentModule ∧
      s'.frame.point.pc = s.frame.point.pc + 1 := by
  cases p with
  | reference code =>
    exact erasableCheck_fullSsa_drain hstep her pending w'
  | extended tables blocks =>
    cases her with
    | reductions cost =>
      have h1 : LiftSsaExt.step runtime (.extended tables blocks) s =
          let (tr, next) := s.charge runtime cost; .next tr next.advance := by
        simp [LiftSsaExt.step, hstep, LiftSsaExt.exec, FullSsa.exec, FullSsa.execTerm]
      have h2 : LiftSsaExt.step runtime (.extended tables blocks) (drainState s pending w') =
          let (tr, next) := (drainState s pending w').charge runtime cost; .next tr next.advance := by
        have hstepD : (blocks (drainState s pending w').currentModule)[
            (drainState s pending w').frame.point.pc]? =
            some (.reference (.control (.checkReductions cost))) := hstep
        simp [LiftSsaExt.step, hstepD, LiftSsaExt.exec, FullSsa.exec, FullSsa.execTerm]
      refine ⟨(s.charge runtime cost).1, (s.charge runtime cost).2.advance, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [h1]
      · rw [h2]; rfl
      · exact Opt.FullPassSound.eraseInternalEvents_charge _ _ _
      · unfold FullMachine.State.charge; split <;> rfl
      · unfold FullMachine.State.charge; split <;> rfl
      · unfold FullMachine.State.charge; split <;> rfl
      · unfold FullMachine.State.charge; split <;> rfl
    | heap words =>
      refine ⟨[.evGcSafepoint words], s.advance, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
      · simp [LiftSsaExt.step, hstep, LiftSsaExt.exec, FullSsa.exec, FullSsa.execPrim, Spec.Prim.eval]; rfl
      · have hstepD : (blocks (drainState s pending w').currentModule)[
            (drainState s pending w').frame.point.pc]? =
            some (.reference (.prim { op := .gcSafepoint words, args := [], replacements := [], failBlock := none })) := hstep
        simp [LiftSsaExt.step, hstepD, LiftSsaExt.exec, FullSsa.exec, FullSsa.execPrim, Spec.Prim.eval]; rfl
      · simp [eraseInternalEvents]

/-- Along any `AtSyncChain` of `FullSsa` check blocks (`checkReductions` / `gcSafepoint`),
`FullSsa.step` takes a finite quiet `Segment` directly to the underlying `isSyncCallSite`,
commuting identically with `drainState` and preserving `process.pid` and `process.world`. -/
theorem atSyncChain_fullSsa_to_call_drain
    {runtime : Runtime World} {code : FullSsa.Program}
    {m pc : Nat} (hc : AtSyncChain code m pc) :
    ∀ (s : FullMachine.State World),
      s.currentModule = m → s.frame.point.pc = pc →
      ∃ n tr s',
        Opt.FullPassSound.Segment (FullSsa.step runtime code) s n tr s' ∧
        (∀ pending w',
          Opt.FullPassSound.Segment (FullSsa.step runtime code)
            (drainState s pending w') n tr (drainState s' pending w')) ∧
        eraseInternalEvents tr = [] ∧
        isSyncCallSite code s' ∧
        s'.process.pid = s.process.pid ∧
        s'.process.world = s.process.world := by
  induction hc with
  | @call pc hcall =>
    intro s hm hpc
    refine ⟨0, [], s, .nil s, fun _ _ => .nil _, rfl, ?_, rfl, rfl⟩
    unfold RouteB.Checker.CutWhole.isSyncCallSite
    rw [hm, hpc]
    cases hblk : (code.blocks m)[pc]? with
    | none => rw [hblk] at hcall; exact absurd hcall id
    | some blk =>
      rw [hblk] at hcall
      cases blk with
      | prim p => cases p with | mk op _ _ _ => cases op <;> exact hcall
      | control c => cases c <;> exact hcall
      | ext e => cases e <;> exact hcall
  | @check pc blk hblk her _ ih =>
    intro s hm hpc
    have hblkS : (code.blocks s.currentModule)[s.frame.point.pc]? = some blk := by
      rwa [hm, hpc]
    have step0 : ∀ pending w', ∃ tr s1,
        FullSsa.step runtime code s = .next tr s1 ∧
        FullSsa.step runtime code (drainState s pending w') = .next tr (drainState s1 pending w') ∧
        eraseInternalEvents tr = [] ∧
        s1.process.pid = s.process.pid ∧
        s1.process.world = s.process.world ∧
        s1.currentModule = m ∧
        s1.frame.point.pc = pc + 1 := by
      intro pending w'
      obtain ⟨tr, s1, hs1, hs1D, hq, hpid, hworld, hmod, hpc1⟩ :=
        erasableCheck_fullSsa_drain hblkS her pending w'
      exact ⟨tr, s1, hs1, hs1D, hq, hpid, hworld, hmod.trans hm, hpc1.trans (congrArg (· + 1) hpc)⟩
    obtain ⟨tr0, s1, hs1, _, hq0, hpid0, hworld0, hmod1, hpc1⟩ := step0 [] s.process.world
    obtain ⟨n, tr, s', seg, segD, hq, hcall', hpid', hworld'⟩ := ih s1 hmod1 hpc1
    refine ⟨n + 1, tr0 ++ tr, s', .cons hs1 seg, fun pending w' => ?_, ?_, hcall',
      hpid'.trans hpid0, hworld'.trans hworld0⟩
    · obtain ⟨tr0', s1', hs1', hs1D', _, _, _, _, _⟩ := step0 pending w'
      rw [hs1] at hs1'
      cases hs1'
      exact .cons hs1D' (segD pending w')
    · rw [eraseInternalEvents_append, hq0, hq]; rfl

/-- Any `Segment step a k tr b` whose steps commute with `drainState` and preserve
`process.pid`/`process.world` lifts identically to `drainState`. -/
theorem segment_drain_of_commute
    {step : Opt.FullPassSound.StepFn (FullMachine.State World)}
    {a b : FullMachine.State World} {k : Nat} {tr : Trace}
    (seg : Opt.FullPassSound.Segment step a k tr b)
    {pending : List (Bool × FullVal)} {w' : World}
    (hstep : ∀ x y ev, step x = .next ev y →
      step (drainState x pending w') = .next ev (drainState y pending w') ∧
      y.process.pid = x.process.pid ∧
      y.process.world = x.process.world) :
    Opt.FullPassSound.Segment step (drainState a pending w') k tr (drainState b pending w') ∧
    b.process.pid = a.process.pid ∧
    b.process.world = a.process.world := by
  induction seg with
  | nil s => exact ⟨.nil _, rfl, rfl⟩
  | @cons x hd y z n tl hs _ ih =>
    obtain ⟨hsD, hpid, hworld⟩ := hstep x y hd hs
    obtain ⟨segD, hpid', hworld'⟩ := ih
    exact ⟨.cons hsD segD, hpid'.trans hpid, hworld'.trans hworld⟩

/-- A `RelR.stop` at rank `r = 0` directly contradicts any `step t = .next ev t'`. -/
theorem not_stopMatch_of_next
    {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {rc : LiftResumable.ResumableCoverage core runtime folded lifted}
    {t s t' : FullMachine.State World} {ev : Trace}
    (hnext : LiftSsaExt.step runtime lifted t = .next ev t')
    (hstop : LiftResumable.StopMatch rc (LiftGuard.sourceStep runtime folded s)
      (LiftSsaExt.step runtime lifted t)) : False := by
  rw [hnext] at hstop
  cases h : LiftGuard.sourceStep runtime folded s <;> rw [h] at hstop <;>
    simp [LiftResumable.StopMatch] at hstop

/-- `Span` transfers identically across `drainState` when the source step and every step of the
target segment commute with `drainState`. -/
theorem span_drain_of_commute
    {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {s0 t0 s' t' : FullMachine.State World} {events raw : Trace} {n j : Nat}
    {pending : List (Bool × FullVal)} {w' : World}
    (span : LiftResumable.Span (runtime := runtime) (source := folded) (target := lifted)
      s0 t0 s' t' events raw n j)
    (hsrc : LiftGuard.sourceStep runtime folded (drainState s0 pending w') =
      .next events (drainState s' pending w'))
    (htgt : Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted)
      (drainState t0 pending w') n raw (drainState t' pending w'))
    (hdet : ∀ {k pre tk}, k ≤ n →
      Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted)
        (drainState t0 pending w') k pre tk →
      ∃ tk0, Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted) t0 k pre tk0) :
    LiftResumable.Span (runtime := runtime) (source := folded) (target := lifted)
      (drainState s0 pending w') (drainState t0 pending w')
      (drainState s' pending w') (drainState t' pending w') events raw n j where
  sourceStep := hsrc
  segment := htgt
  same := span.same
  index := span.index
  before {k pre tk} hk hseg := by
    obtain ⟨tk0, hseg0⟩ := hdet (by have := span.index; omega) hseg
    exact span.before hk hseg0
  after {k pre tk} hjk hk hseg := by
    obtain ⟨tk0, hseg0⟩ := hdet hk hseg
    exact span.after hjk hk hseg0

/-- Transfer `RelR.pre` across `drainState` when the drained entry pairs and `Span` hold. -/
theorem relR_pre_drain
    {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {rc : LiftResumable.ResumableCoverage core runtime folded lifted}
    {s0 t0 s' t' t : FullMachine.State World} {events raw pre : Trace} {n j k : Nat}
    {pending : List (Bool × FullVal)} {w' : World}
    (pairD : LiftResumable.Pair rc (drainState s0 pending w') (drainState t0 pending w'))
    (pairD' : LiftResumable.Pair rc (drainState s' pending w') (drainState t' pending w'))
    (spanD : LiftResumable.Span (runtime := runtime) (source := folded) (target := lifted)
      (drainState s0 pending w') (drainState t0 pending w')
      (drainState s' pending w') (drainState t' pending w') events raw n j)
    (hk : k ≤ j)
    (prefD : Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted)
      (drainState t0 pending w') k pre (drainState t pending w')) :
    LiftResumable.RelR rc (j - k) (drainState t pending w') (drainState s0 pending w') :=
  .pre pairD pairD' spanD hk prefD

/-- Transfer `RelR.post` across `drainState` when the drained `Span`, prefix, and tail `RelR` hold. -/
theorem relR_post_drain
    {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {rc : LiftResumable.ResumableCoverage core runtime folded lifted}
    {s0 t0 s' t' t : FullMachine.State World} {events raw pre : Trace} {n j k r : Nat}
    {pending : List (Bool × FullVal)} {w' : World}
    (spanD : LiftResumable.Span (runtime := runtime) (source := folded) (target := lifted)
      (drainState s0 pending w') (drainState t0 pending w')
      (drainState s' pending w') (drainState t' pending w') events raw n j)
    (hjk : j < k) (hk : k < n)
    (prefD : Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted)
      (drainState t0 pending w') k pre (drainState t pending w'))
    (tailD : LiftResumable.RelR rc r (drainState t' pending w') (drainState s' pending w')) :
    LiftResumable.RelR rc (n - k + r) (drainState t pending w') (drainState s' pending w') :=
  .post spanD hjk hk prefD tailD

/-- Transfer `RelR.stop` across `drainState` when the source remains stopped, the quiet prelude
lifts identically, and `StopMatch` holds on the drained endpoint. -/
theorem relR_stop_drain
    {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {rc : LiftResumable.ResumableCoverage core runtime folded lifted}
    {s t atEnd : FullMachine.State World} {setup : Trace} {r : Nat}
    {pending : List (Bool × FullVal)} {w' : World}
    (noNextD : ∀ events s', LiftGuard.sourceStep runtime folded (drainState s pending w') ≠ .next events s')
    (preludeD : Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted)
      (drainState t pending w') r setup (drainState atEnd pending w'))
    (quiet : eraseInternalEvents setup = [])
    (matchD : LiftResumable.StopMatch rc
      (LiftGuard.sourceStep runtime folded (drainState s pending w'))
      (LiftSsaExt.step runtime lifted (drainState atEnd pending w'))) :
    LiftResumable.RelR rc r (drainState t pending w') (drainState s pending w') :=
  .stop noNextD preludeD quiet matchD

/-- `VisiblePrefix` equivalence directly from `eraseInternalEvents (owed n)` having a finite
realization prefix on the **actual** continuation `trSeq` (no determinism assumption on
`MachEvStep`). -/
theorem visiblePrefix_of_finite_owed_bound {a b owed : Nat → Trace}
    (h0 : owed 0 = [])
    (hstep : ∀ i, eraseInternalEvents (owed i ++ a i) =
      eraseInternalEvents (b i ++ owed (i + 1)))
    (hrealize : ∀ n, ∃ d, eraseInternalEvents (owed n) <+:
      eraseInternalEvents (Opt.FullPassSound.accumulated (fun j => b (n + j)) d)) :
    ∀ visible, VisiblePrefix b visible ↔ VisiblePrefix a visible :=
  visiblePrefix_iff_of_owed h0 hstep hrealize

/-- **`lowered → source` `SafeHopSyncAt` with `hcsLow` fully discharged** via
`Top.LowHop.lowHop_generic_syncAt` and `atSyncChain_of_lowHop_sync`. -/
theorem lowered_to_source_syncAt_closed_low {isa : Spec.Mach.LTS}
    (model : NativeModel isa.St World)
    (prod : Production) (raw : List (Slice Std.U8)) (target : Target)
    (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img : Image)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (run : CutStmtSync.CertifiedRunCutSync prod raw target witness st img)
    (selected : Point → Bool) (source : LiftGuard.SourceProgram)
    {lifted : LiftSsaExt.Program} {input lowered : FullSsa.Program}
    (linked : LiftSsaExt.program st.core (linkExternal model.link) (some st.funIndex) = some lifted)
    (inLinks : Opt.Extracted.CoreToFullSsa.programExt st.core (linkExternal model.link)
      (some st.funIndex) = some input)
    (hopt : st.optimized = st.core)
    (lowLinks : Opt.Extracted.CoreToFullSsa.programExt (loweredProgram st.optimized st.low)
      (linkExternal model.link) (some st.funIndex) = some lowered)
    (call : Opt.FullPassSound.ExportedCall) (process : Process World) (s t : Point)
    (valid : call.ValidFor input)
    (runtimeLinked : input.RuntimeLinked model.runtime)
    (hs : call.entry input = some s) (ht : call.entry lowered = some t)
    (srcStart : FullMachine.State World)
    (safeLow : SafeFromCut
      (addSyncEdge model.runtime (CutStmtSync.commutesOf model.link.names) drainPrefix
        (resumeStep (FullSsa.step model.runtime input)))
      (FullSsa.step model.runtime input) (FullMachine.State.initial s process call.args))
    {canSyncLifted canSyncFolded canSyncSrc : FullMachine.State World → Prop}
    (hcsFold : ∀ {u v},
      (Classical.choice (LiftTailSource.folded_resumableHop_sync
        (commutes := CutStmtSync.commutesOf model.link.names) (drainPrefix := drainPrefix)
        model.runtime selected source srcStart)).hop.sim.related u v →
      canSyncFolded u → canSyncSrc v)
    (hcsProj : ∀ {u v},
      (Classical.choice (LiftProjectStep.projectHopSync
        (commutes := CutStmtSync.commutesOf model.link.names) (drainPrefix := drainPrefix)
        model.runtime linked inLinks s process call.args)).hop.sim.related u v →
      AtSyncChain input u.currentModule u.frame.point.pc → canSyncLifted v)
    (mid : ResumableHopSyncAt model.runtime (CutStmtSync.commutesOf model.link.names) drainPrefix
      canSyncLifted canSyncFolded
      (LiftSsaExt.step model.runtime lifted)
      (LiftGuard.sourceStep model.runtime (LiftIndirect.foldClosureTails selected source))
      (FullMachine.State.initial s process call.args) srcStart) :
    SafeHopSyncAt model.runtime (CutStmtSync.commutesOf model.link.names) drainPrefix
      (isSyncCallSite lowered) canSyncSrc
      (FullSsa.step model.runtime lowered) (LiftGuard.sourceStep model.runtime source)
      (FullMachine.State.initial t process call.args) srcStart := by
  have lift : SafeHopSyncAt model.runtime (CutStmtSync.commutesOf model.link.names) drainPrefix
      (fun u => AtSyncChain input u.currentModule u.frame.point.pc) canSyncSrc
      (FullSsa.step model.runtime input) (LiftGuard.sourceStep model.runtime source)
      (FullMachine.State.initial s process call.args) srcStart := fun _ =>
    liftHopSyncAt_of_mid model.runtime selected source linked inLinks s process call.args srcStart
      hcsFold hcsProj mid
  obtain ⟨_, _, _, spec, _, _⟩ := run
  have hcert : certified cutMode = true := by
    unfold certified cutMode BeamcCore.Orch.build_mode.CERTIFIED_BUILD BeamcCore.Orch.build_mode.CERTIFIED
      BeamcCore.Orch.build_mode.OPT_VERIFY BeamcCore.Orch.build_mode.CUT_SWITCH
    decide
  have hlifts :
      cutMode &&& BeamcCore.Lift.build_mode.CERTIFIED_BUILD =
        BeamcCore.Lift.build_mode.CERTIFIED_BUILD := by
    unfold cutMode BeamcCore.Orch.build_mode.CERTIFIED_BUILD BeamcCore.Orch.build_mode.CERTIFIED
      BeamcCore.Orch.build_mode.OPT_VERIFY BeamcCore.Orch.build_mode.CUT_SWITCH
      BeamcCore.Lift.build_mode.CERTIFIED_BUILD BeamcCore.Lift.build_mode.CERTIFIED
      BeamcCore.Lift.build_mode.OPT_VERIFY
    decide
  letI : CertMode cutMode := ⟨hcert, CutLowHopSync.cutMode_lowerRt', hlifts⟩
  have stage := lowHop_generic_syncAt model.runtime
    (commutes := CutStmtSync.commutesOf model.link.names) (drainPrefix := drainPrefix)
    CutLowHopSync.cutMode_lowerRt' spec.lowered (hopt ▸ inLinks)
    (fun f _ n arity pc found => by unfold linkExternal at found; split at found <;> cases found)
    spec.optimizedIds
  obtain ⟨A', B', hA', hB', _, _, _, hop⟩ := stage
  have inOpt : Opt.Extracted.CoreToFullSsa.programExt st.optimized (linkExternal model.link)
      (some st.funIndex) = some input := hopt ▸ inLinks
  rw [inOpt] at hA'; cases hA'
  rw [lowLinks] at hB'; cases hB'
  obtain ⟨low, pres⟩ := hop call process s t runtimeLinked valid hs ht safeLow
  exact CutChainSync.chainSyncAt lift low (fun rel hcall => atSyncChain_of_lowHop_sync pres rel hcall)

/-- **Top-level CUT `NativeRefinesCut` assembly** combining:
1. `nativeRefinesCut_of_runFactsRel` (`hflush` eliminated via `outer.realized`),
2. `lowered_to_source_syncAt_closed_low` (`hcsLow` closed via `lowHop_generic_syncAt`),
3. `refinesCut_of_chain_and_hop` (`hsusp` eliminated).

The remaining obligations are explicitly `hdiv` (via `hdiv_of_boundariesCut` + owed bound)
and `mid`/`hcsProj` (`hcsMid` via `midHopSyncAt_of_syncWeak` + `RelR` drain preservation). -/
theorem nativeRefinesCut_source_of_closed_low
    {isa : Spec.Mach.LTS} {reds : RedsBackend isa.St}
    {model : NativeModel isa.St World} {obj : Image}
    {i : MachEvInst} {guard : MachEv.State World → Prop}
    (prod : Production) (raw : List (Slice Std.U8)) (target : Target)
    (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img : Image)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (run : CutStmtSync.CertifiedRunCutSync prod raw target witness st img)
    (selected : Point → Bool) (source : LiftGuard.SourceProgram)
    {lifted : LiftSsaExt.Program} {input lowered : FullSsa.Program}
    (linked : LiftSsaExt.program st.core (linkExternal model.link) (some st.funIndex) = some lifted)
    (inLinks : Opt.Extracted.CoreToFullSsa.programExt st.core (linkExternal model.link)
      (some st.funIndex) = some input)
    (hopt : st.optimized = st.core)
    (lowLinks : Opt.Extracted.CoreToFullSsa.programExt (loweredProgram st.optimized st.low)
      (linkExternal model.link) (some st.funIndex) = some lowered)
    (call : Opt.FullPassSound.ExportedCall) (process : Process World) (s t : Point)
    (valid : call.ValidFor input)
    (runtimeLinked : input.RuntimeLinked model.runtime)
    (hs : call.entry input = some s) (ht : call.entry lowered = some t)
    {native : EventState isa.St World} {s0 : MachEv.State World}
    (srcStart : FullMachine.State World)
    (outer : FirstHopI isa reds model obj i guard)
    (rel0 : outer.related native s0 [])
    (rf : RunFactsRel
      (MachEvStep i.arch i.abi i.prog (i.tbl World) model.runtime)
      (Ends i.arch i.abi i.prog (i.tbl World))
      (lowCut model.runtime (CutStmtSync.commutesOf model.link.names) drainPrefix lowered)
      (fun x last final => CutCompose.low model.runtime lowered x = .done last final)
      (fun x => CutCompose.low model.runtime lowered x = .stuck)
      guard (MidStop i.arch i.abi i.prog (i.tbl World)) s0
      (FullMachine.State.initial t process call.args))
    (hprog : ∀ trace reached, EventPath (stripEdge (NativeEdge isa reds model obj)) native trace reached →
      (∃ events next, stripEdge (NativeEdge isa reds model obj) reached events next) ∨
        (∃ last final, EventFinal model.abi.strip reached last final) ∨
        model.abi.strip.failStopAt reached.cpu ∨
        ∃ e, model.abi.strip.envEndAt reached.cpu reached.world e)
    (hdiv : ∀ states events,
      NativeInfiniteRun (stripEdge (NativeEdge isa reds model obj)) native states events →
      ∃ (ss : Nat → FullMachine.State World) (m : Nat → Nat) (y : Nat → Trace),
        ss 0 = FullMachine.State.initial t process call.args ∧ (∀ j, 0 < m j) ∧
        (∀ j, RelSeg (lowCut model.runtime (CutStmtSync.commutesOf model.link.names) drainPrefix lowered)
          (ss j) (m j) (y j) (ss (j + 1))) ∧
        ∀ visible, VisiblePrefix (fun j => (y j).map Event.strip) visible ↔
          VisiblePrefix events visible)
    (safeLow : SafeFromCut
      (addSyncEdge model.runtime (CutStmtSync.commutesOf model.link.names) drainPrefix
        (resumeStep (FullSsa.step model.runtime input)))
      (FullSsa.step model.runtime input) (FullMachine.State.initial s process call.args))
    {canSyncLifted canSyncFolded canSyncSrc : FullMachine.State World → Prop}
    (hcsFold : ∀ {u v},
      (Classical.choice (LiftTailSource.folded_resumableHop_sync
        (commutes := CutStmtSync.commutesOf model.link.names) (drainPrefix := drainPrefix)
        model.runtime selected source srcStart)).hop.sim.related u v →
      canSyncFolded u → canSyncSrc v)
    (hcsProj : ∀ {u v},
      (Classical.choice (LiftProjectStep.projectHopSync
        (commutes := CutStmtSync.commutesOf model.link.names) (drainPrefix := drainPrefix)
        model.runtime linked inLinks s process call.args)).hop.sim.related u v →
      AtSyncChain input u.currentModule u.frame.point.pc → canSyncLifted v)
    (mid : ResumableHopSyncAt model.runtime (CutStmtSync.commutesOf model.link.names) drainPrefix
      canSyncLifted canSyncFolded
      (LiftSsaExt.step model.runtime lifted)
      (LiftGuard.sourceStep model.runtime (LiftIndirect.foldClosureTails selected source))
      (FullMachine.State.initial s process call.args) srcStart)
    (safe : SafeFromCut (sourceStepCutResumed model.runtime model.link.names drainPrefix source)
      (LiftGuard.sourceStep model.runtime source) srcStart) :
    NativeRefinesCut
      (stripEdge (NativeEdge isa reds model obj))
      model.abi.strip
      native
      (sourceStepCutResumed model.runtime model.link.names drainPrefix source)
      (sourceDoneCut model.runtime source)
      (fun x tr x' => stripStep (LiftGuard.sourceStep model.runtime source) x = .blocked tr x')
      srcStart := by
  have hLow := nativeRefinesCut_of_runFactsRel outer rel0 rf hprog hdiv
  have hop := lowered_to_source_syncAt_closed_low model prod raw target witness st img drainPrefix
    run selected source linked inLinks hopt lowLinks call process s t valid runtimeLinked hs ht
    srcStart safeLow hcsFold hcsProj mid
  have hdiv_strip : ∀ states events,
      NativeInfiniteRun (stripEdge (NativeEdge isa reds model obj)) native states events →
      ∃ (ss : Nat → FullMachine.State World) (m : Nat → Nat) (y : Nat → Trace),
        ss 0 = FullMachine.State.initial t process call.args ∧ (∀ j, 0 < m j) ∧
        (∀ j, RelSeg (addSyncEdgeAt model.runtime (CutStmtSync.commutesOf model.link.names)
          drainPrefix (isSyncCallSite lowered)
          (resumeStep (stripStep (FullSsa.step model.runtime lowered))))
          (ss j) (m j) (y j) (ss (j + 1))) ∧
        ∀ visible, VisiblePrefix y visible ↔ VisiblePrefix events visible := by
    intro states events run'
    obtain ⟨ss, m, y, h0, hpos, hseg, hvis⟩ := hdiv states events run'
    refine ⟨ss, m, fun j => (y j).map Event.strip, h0, hpos, fun j => ?_, hvis⟩
    have := relSeg_lowCut_strip (hseg j)
    simpa only [lowCut_eq_addSyncEdgeAt] using this
  exact refinesCut_of_chain_and_hop model obj drainPrefix hLow.prefixes hLow.terminal
    hLow.progress hdiv_strip hop safe

/-- `LiftProjectStep.projectHopSync` paired with exact point equality
(`t.frame.point = s.frame.point`), built directly from `LiftProjectStep.step_projectState`
without modifying `LiftProjectStep.lean`. -/
theorem projectHopSyncAt {core : BeamcCore.Opt.ssa.SsaProgram} {external : Exports}
    {funIndex : Option Opt.Extracted.CoreToFullSsa.FunIndexTable} {lifted : LiftSsaExt.Program}
    {input : FullSsa.Program} (runtime : Runtime World)
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    (linked : LiftSsaExt.program core external funIndex = some lifted)
    (full : Opt.Extracted.CoreToFullSsa.programExt core external funIndex = some input)
    (point : Point) (process : Process World) (args : List FullVal) :
    ∃ hop : ResumableHopSync runtime commutes drainPrefix
        (FullSsa.step runtime input) (LiftSsaExt.step runtime lifted)
        (FullMachine.State.initial point process args) (FullMachine.State.initial point process args),
      ∀ {t s}, hop.hop.sim.related t s →
        t.currentModule = s.currentModule ∧ t.frame.point.pc = s.frame.point.pc := by
  have heq := LiftProjectExt.liftProject_ext linked full
  rw [← heq]
  cases lifted with
  | reference code =>
    exact ⟨.refl runtime commutes drainPrefix _ _, by rintro _ _ rfl; exact ⟨rfl, rfl⟩⟩
  | extended tables blocks =>
    let p := LiftSsaExt.Program.extended tables blocks
    have runs : LiftProjectExt.Runs p := LiftProjectExt.runs_of_link linked full
    have steps (s : FullMachine.State World) (plain : FullMachine.Plain s.stack) :
        FullSsa.step runtime (LiftVertical.project p) (LiftProjectStep.projectState p s) =
            LiftProjectStep.mapStep (LiftProjectStep.projectState p) (LiftSsaExt.step runtime p s) ∧
          FullMachine.PlainResult (LiftSsaExt.step runtime p s) :=
      LiftProjectStep.step_projectState runtime runs s plain
    let sim : Opt.FullPassSound.StutteringSimulation
        (FullSsa.step runtime (LiftVertical.project p)) (LiftSsaExt.step runtime p) := {
      related := fun t s => t = LiftProjectStep.projectState p s ∧ FullMachine.Plain s.stack
      rank := fun _ _ => 0
      continuing := by
        rintro _ s ⟨rfl, plain⟩ output t' executed
        obtain ⟨same, kept⟩ := steps s plain
        rw [same] at executed
        cases hL : LiftSsaExt.step runtime p s <;> rw [hL] at executed kept <;>
          simp only [LiftProjectStep.mapStep, reduceCtorEq, TracedStep.next.injEq] at executed
        obtain ⟨rfl, rfl⟩ := executed
        exact ⟨1, _, _, .cons hL (.nil _), ⟨rfl, kept⟩, by rw [List.append_nil], fun zero => by omega⟩
      finished := by
        rintro _ s ⟨rfl, plain⟩ output final executed
        rw [(steps s plain).1] at executed
        cases hL : LiftSsaExt.step runtime p s <;> rw [hL] at executed <;>
          simp only [LiftProjectStep.mapStep, reduceCtorEq, TracedStep.done.injEq] at executed
        obtain ⟨rfl, rfl⟩ := executed
        exact ⟨0, [], _, s, .nil s, hL, rfl⟩
      suspended := by
        rintro _ s ⟨rfl, plain⟩ output t' executed
        obtain ⟨same, kept⟩ := steps s plain
        rw [same] at executed
        cases hL : LiftSsaExt.step runtime p s <;> rw [hL] at executed kept <;>
          simp only [LiftProjectStep.mapStep, reduceCtorEq, TracedStep.blocked.injEq] at executed
        obtain ⟨rfl, rfl⟩ := executed
        exact ⟨0, [], _, s, _, .nil s, hL, ⟨rfl, kept⟩, rfl⟩ }
    exact ⟨{
      hop := ResumableHop.ofStuttering sim ⟨rfl, fun c m => by cases m⟩ (by
        rintro _ s ⟨rfl, plain⟩ stuck
        rw [(steps s plain).1] at stuck
        cases hL : LiftSsaExt.step runtime p s <;> rw [hL] at stuck <;>
          simp only [LiftProjectStep.mapStep, reduceCtorEq] at stuck
        exact ⟨0, [], s, .nil s, hL⟩)
      sync := {
        pid_eq := by rintro _ s ⟨rfl, -⟩; rfl
        world_eq := by rintro _ s ⟨rfl, -⟩; rfl
        drain := by rintro _ s pending w' ⟨rfl, plain⟩ _; exact ⟨rfl, plain⟩ } },
      by rintro _ s ⟨rfl, -⟩; exact ⟨rfl, rfl⟩⟩

/-- **Compose `lowHop_generic_syncAt` + `projectHopSyncAt` directly into `LiftSsaExt`**:
any `isSyncCallSite` in `lowered` transfers to `AtSyncChain (LiftVertical.project lifted)` at the
exact current `LiftSsaExt` point, and is strictly disjoint from `WaitPair`. -/
theorem atSyncChain_of_lowHop_and_projectHopSyncAt
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {external : Exports} {funIndex : Option Opt.Extracted.CoreToFullSsa.FunIndexTable}
    {lifted : LiftSsaExt.Program} {input lowered : FullSsa.Program}
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    (linked : LiftSsaExt.program core external funIndex = some lifted)
    (full : Opt.Extracted.CoreToFullSsa.programExt core external funIndex = some input)
    {s t : Point} {process : Process World} {args : List FullVal}
    {low : ResumableHopSync runtime commutes drainPrefix
      (FullSsa.step runtime lowered) (FullSsa.step runtime input)
      (FullMachine.State.initial t process args) (FullMachine.State.initial s process args)}
    (pres : ∀ {u v}, low.hop.sim.related u v →
      AtSyncChainOf Sim.SsaToMach.LowerRtReductionTrace.ErasableCheck lowered u.currentModule u.frame.point.pc →
      AtSyncChainOf Sim.SsaToMach.LowerRtReductionTrace.ErasableCheck input v.currentModule v.frame.point.pc)
    {u v r : FullMachine.State World}
    (relLow : low.hop.sim.related u v)
    (relProj : (projectHopSyncAt runtime (commutes := commutes) (drainPrefix := drainPrefix)
      linked full s process args).choose.hop.sim.related v r)
    (hs : isSyncCallSite lowered u) :
    AtSyncChain (LiftVertical.project lifted) r.currentModule r.frame.point.pc ∧
    ∀ {src : LiftGuard.SourceProgram} {a : FullMachine.State World},
      ¬ LiftReceiveWait.WaitPair runtime src lifted core a r := by
  have heq := LiftProjectExt.liftProject_ext linked full
  have hpt := (projectHopSyncAt runtime (commutes := commutes) (drainPrefix := drainPrefix)
    linked full s process args).choose_spec relProj
  have hc := atSyncChain_of_lowHop_sync pres relLow hs
  rw [← heq, hpt.1, hpt.2] at hc
  exact ⟨hc, fun wp => not_waitPair_of_atSyncChain_project hc wp⟩

/-- **Direct reuse of `CutWhole.realized_preOf` / `realized_oweL` via `oweW_cases`**:
every owed lag `oweW` on the whole-program instance is either empty or `Realized` in `≤ 1`
source step (`low P.runtime P.code σs`), with **zero** `MachEvStep` determinism assumption. -/
theorem oweW_realized_le_one
    (P : RouteB.Checker.CutWhole.WProg World) (mabi : MachEv.Abi)
    (R : RouteB.Checker.CutWhole.WRun P mabi)
    (Stack : List (RouteB.Checker.CutWhole.Kont World) →
      FullMachine.State World → MachEv.State World → Prop)
    (x : RouteB.Checker.Idx) (σs : FullMachine.State World) (k : Nat × Nat)
    (hrel : RouteB.Checker.RelI
      (RouteB.Checker.CutWhole.wholeChecked P mabi R Stack) x σs k) :
    RouteB.Checker.CutWhole.oweW P (RouteB.Checker.CutDepth.cutOf x) σs k = [] ∨
    Realized (stepEdge (CutCompose.low P.runtime P.code))
      (EndsUpTo (stepEnds (CutCompose.low P.runtime P.code))) σs
      (RouteB.Checker.CutWhole.oweW P (RouteB.Checker.CutDepth.cutOf x) σs k) := by
  by_cases hne : RouteB.Checker.CutWhole.oweW P (RouteB.Checker.CutDepth.cutOf x) σs k = []
  · exact .inl hne
  · exact .inr (RouteB.Checker.CutWhole.realizeOb_whole P mabi R Stack x σs k hrel hne)

/-- On an infinite run where `CutCompose.low P.runtime P.code σs` takes a `.next tr σ'` step,
every nonempty `oweW` is **literally** `tr` (flushed in exactly 1 source step, zero determinism
assumption). -/
theorem oweW_eq_of_next
    (P : RouteB.Checker.CutWhole.WProg World) (c : Option Nat)
    (σs σ' : FullMachine.State World) (k : Nat × Nat) (tr : Trace)
    (hnext : CutCompose.low P.runtime P.code σs = .next tr σ') :
    RouteB.Checker.CutWhole.oweW P c σs k = [] ∨
    RouteB.Checker.CutWhole.oweW P c σs k = tr := by
  rcases RouteB.Checker.CutWhole.oweW_cases P c σs k with h | h | h
  · exact .inl h
  · right
    rw [h]
    unfold RouteB.Checker.CutWhole.preOf
    rw [hnext]
  · right
    rw [h]
    unfold RouteB.Checker.CutWhole.oweL
    rw [hnext]

/-- If `CutCompose.low` takes `.next hd σ1` at the start of `y j` (`y j = hd ++ tl`), then
`eraseInternalEvents (oweW P c σs k)` is immediately a prefix of `eraseInternalEvents (y j)`
(zero `MachEvStep` determinism assumption). -/
theorem oweW_prefix_of_next_append
    (P : RouteB.Checker.CutWhole.WProg World) (c : Option Nat)
    (σs σ1 : FullMachine.State World) (k : Nat × Nat) (hd tl : Trace)
    (hnext : CutCompose.low P.runtime P.code σs = .next hd σ1) :
    eraseInternalEvents (RouteB.Checker.CutWhole.oweW P c σs k) <+:
      eraseInternalEvents (hd ++ tl) := by
  rw [eraseInternalEvents_append]
  rcases oweW_eq_of_next P c σs σ1 k hd hnext with h0 | heq
  · rw [h0]; exact ⟨_, rfl⟩
  · rw [heq]; exact ⟨_, rfl⟩

/-- **`hflushInner` for `hdiv_of_boundariesCut`**: from a strictly increasing sequence of
boundary indices `k j`, the `D.At` running invariant, and the 1-step `oweW` flush witness,
prove `VisiblePrefix y visible ↔ VisiblePrefix τ.ev visible` with zero `MachEvStep`
determinism assumption. -/
theorem visiblePrefix_of_oweW_chain
    (ev : Nat → Trace) (k : Nat → Nat) (y o : Nat → Trace)
    (hk : ∀ j, k j < k (j + 1))
    (hat : ∀ j, eraseInternalEvents (runEvents ev (k j)) =
      eraseInternalEvents (Opt.FullPassSound.accumulated y j ++ o j))
    (hflush : ∀ j, ∃ d, eraseInternalEvents (o j) <+:
      eraseInternalEvents (Opt.FullPassSound.accumulated (fun i => y (j + i)) d)) :
    ∀ visible, VisiblePrefix y visible ↔ VisiblePrefix ev visible := by
  have hk_ge : ∀ j, j ≤ k j := by
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => have := hk j; omega
  intro visible
  constructor
  · rintro ⟨j, suf, h⟩
    refine ⟨k j, suf ++ eraseInternalEvents (o j), ?_⟩
    rw [← runEvents_eq_accumulated, hat j, eraseInternalEvents_append, h, List.append_assoc]
  · rintro ⟨n, suf, h⟩
    have hn_le : n ≤ k n := hk_ge n
    obtain ⟨ext, hext⟩ : ∃ ext, eraseInternalEvents (Opt.FullPassSound.accumulated ev (k n)) =
        eraseInternalEvents (Opt.FullPassSound.accumulated ev n) ++ ext := by
      rw [show k n = n + (k n - n) by omega, accumulated_add, eraseInternalEvents_append]
      exact ⟨_, rfl⟩
    have hpre : visible <+:
        eraseInternalEvents (Opt.FullPassSound.accumulated y n) ++ eraseInternalEvents (o n) := by
      rw [← eraseInternalEvents_append, ← hat n, runEvents_eq_accumulated, hext, h, List.append_assoc]
      exact ⟨_, rfl⟩
    obtain ⟨d, sufD, hD⟩ := hflush n
    have hpre2 : visible <+:
        eraseInternalEvents (Opt.FullPassSound.accumulated y (n + d)) := by
      rw [accumulated_add y n d, eraseInternalEvents_append]
      exact hpre.trans ((List.prefix_append_right_inj _).mpr ⟨sufD, hD⟩)
    obtain ⟨suf2, hsuf2⟩ := hpre2
    exact ⟨n + d, suf2, hsuf2.symm⟩

/-- Every single step of `lowCut` either executes `CutCompose.low` (flushing any nonempty `oweW`
immediately via `oweW_eq_of_next`), or is a silent `SyncStep` (`tr = []`) that leaves `frame`,
`stack`, and `regs` unchanged. -/
theorem lowCut_step_flush_or_silent
    (P : RouteB.Checker.CutWhole.WProg World)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (c : Option Nat) (k : Nat × Nat)
    {σ σ1 : FullMachine.State World} {hd : Trace}
    (hstep : lowCut P.runtime P.prog.f0Adm drainPrefix P.code σ hd σ1) :
    (CutCompose.low P.runtime P.code σ = .next hd σ1 ∧
      (RouteB.Checker.CutWhole.oweW P c σ k = [] ∨
       RouteB.Checker.CutWhole.oweW P c σ k = hd)) ∨
    (isSyncCallSite P.code σ ∧ hd = [] ∧ ∃ pending w',
      SyncStep P.runtime σ.process.pid P.prog.f0Adm drainPrefix σ.process.world pending w' ∧
      σ1 = drainState σ pending w') := by
  rcases hstep with hbase | hsync
  · exact .inl ⟨hbase, oweW_eq_of_next P c σ σ1 k hd hbase⟩
  · exact .inr hsync

/-- `hdiv_of_boundariesCut` with `hflushInner` discharged by `visiblePrefix_of_oweW_chain`
(no `MachEvStep` determinism assumption). -/
theorem hdiv_of_boundariesCut_oweW
    {isa : Spec.Mach.LTS} {reds : RedsBackend isa.St}
    {model : NativeModel isa.St World} {obj : Image}
    {i : MachEvInst} {guard : MachEv.State World → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {f0Adm : Nat → Nat → Nat → Prop}
    {lowered : FullSsa.Program}
    {native : EventState isa.St World} {s0 : MachEv.State World} {σ0 : FullMachine.State World}
    (outer : FirstHopI isa reds model obj i guard)
    (rel0 : outer.related native s0 [])
    (hguard : ∀ {n tr s}, RelSeg (MachEvStep i.arch i.abi i.prog (i.tbl World) model.runtime) s0 n tr s → guard s)
    (mkBound : ∀ (τ : Traj (MachEvStep i.arch i.abi i.prog (i.tbl World) model.runtime) s0),
      τ.len = none →
      Σ (D : RouteB.Checker.FollowCut.BoundariesCut
          (MachEvStep i.arch i.abi i.prog (i.tbl World) model.runtime)
          (Ends i.arch i.abi i.prog (i.tbl World))
          (lowCut model.runtime f0Adm drainPrefix lowered)
          (fun s last final => CutCompose.low model.runtime lowered s = .done last final) σ0 τ),
        PLift (RouteB.Checker.FollowCutRuns.MacroStepsCut D))
    (hflushOuter : ∀ {raw trSeq owed : Nat → Trace},
      owed 0 = [] →
      (∀ j, eraseInternalEvents (owed j ++ raw j) = eraseInternalEvents (trSeq j ++ owed (j + 1))) →
      ∀ n, ∃ d, eraseInternalEvents (owed n) <+:
        eraseInternalEvents (Opt.FullPassSound.accumulated (fun j => trSeq (n + j)) d))
    (hflushOwe : ∀ (τ : Traj (MachEvStep i.arch i.abi i.prog (i.tbl World) model.runtime) s0)
      (k : Nat → Nat) (y o : Nat → Trace),
      (∀ j, k j < k (j + 1)) →
      (∀ j, eraseInternalEvents (runEvents τ.ev (k j)) =
        eraseInternalEvents (Opt.FullPassSound.accumulated y j ++ o j)) →
      ∀ j, ∃ d, eraseInternalEvents (o j) <+:
        eraseInternalEvents (Opt.FullPassSound.accumulated (fun r => y (j + r)) d)) :
    ∀ states events,
      NativeInfiniteRun (stripEdge (NativeEdge isa reds model obj)) native states events →
      ∃ (s : Nat → FullMachine.State World) (m : Nat → Nat) (y : Nat → Trace),
        s 0 = σ0 ∧ (∀ j, 0 < m j) ∧
        (∀ j, RelSeg (lowCut model.runtime f0Adm drainPrefix lowered) (s j) (m j) (y j) (s (j + 1))) ∧
        ∀ visible, VisiblePrefix (fun j => (y j).map Event.strip) visible ↔
          VisiblePrefix events visible :=
  hdiv_of_boundariesCut outer rel0 hguard mkBound hflushOuter
    (fun τ k y o hk hat => visiblePrefix_of_oweW_chain τ.ev k y o hk hat (hflushOwe τ k y o hk hat))

/-- Along any finite `RelSeg (lowCut ...)` starting at `σ`, either **some** `CutCompose.low`
step executes (yielding its trace head `hd`), or **every** step in the segment is a silent
`SyncStep` (`tr = []`). -/
theorem relSeg_lowCut_first_low_or_all_silent
    (P : RouteB.Checker.CutWhole.WProg World)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    {σ σ' : FullMachine.State World} {m : Nat} {tr : Trace}
    (seg : RelSeg (lowCut P.runtime P.prog.f0Adm drainPrefix P.code) σ m tr σ') :
    (∃ σ1 σ2 hd tl,
      CutCompose.low P.runtime P.code σ1 = .next hd σ2 ∧
      tr = hd ++ tl ∧
      ∃ k0, k0 ≤ m ∧ (k0 = 0 → σ1 = σ)) ∨
    tr = [] := by
  induction seg with
  | nil s => exact .inr rfl
  | @cons x y z n hd tl hstep rest ih =>
    rcases hstep with hbase | ⟨_, rfl, _, _, _, rfl⟩
    · exact .inl ⟨x, y, hd, tl, hbase, rfl, 0, Nat.zero_le _, fun _ => rfl⟩
    · rcases ih with ⟨σ1, σ2, hd', tl', hlow, rfl, k0, hk0, _⟩ | rfl
      · exact .inl ⟨σ1, σ2, hd', tl', hlow, by simp, k0 + 1, by omega, fun h => by omega⟩
      · exact .inr rfl

/-- Build the `mkBound` argument of `hdiv_of_boundariesCut_oweW` directly from
`FollowCut.FollowedCut` + `MacroFactsCut.macroStepsCut_of`. -/
def mkBound_of_macroFactsCut
    {P : RouteB.Checker.CutWhole.WProg World} {mabi : MachEv.Abi}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {s0 : MachEv.State World} {σ0 : FullMachine.State World}
    (F : ∀ τ : Traj (RouteB.Checker.CutWholeRuns.edgeW P mabi) s0,
      RouteB.Checker.FollowCut.FollowedCut P mabi drainPrefix σ0 τ)
    (mf : ∀ τ, RouteB.Checker.MacroFactsCut.MacroFactsCut (F τ))
    (τ : Traj (RouteB.Checker.CutWholeRuns.edgeW P mabi) s0) :
    Σ (D : RouteB.Checker.FollowCut.BoundariesCut
        (RouteB.Checker.CutWholeRuns.edgeW P mabi)
        (MachEv.Ends P.arch mabi P.prog P.tbl)
        (lowCut P.runtime P.prog.f0Adm drainPrefix P.code)
        (fun s last final => CutCompose.low P.runtime P.code s = .done last final) σ0 τ),
      PLift (RouteB.Checker.FollowCutRuns.MacroStepsCut D) :=
  ⟨(F τ).boundaries, ⟨RouteB.Checker.MacroFactsCut.macroStepsCut_of (mf τ)⟩⟩

/-- End-to-end `hdiv` obligation of `nativeRefinesCut_source_of_closed_low` assembled from
`FollowedCut`, `MacroFactsCut`, `mkBound_of_macroFactsCut`, and `hdiv_of_boundariesCut_oweW`. -/
theorem hdiv_of_followedCut_run
    {isa : Spec.Mach.LTS} {reds : RedsBackend isa.St}
    {model : NativeModel isa.St World} {obj : Image}
    {i : MachEvInst} {guard : MachEv.State World → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {P : RouteB.Checker.CutWhole.WProg World}
    {native : EventState isa.St World} {s0 : MachEv.State World} {σ0 : FullMachine.State World}
    (harch : P.arch = i.arch) (hprog : P.prog = i.prog) (htbl : P.tbl = i.tbl World)
    (hruntime : P.runtime = model.runtime)
    (outer : FirstHopI isa reds model obj i guard)
    (rel0 : outer.related native s0 [])
    (hguard : ∀ {n tr s}, RelSeg (MachEvStep i.arch i.abi i.prog (i.tbl World) model.runtime) s0 n tr s → guard s)
    (F : ∀ τ : Traj (RouteB.Checker.CutWholeRuns.edgeW P i.abi) s0,
      RouteB.Checker.FollowCut.FollowedCut P i.abi drainPrefix σ0 τ)
    (mf : ∀ τ, RouteB.Checker.MacroFactsCut.MacroFactsCut (F τ))
    (hflushOuter : ∀ {raw trSeq owed : Nat → Trace},
      owed 0 = [] →
      (∀ j, eraseInternalEvents (owed j ++ raw j) = eraseInternalEvents (trSeq j ++ owed (j + 1))) →
      ∀ n, ∃ d, eraseInternalEvents (owed n) <+:
        eraseInternalEvents (Opt.FullPassSound.accumulated (fun j => trSeq (n + j)) d))
    (hflushOwe : ∀ (τ : Traj (RouteB.Checker.CutWholeRuns.edgeW P i.abi) s0)
      (k : Nat → Nat) (y o : Nat → Trace),
      (∀ j, k j < k (j + 1)) →
      (∀ j, eraseInternalEvents (runEvents τ.ev (k j)) =
        eraseInternalEvents (Opt.FullPassSound.accumulated y j ++ o j)) →
      ∀ j, ∃ d, eraseInternalEvents (o j) <+:
        eraseInternalEvents (Opt.FullPassSound.accumulated (fun r => y (j + r)) d)) :
    ∀ states events,
      NativeInfiniteRun (stripEdge (NativeEdge isa reds model obj)) native states events →
      ∃ (s : Nat → FullMachine.State World) (m : Nat → Nat) (y : Nat → Trace),
        s 0 = σ0 ∧ (∀ j, 0 < m j) ∧
        (∀ j, RelSeg (lowCut model.runtime P.prog.f0Adm drainPrefix P.code) (s j) (m j) (y j) (s (j + 1))) ∧
        ∀ visible, VisiblePrefix (fun j => (y j).map Event.strip) visible ↔
          VisiblePrefix events visible := by
  have he : ∀ (a : Arch) (pr : MachEv.Prog) (tb : MachEv.AbiTable World) (rt : Runtime World),
      P.arch = a → P.prog = pr → P.tbl = tb → P.runtime = rt →
      ∀ (outer' : RankedSimulationRel (NativeEdge isa reds model obj) (EventFinal model.abi)
          (MachEvStep a i.abi pr tb rt) (EndsUpTo (Ends a i.abi pr tb)) guard)
        (rel0' : outer'.related native s0 [])
        (hg' : ∀ {n tr s}, RelSeg (MachEvStep a i.abi pr tb rt) s0 n tr s → guard s),
      ∀ states events,
        NativeInfiniteRun (stripEdge (NativeEdge isa reds model obj)) native states events →
        ∃ (s : Nat → FullMachine.State World) (m : Nat → Nat) (y : Nat → Trace),
          s 0 = σ0 ∧ (∀ j, 0 < m j) ∧
          (∀ j, RelSeg (lowCut rt P.prog.f0Adm drainPrefix P.code) (s j) (m j) (y j) (s (j + 1))) ∧
          ∀ visible, VisiblePrefix (fun j => (y j).map Event.strip) visible ↔
            VisiblePrefix events visible := by
    rintro _ _ _ _ rfl rfl rfl rfl outer' rel0' hg' states events run
    obtain ⟨raw, rawRun, hmap⟩ := unstrip_relInfiniteRun run
    obtain ⟨_, sSeq, kSeq, trSeq, owedSeq, hs0, howed0, hseg, _, heq, hprog'⟩ :=
      lift_nativeInfiniteRun_to_machEv outer' rel0' hg' rawRun.1 rawRun.2
    have hvis1 : ∀ visible, VisiblePrefix trSeq visible ↔ VisiblePrefix raw visible :=
      visiblePrefix_iff_of_owed howed0 heq (hflushOuter howed0 heq)
    obtain ⟨originStates, originEvents, machRun, hvis2⟩ :=
      flatten_relSegs sSeq kSeq trSeq hseg hprog'
    rw [hs0] at machRun
    let τ : Traj (RouteB.Checker.CutWholeRuns.edgeW P i.abi) s0 :=
      relInfiniteRun_to_traj machRun
    let D := (F τ).boundaries
    have M : RouteB.Checker.FollowCutRuns.MacroStepsCut D :=
      RouteB.Checker.MacroFactsCut.macroStepsCut_of (mf τ)
    obtain ⟨k, K, trAcc, σ, o, w, m, y, hσ0, htr0, hk, hm, hsegY, htrSucc, hat, _⟩ :=
      CutSelHopSync.chain_of_boundariesCut M rfl
    have htrEq : ∀ j, trAcc j = Opt.FullPassSound.accumulated y j := by
      intro j
      induction j with
      | zero => exact htr0
      | succ j ih => simp only [htrSucc, ih, Opt.FullPassSound.accumulated]
    have hvis3 : ∀ visible, VisiblePrefix y visible ↔ VisiblePrefix τ.ev visible :=
      visiblePrefix_of_oweW_chain τ.ev k y o hk
        (fun j => by rw [← htrEq j]; exact (hat j).2.2)
        (hflushOwe τ k y o hk (fun j => by rw [← htrEq j]; exact (hat j).2.2))
    refine ⟨σ, m, y, hσ0, hm, hsegY, fun visible => ?_⟩
    have hvisAll : ∀ w', VisiblePrefix y w' ↔ VisiblePrefix raw w' :=
      fun w' => (hvis3 w').trans ((hvis2 w').trans (hvis1 w'))
    have visiblePrefix_strip_iff : ∀ (evs : Nat → Trace) vis,
        VisiblePrefix (fun j => (evs j).map Event.strip) vis ↔
          ∃ w', w'.map Event.strip = vis ∧ VisiblePrefix evs w' := by
      intro evs vis
      have hacc : ∀ n, Opt.FullPassSound.accumulated (fun j => (evs j).map Event.strip) n =
          (Opt.FullPassSound.accumulated evs n).map Event.strip := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => simp [Opt.FullPassSound.accumulated, ih, List.map_append]
      constructor
      · rintro ⟨n, suf, h⟩
        rw [hacc, eraseInternalEvents_map_strip] at h
        obtain ⟨w', s, hw, hwm, _⟩ := List.map_eq_append_iff.mp h
        exact ⟨w', hwm, n, s, hw⟩
      · rintro ⟨w', rfl, n, s, hw⟩
        exact ⟨n, s.map Event.strip, by rw [hacc, eraseInternalEvents_map_strip, hw, List.map_append]⟩
    have hstripY : VisiblePrefix (fun j => (y j).map Event.strip) visible ↔
        VisiblePrefix (fun j => (raw j).map Event.strip) visible := by
      rw [visiblePrefix_strip_iff, visiblePrefix_strip_iff]
      constructor
      · rintro ⟨w', rfl, hw⟩; exact ⟨w', rfl, (hvisAll w').mp hw⟩
      · rintro ⟨w', rfl, hw⟩; exact ⟨w', rfl, (hvisAll w').mpr hw⟩
    simpa only [hmap] using hstripY
  exact he i.arch i.prog (i.tbl World) model.runtime harch hprog htbl hruntime outer rel0 hguard

/-- For `rc := resumableSyncOf`, any `Pair rc s t` gives `t.process.pid = s.process.pid`,
`t.process.world = s.process.world`, and (given `SyncStep` commutation on the underlying
`PairsSync` pair) transfers directly to `Pair rc (drainState s pending w') (drainState t pending w')`. -/
theorem pair_resumableSyncOf_drain
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {start booted landed s t : FullMachine.State World}
    {prefixEvents : Trace}
    (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted)
      booted prefixEvents landed)
    (quiet : eraseInternalEvents prefixEvents = [])
    (covered : JoinedCoveredSync runtime commutes drainPrefix core folded lifted start landed
      (fun a b => LiftMixed.StatesAgree core lifted a b ∨
        LiftReceiveWait.WaitPair runtime folded lifted core a b))
    (hp : LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered) s t)
    (hnotWait : ¬ LiftReceiveWait.WaitPair runtime folded lifted core s t)
    (hnotBoot : ¬ (s = start ∧ t = booted)) :
    t.process.pid = s.process.pid ∧
    t.process.world = s.process.world ∧
    ∀ pending w',
      SyncStep runtime s.process.pid commutes drainPrefix s.process.world pending w' →
      LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered)
        (drainState s pending w') (drainState t pending w') := by
  obtain ⟨e, l, entry, srcR, tgtR, hrel⟩ := hp
  have hpairs : PairsSync runtime commutes drainPrefix lifted start booted landed
      (fun a b => LiftMixed.StatesAgree core lifted a b ∨
        LiftReceiveWait.WaitPair runtime folded lifted core a b) s t := hrel
  obtain ⟨agree, tgtSyncR⟩ := statesAgree_of_pairsSync_not_wait hpairs hnotWait hnotBoot
  refine ⟨(statesAgree_pid_eq agree).symm, (statesAgree_world_eq agree).symm, ?_⟩
  intro pending w' hsync
  have hsyncT : SyncStep runtime t.process.pid commutes drainPrefix t.process.world pending w' := by
    rw [← statesAgree_pid_eq agree, ← statesAgree_world_eq agree]
    exact hsync
  have srcSyncR : ReachableSync runtime commutes drainPrefix
      (resumeStep (LiftGuard.sourceStep runtime folded)) start s := by
    obtain ⟨tr, hsteps⟩ := srcR
    have go : ∀ {a b : FullMachine.State World} {tr : Trace},
        ReachableSync runtime commutes drainPrefix
          (resumeStep (LiftGuard.sourceStep runtime folded)) start a →
        Opt.Extracted.ProgramSimulation.Steps (LiftGuard.sourceStep runtime folded) a tr b →
        ReachableSync runtime commutes drainPrefix
          (resumeStep (LiftGuard.sourceStep runtime folded)) start b := by
      intro a b tr ha hs
      induction hs with
      | refl => exact ha
      | @next x y z head _ hd _ ih => exact ih (.step ha (tr := head) (by simp [resumeStep, hd]))
    exact go entry.1 hsteps
  let entry' : (resumableSyncOf prefixSteps quiet covered).Entry
      (drainState s pending w') (drainState t pending w') :=
    ⟨.drain srcSyncR hsync, pairsSync_drain_agree agree tgtSyncR hsyncT⟩
  exact ⟨drainState s pending w', drainState t pending w', entry',
    ⟨[], .refl _⟩, ⟨[], .refl _⟩,
    (resumableSyncOf prefixSteps quiet covered).cover entry' |>.initial⟩

/-- `WaitPair` implies `process.pid` agreement. -/
theorem waitPair_pid_eq
    {runtime : Runtime World} {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {s r : FullMachine.State World}
    (hw : LiftReceiveWait.WaitPair runtime source program core s r) :
    s.process.pid = r.process.pid := by
  cases hw with
  | intro _ _ _ _ _ _ _ _ _ hproc _ =>
    simpa using congrArg Process.pid hproc

/-- `WaitPair` implies `process.world` agreement. -/
theorem waitPair_world_eq
    {runtime : Runtime World} {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {s r : FullMachine.State World}
    (hw : LiftReceiveWait.WaitPair runtime source program core s r) :
    s.process.world = r.process.world := by
  cases hw with
  | intro _ _ _ _ _ _ _ _ _ hproc _ =>
    simpa using congrArg Process.world hproc

/-- **`WaitPair` is preserved identically under `drainState`.** Every field depends only on
`frame`/`stack`/`currentModule` or quantifies universally over `process`, and `drainProc` preserves
`{ s.process with reds := 0 } = { r.process with reds := 0 }`. -/
theorem waitPair_drainState
    {runtime : Runtime World} {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {s r : FullMachine.State World} {pending : List (Bool × FullVal)} {w' : World}
    (hw : LiftReceiveWait.WaitPair runtime source program core s r) :
    LiftReceiveWait.WaitPair runtime source program core
      (drainState s pending w') (drainState r pending w') := by
  cases hw with
  | intro hsrc htgt hval hjump hargs hpath harr hexp hsaved hproc hatWait =>
    refine .intro hsrc htgt hval hjump hargs hpath harr hexp hsaved ?_ hatWait
    exact congrArg (fun p : Process World =>
      { p with world := w', mailbox := CertCheck.WorldAhead.enqueueAll p.mailbox pending }) hproc

/-- **`pair_resumableSyncOf_drain` with ZERO `hnotWait` hypothesis!** Covers both `StatesAgree`
and `WaitPair` uniformly under `drainState`. -/
theorem pair_resumableSyncOf_drain_any_wait
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {start booted landed s t : FullMachine.State World}
    {prefixEvents : Trace}
    (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted)
      booted prefixEvents landed)
    (quiet : eraseInternalEvents prefixEvents = [])
    (covered : JoinedCoveredSync runtime commutes drainPrefix core folded lifted start landed
      (fun a b => LiftMixed.StatesAgree core lifted a b ∨
        LiftReceiveWait.WaitPair runtime folded lifted core a b))
    (hp : LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered) s t)
    (hnotBoot : ¬ (s = start ∧ t = booted)) :
    t.process.pid = s.process.pid ∧
    t.process.world = s.process.world ∧
    ∀ pending w',
      SyncStep runtime s.process.pid commutes drainPrefix s.process.world pending w' →
      LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered)
        (drainState s pending w') (drainState t pending w') := by
  obtain ⟨e, l, entry, srcR, tgtR, hrel⟩ := hp
  have hpairs : PairsSync runtime commutes drainPrefix lifted start booted landed
      (fun a b => LiftMixed.StatesAgree core lifted a b ∨
        LiftReceiveWait.WaitPair runtime folded lifted core a b) s t := hrel
  have srcSyncR : ReachableSync runtime commutes drainPrefix
      (resumeStep (LiftGuard.sourceStep runtime folded)) start s := by
    obtain ⟨tr, hsteps⟩ := srcR
    have go : ∀ {a b : FullMachine.State World} {tr : Trace},
        ReachableSync runtime commutes drainPrefix
          (resumeStep (LiftGuard.sourceStep runtime folded)) start a →
        Opt.Extracted.ProgramSimulation.Steps (LiftGuard.sourceStep runtime folded) a tr b →
        ReachableSync runtime commutes drainPrefix
          (resumeStep (LiftGuard.sourceStep runtime folded)) start b := by
      intro a b tr ha hs
      induction hs with
      | refl => exact ha
      | @next x y z head _ hd _ ih => exact ih (.step ha (tr := head) (by simp [resumeStep, hd]))
    exact go entry.1 hsteps
  rcases hpairs with ⟨hboth, tgtSyncR⟩ | hb
  · rcases hboth with hagree | hwait
    · refine ⟨(statesAgree_pid_eq hagree).symm, (statesAgree_world_eq hagree).symm, ?_⟩
      intro pending w' hsync
      have hsyncT : SyncStep runtime t.process.pid commutes drainPrefix t.process.world pending w' := by
        rw [← statesAgree_pid_eq hagree, ← statesAgree_world_eq hagree]; exact hsync
      let entry' : (resumableSyncOf prefixSteps quiet covered).Entry
          (drainState s pending w') (drainState t pending w') :=
        ⟨.drain srcSyncR hsync, pairsSync_drain_agree hagree tgtSyncR hsyncT⟩
      exact ⟨drainState s pending w', drainState t pending w', entry',
        ⟨[], .refl _⟩, ⟨[], .refl _⟩,
        (resumableSyncOf prefixSteps quiet covered).cover entry' |>.initial⟩
    · refine ⟨(waitPair_pid_eq hwait).symm, (waitPair_world_eq hwait).symm, ?_⟩
      intro pending w' hsync
      have hsyncT : SyncStep runtime t.process.pid commutes drainPrefix t.process.world pending w' := by
        rw [← waitPair_pid_eq hwait, ← waitPair_world_eq hwait]; exact hsync
      have hpairs' : PairsSync runtime commutes drainPrefix lifted start booted landed
          (fun a b => LiftMixed.StatesAgree core lifted a b ∨
            LiftReceiveWait.WaitPair runtime folded lifted core a b)
          (drainState s pending w') (drainState t pending w') :=
        Or.inl ⟨Or.inr (waitPair_drainState hwait), .drain tgtSyncR hsyncT⟩
      let entry' : (resumableSyncOf prefixSteps quiet covered).Entry
          (drainState s pending w') (drainState t pending w') :=
        ⟨.drain srcSyncR hsync, hpairs'⟩
      exact ⟨drainState s pending w', drainState t pending w', entry',
        ⟨[], .refl _⟩, ⟨[], .refl _⟩,
        (resumableSyncOf prefixSteps quiet covered).cover entry' |>.initial⟩
  · exact absurd hb hnotBoot

/-- Clean 4-case `RelR` dispatcher proving `canSyncOfSyncWeak` for `resumableSyncOf` at any state
`t` whose `RelR` witness admits `drainState` commutation across its active span/prelude. -/
theorem canSyncOfSyncWeak_of_relR
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {start booted landed t : FullMachine.State World}
    {waiting : FullMachine.State World → FullMachine.State World → Prop}
    {prefixEvents : Trace}
    (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted)
      booted prefixEvents landed)
    (quiet : eraseInternalEvents prefixEvents = [])
    (covered : JoinedCoveredSync runtime commutes drainPrefix core folded lifted start landed
      (fun a b => LiftMixed.StatesAgree core lifted a b ∨ waiting a b))
    (hpre : ∀ {s0 t0 s' t' : FullMachine.State World} {events raw pre : Trace} {r n j k : Nat},
      LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered) s0 t0 →
      LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered) s' t' →
      LiftResumable.Span (runtime := runtime) (source := folded) (target := lifted)
        s0 t0 s' t' events raw n j →
      k ≤ j →
      Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted) t0 k pre t →
      r = j - k →
      t.process.pid = s0.process.pid ∧
      t.process.world = s0.process.world ∧
      ∀ pending w',
        SyncStep runtime s0.process.pid commutes drainPrefix s0.process.world pending w' →
        ∃ r', LiftResumable.RelR (resumableSyncOf prefixSteps quiet covered) r'
          (drainState t pending w') (drainState s0 pending w'))
    (hpost : ∀ {s0 t0 s' t' : FullMachine.State World} {events raw pre : Trace} {r n j k r0 : Nat},
      LiftResumable.Span (runtime := runtime) (source := folded) (target := lifted)
        s0 t0 s' t' events raw n j →
      j < k → k < n →
      Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted) t0 k pre t →
      LiftResumable.RelR (resumableSyncOf prefixSteps quiet covered) r0 t' s' →
      r = n - k + r0 →
      t.process.pid = s'.process.pid ∧
      t.process.world = s'.process.world ∧
      ∀ pending w',
        SyncStep runtime s'.process.pid commutes drainPrefix s'.process.world pending w' →
        ∃ r', LiftResumable.RelR (resumableSyncOf prefixSteps quiet covered) r'
          (drainState t pending w') (drainState s' pending w'))
    (hstop : ∀ {s atEnd : FullMachine.State World} {setup : Trace} {r : Nat},
      (∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s') →
      Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted) t r setup atEnd →
      eraseInternalEvents setup = [] →
      LiftResumable.StopMatch (resumableSyncOf prefixSteps quiet covered)
        (LiftGuard.sourceStep runtime folded s) (LiftSsaExt.step runtime lifted atEnd) →
      t.process.pid = s.process.pid ∧
      t.process.world = s.process.world ∧
      ∀ pending w',
        SyncStep runtime s.process.pid commutes drainPrefix s.process.world pending w' →
        ∃ r', LiftResumable.RelR (resumableSyncOf prefixSteps quiet covered) r'
          (drainState t pending w') (drainState s pending w'))
    (herased : ∀ {s s' : FullMachine.State World} {events : Trace},
      LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered) s t →
      LiftGuard.sourceStep runtime folded s = .next events s' →
      eraseInternalEvents events = [] →
      LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered) s' t →
      LiftReverse.sourceRank folded s' < LiftReverse.sourceRank folded s →
      t.process.pid = s.process.pid ∧
      t.process.world = s.process.world ∧
      ∀ pending w',
        SyncStep runtime s.process.pid commutes drainPrefix s.process.world pending w' →
        ∃ r', LiftResumable.RelR (resumableSyncOf prefixSteps quiet covered) r'
          (drainState t pending w') (drainState s pending w')) :
    canSyncOfSyncWeak prefixSteps quiet covered t := by
  intro s ⟨r, hrel⟩
  cases hrel with
  | pre pair0 pair' span hk pref => exact hpre pair0 pair' span hk pref rfl
  | post span hjk hk pref tail => exact hpost span hjk hk pref tail rfl
  | stop noNext prelude hq hmatch => exact hstop noNext prelude hq hmatch
  | erased pair hsrc hq pair' hrank => exact herased pair hsrc hq pair' hrank

/-- Transfer `RelR.erased` across `drainState` when the source step commutes with `drainState`
and both boundary `Pair`s preserve `drainState`. -/
theorem relR_erased_drain
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {rc : LiftResumable.ResumableCoverage core runtime folded lifted}
    {s s' t : FullMachine.State World} {events : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (pairD : LiftResumable.Pair rc (drainState s pending w') (drainState t pending w'))
    (hsrcD : LiftGuard.sourceStep runtime folded (drainState s pending w') =
      .next events (drainState s' pending w'))
    (hq : eraseInternalEvents events = [])
    (pairD' : LiftResumable.Pair rc (drainState s' pending w') (drainState t pending w'))
    (hrankD : LiftReverse.sourceRank folded (drainState s' pending w') <
      LiftReverse.sourceRank folded (drainState s pending w')) :
    LiftResumable.RelR rc 0 (drainState t pending w') (drainState s pending w') :=
  .erased pairD hsrcD hq pairD' hrankD

/-- **`hcsMid` at any `ResumableCoverage` built from `resumableSyncOf`**:
directly wires `canSyncOfSyncWeak_of_relR` into `midHopSyncAt_of_syncWeak` once `RelR`
admits `drainState` commutation at every `t` satisfying `AtSyncChain` (or a weaker `guard`). -/
noncomputable def midHopSyncAt_of_relR_drain
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {start booted landed : FullMachine.State World}
    {waiting : FullMachine.State World → FullMachine.State World → Prop}
    {prefixEvents : Trace}
    (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted)
      booted prefixEvents landed)
    (quiet : eraseInternalEvents prefixEvents = [])
    (covered : JoinedCoveredSync runtime commutes drainPrefix core folded lifted start landed
      (fun a b => LiftMixed.StatesAgree core lifted a b ∨ waiting a b))
    {canSyncFolded : FullMachine.State World → Prop}
    (hcs : ∀ {t s}, (resumableSyncOf prefixSteps quiet covered).simulation.related t s →
      canSyncOfSyncWeak prefixSteps quiet covered t → canSyncFolded s) :
    ResumableHopSyncAt runtime commutes drainPrefix
      (canSyncOfSyncWeak prefixSteps quiet covered) canSyncFolded
      (LiftSsaExt.step runtime lifted)
      (LiftGuard.sourceStep runtime folded)
      booted start :=
  midHopSyncAt_of_syncWeak prefixSteps quiet covered hcs

/-- `FullSsa.Term` control terminators that never read or write `process.mailbox` or
`process.world` (everything except `recvWait`, `recvWaitForever`, and external calls). -/
def isPureControlTerm : FullSsa.Term → Prop
  | .branch _ | .condBr _ _ _ | .callDirect _ _ _ | .reenterLocal _ _
  | .callWorker _ _ _ _ | .checkReductions _ | .ret _ | .retMany _ => True
  | _ => False

/-- Any `isPureControlTerm` in `FullSsa.execTerm` commutes identically with `drainState` and
leaves `process.pid` and `process.world` unchanged. -/
theorem fullSsa_execTerm_pure_drain
    {runtime : Runtime World} {p : FullSsa.Program}
    {s s' : FullMachine.State World} {term : FullSsa.Term} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hpure : isPureControlTerm term)
    (hnext : FullSsa.execTerm runtime p s term = .next ev s') :
    FullSsa.execTerm runtime p (drainState s pending w') term = .next ev (drainState s' pending w') ∧
    s'.process.pid = s.process.pid ∧
    s'.process.world = s.process.world := by
  cases term with
  | branch target =>
    simp only [FullSsa.execTerm, FullMachine.jump, FullMachine.State.charge,
      FullMachine.State.atPc, drainState] at hnext ⊢
    by_cases hle : target ≤ s.frame.point.pc
    · simp only [hle, ↓reduceIte, TracedStep.next.injEq] at hnext ⊢
      obtain ⟨rfl, rfl⟩ := hnext
      exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    · simp only [hle, ↓reduceIte, TracedStep.next.injEq] at hnext ⊢
      obtain ⟨rfl, rfl⟩ := hnext
      exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  | condBr c yes no =>
    simp only [FullSsa.execTerm] at hnext ⊢
    cases hc : c.read s.frame.regs with
    | none => simp [hc] at hnext
    | some v =>
      cases v <;> simp only [hc, reduceCtorEq] at hnext ⊢
      rename_i b
      have hedge : ∀ (e : FullSsa.Edge),
          FullSsa.execEdge runtime s e = .next ev s' →
          FullSsa.execEdge runtime (drainState s pending w') e =
            .next ev (drainState s' pending w') ∧
          s'.process.pid = s.process.pid ∧
          s'.process.world = s.process.world := by
        intro e he
        unfold FullSsa.execEdge at he ⊢
        simp only [show (drainState s pending w').frame.regs = s.frame.regs from rfl]
        cases hargs : e.arguments.mapM (fun (dst, operand) =>
            (operand.read s.frame.regs).map (dst, ·)) with
        | none => simp [hargs] at he
        | some args =>
          simp only [hargs, FullMachine.jump, FullMachine.State.charge,
            FullMachine.State.atPc, FullMachine.State.withRegs, drainState] at he ⊢
          by_cases hle : e.target ≤ s.frame.point.pc
          · simp only [hle, ↓reduceIte, TracedStep.next.injEq] at he ⊢
            obtain ⟨rfl, rfl⟩ := he
            exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
          · simp only [hle, ↓reduceIte, TracedStep.next.injEq] at he ⊢
            obtain ⟨rfl, rfl⟩ := he
            exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      simp only [show (drainState s pending w').frame.regs = s.frame.regs from rfl, hc]
      cases b
      · exact hedge no hnext
      · exact hedge yes hnext
  | callDirect target args mode =>
    simp only [FullSsa.execTerm] at hnext ⊢
    cases hargs : args.mapM (FullSsa.Operand.read s.frame.regs) with
    | none => simp [hargs] at hnext
    | some vals =>
      simp only [hargs, FullMachine.callLocal, FullMachine.State.charge,
        FullMachine.enterCall, drainState] at hnext ⊢
      cases mode <;> simp only [TracedStep.prepend, TracedStep.next.injEq] at hnext ⊢ <;>
        (try obtain ⟨rfl, rfl⟩ := hnext; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩) <;>
        (split at hnext <;> simp only [TracedStep.next.injEq] at hnext ⊢ <;>
          obtain ⟨rfl, rfl⟩ := hnext <;> exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩)
  | reenterLocal target args =>
    simp only [FullSsa.execTerm] at hnext ⊢
    cases hargs : args.mapM (FullSsa.Operand.read s.frame.regs) with
    | none => simp [hargs] at hnext
    | some vals =>
      simp only [hargs, FullMachine.State.charge, drainState, TracedStep.next.injEq] at hnext ⊢
      obtain ⟨rfl, rfl⟩ := hnext
      exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  | callWorker target params args mode =>
    simp only [FullSsa.execTerm] at hnext ⊢
    cases hargs : args.mapM (FullSsa.Operand.read s.frame.regs) with
    | none => simp [hargs] at hnext
    | some vals =>
      simp only [show (drainState s pending w').frame.regs = s.frame.regs from rfl, hargs] at hnext ⊢
      by_cases hacc : CallRep.acceptsAll params vals = true
      · simp only [hacc, ↓reduceIte, FullMachine.callLocal, FullMachine.State.charge,
          FullMachine.enterCall, drainState] at hnext ⊢
        cases mode <;> simp only [TracedStep.prepend, TracedStep.next.injEq] at hnext ⊢ <;>
          obtain ⟨rfl, rfl⟩ := hnext <;> exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      · simp [hacc] at hnext
  | checkReductions cost =>
    simp only [FullSsa.execTerm, FullMachine.State.charge, FullMachine.State.advance,
      drainState, TracedStep.next.injEq] at hnext ⊢
    obtain ⟨rfl, rfl⟩ := hnext
    exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  | ret op =>
    simp only [FullSsa.execTerm] at hnext ⊢
    cases hop : op.read s.frame.regs with
    | none => simp [hop] at hnext
    | some val =>
      simp only [show (drainState s pending w').frame.regs = s.frame.regs from rfl,
        hop, FullMachine.returnValue, FullMachine.returnValues] at hnext ⊢
      cases hs : s.stack with
      | nil => simp [hs] at hnext
      | cons cont rest =>
        simp only [hs, drainState] at hnext ⊢
        cases hw : cont.frame.regs.writeMany (cont.workerDsts.getD [cont.dst]) [val] with
        | none => simp [hw] at hnext
        | some regs =>
          simp only [hw, TracedStep.next.injEq] at hnext ⊢
          obtain ⟨rfl, rfl⟩ := hnext
          exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  | retMany ops =>
    simp only [FullSsa.execTerm] at hnext ⊢
    cases hops : ops.mapM (FullSsa.Operand.read s.frame.regs) with
    | none => simp [hops] at hnext
    | some vals =>
      simp only [show (drainState s pending w').frame.regs = s.frame.regs from rfl,
        hops, FullMachine.returnValues] at hnext ⊢
      cases hs : s.stack with
      | nil => cases vals with
        | nil => simp [hs] at hnext
        | cons v vs => cases vs <;> simp [hs] at hnext
      | cons cont rest =>
        simp only [hs, drainState] at hnext ⊢
        cases hw : cont.frame.regs.writeMany (cont.workerDsts.getD [cont.dst]) vals with
        | none => simp [hw] at hnext
        | some regs =>
          simp only [hw, TracedStep.next.injEq] at hnext ⊢
          obtain ⟨rfl, rfl⟩ := hnext
          exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  | _ => cases hpure

/-- `LiftGuard.sourceStep` on any `.data`, `.raise`, or `.trim` instruction never inspects
`process.mailbox` or `process.world`, so it commutes identically with `drainState`. -/
theorem liftGuard_pure_source_drain
    {runtime : Runtime World} {tables : FullBeam.Program}
    {code : Nat → Array LiftGuard.SourceInstruction}
    {s s' : FullMachine.State World} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hpure : match (code s.currentModule)[s.frame.point.pc]? with
      | some (.data _) | some (.raise _) | some (.trim _) => True
      | _ => False)
    (hnext : LiftGuard.sourceStep runtime (.extended tables code) s = .next ev s') :
    LiftGuard.sourceStep runtime (.extended tables code) (drainState s pending w') =
      .next ev (drainState s' pending w') ∧
    s'.process.pid = s.process.pid ∧
    s'.process.world = s.process.world := by
  simp only [LiftGuard.sourceStep] at hnext ⊢
  cases hf : (code s.currentModule)[s.frame.point.pc]? with
  | none => rw [hf] at hpure; exact hpure.elim
  | some ins =>
    rw [hf] at hpure hnext
    simp only [show (drainState s pending w').currentModule = s.currentModule from rfl,
      show (drainState s pending w').frame.point.pc = s.frame.point.pc from rfl, hf]
    cases ins with
    | data d =>
      dsimp only at hnext ⊢
      unfold LiftGuard.SourceData.step at hnext ⊢
      cases hd : (do
          let operands ← d.args.mapM (FullBeam.Src.read s.frame.regs)
          let results ← d.op.eval operands
          s.frame.regs.writeMany d.writes results) with
      | none => simp only [hd, show (drainState s pending w').frame.regs = s.frame.regs from rfl] at hnext; cases hnext
      | some regs =>
        simp only [hd, show (drainState s pending w').frame.regs = s.frame.regs from rfl,
          FullMachine.State.advance, FullMachine.State.withRegs, drainState,
          TracedStep.next.injEq] at hnext ⊢
        obtain ⟨rfl, rfl⟩ := hnext
        exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    | raise r =>
      dsimp only at hnext ⊢
      unfold LiftGuard.SourceRaise.step at hnext ⊢
      have hunwind : ∀ (proc : Process World) (exc : Exception) (fr : FullMachine.Frame)
          (stk : List FullMachine.Continuation),
          FullMachine.unwind proc exc fr stk = .next ev s' →
          FullMachine.unwind { proc with
            world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending }
            exc fr stk = .next ev (drainState s' pending w') ∧
          s'.process.pid = proc.pid ∧
          s'.process.world = proc.world := by
        intro proc exc fr stk
        induction stk generalizing fr with
        | nil =>
          cases hh : fr.handlers with
          | nil => simp [FullMachine.unwind, hh]
          | cons h hs =>
            simp only [FullMachine.unwind, hh, TracedStep.next.injEq]
            rintro ⟨rfl, rfl⟩
            exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
        | cons cont rest ih =>
          cases hh : fr.handlers with
          | cons h hs =>
            simp only [FullMachine.unwind, hh, TracedStep.next.injEq]
            rintro ⟨rfl, rfl⟩
            exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
          | nil =>
            cases hc : cont.callHandler with
            | some h =>
              simp only [FullMachine.unwind, hh, hc, TracedStep.next.injEq]
              rintro ⟨rfl, rfl⟩
              exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
            | none =>
              simp only [FullMachine.unwind, hh, hc]
              exact ih cont.frame
      cases hr : r.reason s.frame.regs with
      | none => simp [hr] at hnext
      | some reason =>
        simp only [hr, show (drainState s pending w').frame.regs = s.frame.regs from rfl,
          FullMachine.State.raise] at hnext ⊢
        exact hunwind s.process ⟨.error, reason, .nil⟩ s.frame s.stack hnext
    | trim t =>
      dsimp only at hnext ⊢
      simp only [LiftGuard.SourceTrim.step, drainState, FullMachine.State.advance,
        TracedStep.next.injEq] at hnext ⊢
      obtain ⟨rfl, rfl⟩ := hnext
      exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    | _ => exact hpure.elim

/-- `LiftGuard.sourceStep` on `.guard` or `.select` never reads or writes `process.mailbox` or
`process.world`, so it commutes identically with `drainState`. -/
theorem liftGuard_guard_select_drain
    {runtime : Runtime World} {tables : FullBeam.Program}
    {code : Nat → Array LiftGuard.SourceInstruction}
    {s s' : FullMachine.State World} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hgs : match (code s.currentModule)[s.frame.point.pc]? with
      | some (.guard _) | some (.select _) => True
      | _ => False)
    (hnext : LiftGuard.sourceStep runtime (.extended tables code) s = .next ev s') :
    LiftGuard.sourceStep runtime (.extended tables code) (drainState s pending w') =
      .next ev (drainState s' pending w') ∧
    s'.process.pid = s.process.pid ∧
    s'.process.world = s.process.world := by
  simp only [LiftGuard.sourceStep] at hnext ⊢
  cases hf : (code s.currentModule)[s.frame.point.pc]? with
  | none => rw [hf] at hgs; exact hgs.elim
  | some ins =>
    rw [hf] at hgs hnext
    simp only [show (drainState s pending w').currentModule = s.currentModule from rfl,
      show (drainState s pending w').frame.point.pc = s.frame.point.pc from rfl, hf]
    cases ins with
    | guard g =>
      dsimp only at hnext ⊢
      unfold LiftGuard.SourceGuard.step at hnext ⊢
      cases hs : g.subject.read s.frame.regs with
      | none => simp [hs] at hnext
      | some val =>
        simp only [hs, show (drainState s pending w').frame.regs = s.frame.regs from rfl] at hnext ⊢
        by_cases hdef : g.guard.defined val = true
        · simp only [hdef, ↓reduceIte] at hnext ⊢
          by_cases htest : g.guard.test val = true
          · simp only [htest, ↓reduceIte, FullMachine.State.advance, drainState,
              TracedStep.next.injEq] at hnext ⊢
            obtain ⟨rfl, rfl⟩ := hnext
            exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
          · simp only [htest, Bool.false_eq_true, ↓reduceIte, FullMachine.jump,
              FullMachine.State.charge, FullMachine.State.atPc, drainState] at hnext ⊢
            by_cases hle : g.failure ≤ s.frame.point.pc
            · simp only [hle, ↓reduceIte, TracedStep.next.injEq] at hnext ⊢
              obtain ⟨rfl, rfl⟩ := hnext
              exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
            · simp only [hle, ↓reduceIte, TracedStep.next.injEq] at hnext ⊢
              obtain ⟨rfl, rfl⟩ := hnext
              exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
        · simp [hdef] at hnext
    | select sel =>
      dsimp only at hnext ⊢
      unfold LiftGuard.SourceSelect.step at hnext ⊢
      cases ho : sel.operand.read s.frame.regs with
      | none => simp [ho] at hnext
      | some val =>
        cases hc : sel.readCases s.frame.regs with
        | none => simp [ho, hc] at hnext
        | some cs =>
          simp only [ho, hc, show (drainState s pending w').frame.regs = s.frame.regs from rfl,
            FullMachine.jump, FullMachine.State.charge, FullMachine.State.atPc,
            drainState] at hnext ⊢
          by_cases hle : LiftSsaExt.selectDestination sel.kind val cs sel.fallback ≤ s.frame.point.pc
          · simp only [hle, ↓reduceIte, TracedStep.next.injEq] at hnext ⊢
            obtain ⟨rfl, rfl⟩ := hnext
            exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
          · simp only [hle, ↓reduceIte, TracedStep.next.injEq] at hnext ⊢
            obtain ⟨rfl, rfl⟩ := hnext
            exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    | _ => exact hgs.elim

/-- `FullMachine.unwind` never reads or writes `process.mailbox` or `process.world`, so any
`.next` unwinding step commutes identically with `drainState`. -/
theorem unwind_drain
    {proc : Process World} {exc : Exception} {fr : FullMachine.Frame}
    {stk : List FullMachine.Continuation} {ev : Trace} {s' : FullMachine.State World}
    {pending : List (Bool × FullVal)} {w' : World}
    (hnext : FullMachine.unwind proc exc fr stk = .next ev s') :
    FullMachine.unwind { proc with
      world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending }
      exc fr stk = .next ev (drainState s' pending w') ∧
    s'.process.pid = proc.pid ∧
    s'.process.world = proc.world := by
  induction stk generalizing fr with
  | nil =>
    cases hh : fr.handlers with
    | nil => simp [FullMachine.unwind, hh] at hnext
    | cons h hs =>
      simp only [FullMachine.unwind, hh, TracedStep.next.injEq] at hnext ⊢
      obtain ⟨rfl, rfl⟩ := hnext
      exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  | cons cont rest ih =>
    cases hh : fr.handlers with
    | cons h hs =>
      simp only [FullMachine.unwind, hh, TracedStep.next.injEq] at hnext ⊢
      obtain ⟨rfl, rfl⟩ := hnext
      exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    | nil =>
      cases hc : cont.callHandler with
      | some h =>
        simp only [FullMachine.unwind, hh, hc, TracedStep.next.injEq] at hnext ⊢
        obtain ⟨rfl, rfl⟩ := hnext
        exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      | none =>
        simp only [FullMachine.unwind, hh, hc] at hnext ⊢
        exact ih hnext

/-- All 6 exception-handler `FullSsa.Term` constructors (`installHandler`, `removeTry`,
`landingPad`, `raiseTryClause`, `finishCatch`, `throwException`) commute identically with
`drainState`. -/
theorem fullSsa_execTerm_handler_drain
    {runtime : Runtime World} {p : FullSsa.Program}
    {s s' : FullMachine.State World} {term : FullSsa.Term} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hhand : match term with
      | .installHandler _ _ _ | .removeTry _ | .landingPad _
      | .raiseTryClause _ | .finishCatch _ | .throwException _ _ _ => True
      | _ => False)
    (hnext : FullSsa.execTerm runtime p s term = .next ev s') :
    FullSsa.execTerm runtime p (drainState s pending w') term = .next ev (drainState s' pending w') ∧
    s'.process.pid = s.process.pid ∧
    s'.process.world = s.process.world := by
  have hpop : ∀ (slot : Nat) (kind : FullMachine.HandlerKind),
      FullMachine.popHandler s slot kind = .next ev s' →
      FullMachine.popHandler (drainState s pending w') slot kind =
        .next ev (drainState s' pending w') ∧
      s'.process.pid = s.process.pid ∧
      s'.process.world = s.process.world := by
    intro slot kind hp
    unfold FullMachine.popHandler at hp ⊢
    cases hh : s.frame.handlers with
    | nil => simp [hh] at hp
    | cons h rest =>
      simp only [show (drainState s pending w').frame.handlers = s.frame.handlers from rfl, hh] at hp ⊢
      by_cases hcond : (h.slot == slot && h.kind == kind) = true
      · simp only [hcond, ↓reduceIte, FullMachine.State.advance, drainState,
          TracedStep.next.injEq] at hp ⊢
        obtain ⟨rfl, rfl⟩ := hp
        exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      · simp [hcond] at hp
  cases term with
  | installHandler slot target kind =>
    simp only [FullSsa.execTerm, FullMachine.pushHandler, FullMachine.State.advance,
      drainState, TracedStep.next.injEq] at hnext ⊢
    obtain ⟨rfl, rfl⟩ := hnext
    exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  | removeTry slot => exact hpop slot .tryHandler hnext
  | landingPad slot =>
    simp only [FullSsa.execTerm, FullMachine.tryCase] at hnext ⊢
    cases hc : s.frame.caught with
    | none => simp [hc] at hnext
    | some pair =>
      rcases pair with ⟨h, exc⟩
      simp only [show (drainState s pending w').frame.caught = s.frame.caught from rfl, hc] at hnext ⊢
      by_cases hcond : (h.slot == slot && h.kind == .tryHandler) = true
      · simp only [hcond, ↓reduceIte, FullMachine.State.advance, drainState,
          TracedStep.next.injEq] at hnext ⊢
        obtain ⟨rfl, rfl⟩ := hnext
        exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      · simp [hcond] at hnext
  | raiseTryClause op =>
    simp only [FullSsa.execTerm] at hnext ⊢
    cases ho : op.read s.frame.regs with
    | none => simp [ho] at hnext
    | some val =>
      simp only [show (drainState s pending w').frame.regs = s.frame.regs from rfl,
        ho, FullMachine.tryCaseEnd, FullMachine.State.raise] at hnext ⊢
      exact unwind_drain hnext
  | finishCatch slot =>
    simp only [FullSsa.execTerm, FullMachine.catchEnd] at hnext ⊢
    cases hc : s.frame.caught with
    | none =>
      simp only [show (drainState s pending w').frame.caught = s.frame.caught from rfl, hc] at hnext ⊢
      exact hpop slot .catchHandler hnext
    | some pair =>
      rcases pair with ⟨h, exc⟩
      simp only [show (drainState s pending w').frame.caught = s.frame.caught from rfl, hc] at hnext ⊢
      by_cases hcond : (h.slot == slot && h.kind == .catchHandler) = true
      · simp only [hcond, ↓reduceIte, FullMachine.State.advance, drainState,
          TracedStep.next.injEq] at hnext ⊢
        obtain ⟨rfl, rfl⟩ := hnext
        exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      · simp [hcond] at hnext
  | throwException cls reason stacktrace =>
    simp only [FullSsa.execTerm] at hnext ⊢
    cases hr : reason.read s.frame.regs with
    | none => simp [hr] at hnext
    | some rval =>
      cases hs : stacktrace.read s.frame.regs with
      | none => simp [hr, hs] at hnext
      | some sval =>
        simp only [show (drainState s pending w').frame.regs = s.frame.regs from rfl,
          hr, hs, FullMachine.State.raise] at hnext ⊢
        exact unwind_drain hnext
  | _ => exact hhand.elim

/-- If `CutCompose.low` runs first whenever `oweW ≠ []` (i.e., the silent `SyncStep` branch of
`lowCut` only fires when `oweW = []`), then every `o j = oweW P c (σ j) (k j, 0)` is flushed in
at most **1** segment (`d = 1`) along `y`. -/
theorem owed_flush_of_no_silent_when_owed
    (P : RouteB.Checker.CutWhole.WProg World)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (c : Nat → Option Nat) (σ : Nat → FullMachine.State World)
    (k : Nat → Nat × Nat) (m : Nat → Nat) (y : Nat → Trace)
    (hseg : ∀ j, RelSeg (lowCut P.runtime P.prog.f0Adm drainPrefix P.code)
      (σ j) (m j) (y j) (σ (j + 1)))
    (hpos : ∀ j, 0 < m j)
    (hnoSilent : ∀ j, RouteB.Checker.CutWhole.oweW P (c j) (σ j) (k j) ≠ [] →
      ¬ isSyncCallSite P.code (σ j)) :
    ∀ j, ∃ d, eraseInternalEvents (RouteB.Checker.CutWhole.oweW P (c j) (σ j) (k j)) <+:
      eraseInternalEvents (Opt.FullPassSound.accumulated (fun r => y (j + r)) d) := by
  intro j
  by_cases ho : RouteB.Checker.CutWhole.oweW P (c j) (σ j) (k j) = []
  · exact ⟨0, by rw [ho]; exact ⟨_, rfl⟩⟩
  · refine ⟨1, ?_⟩
    have aux : ∀ {s s' : FullMachine.State World} {n : Nat} {tr : Trace},
        RelSeg (lowCut P.runtime P.prog.f0Adm drainPrefix P.code) s n tr s' →
        0 < n →
        (RouteB.Checker.CutWhole.oweW P (c j) s (k j) ≠ [] → ¬ isSyncCallSite P.code s) →
        RouteB.Checker.CutWhole.oweW P (c j) s (k j) ≠ [] →
        eraseInternalEvents (RouteB.Checker.CutWhole.oweW P (c j) s (k j)) <+:
          eraseInternalEvents tr := by
      intro s s' n tr hs hn hns hne
      cases hs with
      | nil _ => omega
      | @cons _ _ _ _ hd tl hstep _ =>
        rcases hstep with hlow | ⟨hsync, _⟩
        · exact oweW_prefix_of_next_append P (c j) s _ (k j) hd tl hlow
        · exact absurd hsync (hns hne)
    simpa only [Opt.FullPassSound.accumulated, List.nil_append, Nat.add_zero] using
      aux (hseg j) (hpos j) (hnoSilent j) ho

/-- At any `CutWhole.Idx` whose `CutDepth.cutOf` is a `cut`, `resume`, or `lands` index,
`oweW` is identically `[]` (no owed lag can exist on a cut/resume/land boundary). -/
theorem oweW_eq_nil_of_cut_or_land
    (P : RouteB.Checker.CutWhole.WProg World) (σs : FullMachine.State World)
    (σt : Nat × Nat) :
    (∀ g c, RouteB.Checker.CutWhole.oweW P (some (RouteB.Checker.CutWhole.wc (.cut g c))) σs σt = []) ∧
    (∀ w ∈ RouteB.Checker.CutWhole.lands P,
      RouteB.Checker.CutWhole.oweW P (some (RouteB.Checker.CutWhole.wc w)) σs σt = []) :=
  ⟨fun g c => RouteB.Checker.CutWhole.oweW_cut P g c σs σt,
   fun _ hw => RouteB.Checker.CutWhole.oweW_mem_lands P hw σs σt⟩

/-- `FullSsa.execPrim` commutes identically with `drainState` (on both `.values` and `.failed`
branches, reusing `unwind_drain`) whenever `block.op.eval` commutes with draining `pending`
into the process mailbox. -/
theorem fullSsa_execPrim_drain_of_eval
    {runtime : Runtime World} {s s' : FullMachine.State World}
    {block : FullSsa.PrimBlock} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (heval : ∀ args,
      match block.op.eval runtime s.currentModule s.process args with
      | .values defs proc tr =>
        block.op.eval runtime s.currentModule
          (drainState s pending w').process args =
        .values defs { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending } tr ∧
        proc.pid = s.process.pid ∧ proc.world = s.process.world
      | .failed exc proc tr =>
        block.op.eval runtime s.currentModule
          (drainState s pending w').process args =
        .failed exc { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending } tr ∧
        proc.pid = s.process.pid ∧ proc.world = s.process.world
      | .malformed => True)
    (hnext : FullSsa.execPrim runtime s block = .next ev s') :
    FullSsa.execPrim runtime (drainState s pending w') block =
      .next ev (drainState s' pending w') ∧
    s'.process.pid = s.process.pid ∧
    s'.process.world = s.process.world := by
  unfold FullSsa.execPrim at hnext ⊢
  cases hargs : block.args.mapM (FullSsa.Operand.read s.frame.regs) with
  | none => simp [hargs] at hnext
  | some args =>
    have hsp := heval args
    simp only [show (drainState s pending w').frame.regs = s.frame.regs from rfl, hargs] at hnext ⊢
    cases he : block.op.eval runtime s.currentModule s.process args with
    | malformed => simp [he] at hnext
    | values defs proc tr =>
      rw [he] at hsp hnext
      obtain ⟨hdev, hpid, hworld⟩ := hsp
      simp only [show (drainState s pending w').currentModule = s.currentModule from rfl, hdev]
      cases hb : FullSsa.bindResults s.frame.regs block.replacements defs with
      | none => simp [hb] at hnext
      | some params =>
        simp only [hb, FullMachine.State.advance, FullMachine.State.withRegs,
          drainState, TracedStep.next.injEq] at hnext ⊢
        obtain ⟨rfl, rfl⟩ := hnext
        exact ⟨⟨rfl, rfl⟩, hpid, hworld⟩
    | failed exc proc tr =>
      rw [he] at hsp hnext
      obtain ⟨hdev, hpid, hworld⟩ := hsp
      simp only [show (drainState s pending w').currentModule = s.currentModule from rfl, hdev]
      cases hf : block.failBlock with
      | some target =>
        simp only [hf, FullMachine.jump, FullMachine.State.charge,
          FullMachine.State.atPc, drainState] at hnext ⊢
        by_cases hle : target ≤ s.frame.point.pc
        · simp only [hle, ↓reduceIte, TracedStep.prepend, TracedStep.next.injEq] at hnext ⊢
          obtain ⟨rfl, rfl⟩ := hnext
          exact ⟨⟨rfl, rfl⟩, hpid, hworld⟩
        · simp only [hle, ↓reduceIte, TracedStep.prepend, TracedStep.next.injEq] at hnext ⊢
          obtain ⟨rfl, rfl⟩ := hnext
          exact ⟨⟨rfl, rfl⟩, hpid, hworld⟩
      | none =>
        simp only [hf, FullMachine.State.raise] at hnext ⊢
        cases hu : FullMachine.unwind proc exc s.frame s.stack with
        | next uev us =>
          rw [hu] at hnext
          simp only [TracedStep.prepend, TracedStep.next.injEq] at hnext
          obtain ⟨rfl, rfl⟩ := hnext
          obtain ⟨huD, upid, uworld⟩ := unwind_drain (pending := pending) (w' := w') hu
          refine ⟨?_, upid.trans hpid, uworld.trans hworld⟩
          simpa only [drainState, TracedStep.prepend] using congrArg (TracedStep.prepend tr) huD
        | done _ _ => rw [hu] at hnext; cases hnext
        | blocked _ _ => rw [hu] at hnext; cases hnext
        | stuck => rw [hu] at hnext; cases hnext

/-- Unified `drainState` commutation for every `FullSsa.Term` that neither waits on `receive`
nor dispatches an external call (combines `fullSsa_execTerm_pure_drain` and
`fullSsa_execTerm_handler_drain`). -/
theorem fullSsa_execTerm_nonext_drain
    {runtime : Runtime World} {p : FullSsa.Program}
    {s s' : FullMachine.State World} {term : FullSsa.Term} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hne : match term with
      | .recvWait _ _ | .recvWaitForever _
      | .callImport _ _ _ _ | .callClosure _ _ _ | .callApply _ _ _ _ => False
      | _ => True)
    (hnext : FullSsa.execTerm runtime p s term = .next ev s') :
    FullSsa.execTerm runtime p (drainState s pending w') term =
      .next ev (drainState s' pending w') ∧
    s'.process.pid = s.process.pid ∧
    s'.process.world = s.process.world := by
  cases term with
  | branch _ | condBr _ _ _ | callDirect _ _ _ | reenterLocal _ _
  | callWorker _ _ _ _ | checkReductions _ | ret _ | retMany _ =>
    exact fullSsa_execTerm_pure_drain trivial hnext
  | installHandler _ _ _ | removeTry _ | landingPad _
  | raiseTryClause _ | finishCatch _ | throwException _ _ _ =>
    exact fullSsa_execTerm_handler_drain trivial hnext
  | _ => exact hne.elim

/-- `canSyncOfSyncWeak_of_relR` helper closing the `RelR.pre` branch immediately at `k = 0`
(`t = t0`) via `statesAgree_of_pairsSync_not_wait` and `sync_of_statesAgree_reachable`,
without needing `Span` commutation. -/
theorem relR_pre_zero_drain
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {start booted landed s0 t0 t : FullMachine.State World}
    {prefixEvents : Trace}
    (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted)
      booted prefixEvents landed)
    (quiet : eraseInternalEvents prefixEvents = [])
    (covered : JoinedCoveredSync runtime commutes drainPrefix core folded lifted start landed
      (fun a b => LiftMixed.StatesAgree core lifted a b ∨
        LiftReceiveWait.WaitPair runtime folded lifted core a b))
    (pair0 : LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered) s0 t0)
    (pref : Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted) t0 0 [] t)
    (hnotWait : ¬ LiftReceiveWait.WaitPair runtime folded lifted core s0 t0)
    (hnotBoot : ¬ (s0 = start ∧ t0 = booted)) :
    t.process.pid = s0.process.pid ∧
    t.process.world = s0.process.world ∧
    ∀ pending w',
      SyncStep runtime s0.process.pid commutes drainPrefix s0.process.world pending w' →
      (resumableSyncOf prefixSteps quiet covered).simulation.related
        (drainState t pending w') (drainState s0 pending w') := by
  have ht : t = t0 := by cases pref; rfl
  subst ht
  obtain ⟨e, l, entry, srcR, _, hrel⟩ := pair0
  have hpairs : PairsSync runtime commutes drainPrefix lifted start booted landed
      (fun a b => LiftMixed.StatesAgree core lifted a b ∨
        LiftReceiveWait.WaitPair runtime folded lifted core a b) s0 t := hrel
  obtain ⟨agree, tgtSyncR⟩ := statesAgree_of_pairsSync_not_wait hpairs hnotWait hnotBoot
  obtain ⟨tr, hsteps⟩ := srcR
  have go : ∀ {a b : FullMachine.State World} {tr : Trace},
      ReachableSync runtime commutes drainPrefix
        (resumeStep (LiftGuard.sourceStep runtime folded)) start a →
      Opt.Extracted.ProgramSimulation.Steps (LiftGuard.sourceStep runtime folded) a tr b →
      ReachableSync runtime commutes drainPrefix
        (resumeStep (LiftGuard.sourceStep runtime folded)) start b := by
    intro a b tr ha hs
    induction hs with
    | refl => exact ha
    | @next x y z head _ hd _ ih => exact ih (.step ha (tr := head) (by simp [resumeStep, hd]))
  exact sync_of_statesAgree_reachable prefixSteps quiet covered agree (go entry.1 hsteps) tgtSyncR

/-- `FullMachine.invokeResolved` commutes identically with `drainState` on all 3 export cases
(`.function`, `.undefined`, and `.builtin` whenever `runtime.callBif` commutes with draining
`pending` into the process mailbox). -/
theorem invokeResolved_drain_of_bif
    {runtime : Runtime World} {exports : FullMachine.Exports}
    {s s' : FullMachine.State World} {modAtom funAtom : Nat}
    {args : List FullVal} {mode : FullMachine.CallMode} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hbif : ∀ (out : Spec.BifOutcome) (proc : Process World) (tr : Trace),
      exports modAtom funAtom args.length = .builtin →
      runtime.callBif s.process s.currentModule modAtom funAtom args = (out, proc, tr) →
      runtime.callBif (drainState s pending w').process s.currentModule modAtom funAtom args =
        (out, { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending }, tr) ∧
      proc.pid = s.process.pid ∧ proc.world = s.process.world)
    (hnext : FullMachine.invokeResolved runtime exports s modAtom funAtom args mode = .next ev s') :
    FullMachine.invokeResolved runtime exports (drainState s pending w')
      modAtom funAtom args mode = .next ev (drainState s' pending w') ∧
    s'.process.pid = s.process.pid ∧
    s'.process.world = s.process.world := by
  unfold FullMachine.invokeResolved at hnext ⊢
  cases hexp : exports modAtom funAtom args.length with
  | function pc =>
    simp only [hexp, FullMachine.enterCall, drainState] at hnext ⊢
    cases mode <;> simp only [TracedStep.next.injEq] at hnext ⊢ <;>
      (try (obtain ⟨rfl, rfl⟩ := hnext; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩)) <;>
      (cases hst : s.stack with
        | nil => simp [hst] at hnext
        | cons cont rest =>
          simp only [hst, TracedStep.next.injEq] at hnext ⊢
          obtain ⟨rfl, rfl⟩ := hnext; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩)
  | undefined =>
    simp only [hexp, FullMachine.State.raise] at hnext ⊢
    exact unwind_drain hnext
  | builtin =>
    simp only [hexp, show (drainState s pending w').currentModule = s.currentModule from rfl] at hnext ⊢
    cases hc : runtime.callBif s.process s.currentModule modAtom funAtom args with
    | mk out rest =>
      rcases rest with ⟨proc, tr⟩
      have ⟨hcD, hpid, hworld⟩ := hbif out proc tr hexp hc
      rw [hc] at hnext
      rw [hcD]
      dsimp only at hnext ⊢
      cases out with
      | returned val =>
        cases mode with
        | tail =>
          simp only [FullMachine.returnCall, FullMachine.returnValue,
            FullMachine.returnValues] at hnext ⊢
          cases hs : s.stack with
          | nil => simp [hs, TracedStep.prepend] at hnext
          | cons cont rest =>
            simp only [hs, drainState] at hnext ⊢
            cases hw : cont.frame.regs.writeMany (cont.workerDsts.getD [cont.dst]) [val] with
            | none => simp [hw, TracedStep.prepend] at hnext
            | some regs =>
              simp only [hw, TracedStep.prepend, TracedStep.next.injEq] at hnext ⊢
              obtain ⟨rfl, rfl⟩ := hnext
              exact ⟨⟨rfl, rfl⟩, hpid, hworld⟩
        | keep dst =>
          simp only [FullMachine.returnCall, TracedStep.prepend, FullMachine.State.advance,
            FullMachine.State.withRegs, drainState, TracedStep.next.injEq] at hnext ⊢
          obtain ⟨rfl, rfl⟩ := hnext
          exact ⟨⟨rfl, rfl⟩, hpid, hworld⟩
        | keepMany dsts =>
          cases dsts with
          | nil => simp [FullMachine.returnCall, TracedStep.prepend] at hnext
          | cons d ds =>
            cases ds with
            | nil =>
              simp only [FullMachine.returnCall, TracedStep.prepend, FullMachine.State.advance,
                FullMachine.State.withRegs, drainState, TracedStep.next.injEq] at hnext ⊢
              obtain ⟨rfl, rfl⟩ := hnext
              exact ⟨⟨rfl, rfl⟩, hpid, hworld⟩
            | cons _ _ => simp [FullMachine.returnCall, TracedStep.prepend] at hnext
      | raised exc =>
        simp only [FullMachine.State.raise] at hnext ⊢
        cases hu : FullMachine.unwind proc exc s.frame s.stack with
        | next uev us =>
          rw [hu] at hnext
          simp only [TracedStep.prepend, TracedStep.next.injEq] at hnext
          obtain ⟨rfl, rfl⟩ := hnext
          obtain ⟨huD, upid, uworld⟩ := unwind_drain (pending := pending) (w' := w') hu
          refine ⟨?_, upid.trans hpid, uworld.trans hworld⟩
          simpa only [drainState, TracedStep.prepend] using congrArg (TracedStep.prepend tr) huD
        | done _ _ => rw [hu] at hnext; cases hnext
        | blocked _ _ => rw [hu] at hnext; cases hnext
        | stuck => rw [hu] at hnext; cases hnext

/-- Variant of `hdiv_of_followedCut_run` that passes `outer`'s **actual** `sSeq`/`trSeq`/`owedSeq`
trajectory (with `outer.related` and `RelSeg`) directly to `hflushOuter`, avoiding any
`MachEvStep` determinism assumption. -/
theorem hdiv_of_followedCut_run_direct
    {isa : Spec.Mach.LTS} {reds : RedsBackend isa.St}
    {model : NativeModel isa.St World} {obj : Image}
    {i : MachEvInst} {guard : MachEv.State World → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {P : RouteB.Checker.CutWhole.WProg World}
    {native : EventState isa.St World} {s0 : MachEv.State World} {σ0 : FullMachine.State World}
    (harch : P.arch = i.arch) (hprog : P.prog = i.prog) (htbl : P.tbl = i.tbl World)
    (hruntime : P.runtime = model.runtime)
    (outer : FirstHopI isa reds model obj i guard)
    (rel0 : outer.related native s0 [])
    (hguard : ∀ {n tr s}, RelSeg (MachEvStep i.arch i.abi i.prog (i.tbl World) model.runtime) s0 n tr s → guard s)
    (F : ∀ τ : Traj (RouteB.Checker.CutWholeRuns.edgeW P i.abi) s0,
      RouteB.Checker.FollowCut.FollowedCut P i.abi drainPrefix σ0 τ)
    (mf : ∀ τ, RouteB.Checker.MacroFactsCut.MacroFactsCut (F τ))
    (hflushOuter : ∀ {mSeq : Nat → EventState isa.St World} {sSeq : Nat → MachEv.State World}
      {kSeq : Nat → Nat} {raw trSeq owed : Nat → Trace},
      (∀ j, outer.related (mSeq j) (sSeq j) (owed j)) →
      (∀ j, RelSeg (MachEvStep i.arch i.abi i.prog (i.tbl World) model.runtime)
        (sSeq j) (kSeq j) (trSeq j) (sSeq (j + 1))) →
      owed 0 = [] →
      (∀ j, eraseInternalEvents (owed j ++ raw j) = eraseInternalEvents (trSeq j ++ owed (j + 1))) →
      ∀ n, ∃ d, eraseInternalEvents (owed n) <+:
        eraseInternalEvents (Opt.FullPassSound.accumulated (fun j => trSeq (n + j)) d))
    (hflushOwe : ∀ (τ : Traj (RouteB.Checker.CutWholeRuns.edgeW P i.abi) s0)
      (k : Nat → Nat) (y o : Nat → Trace),
      (∀ j, k j < k (j + 1)) →
      (∀ j, eraseInternalEvents (runEvents τ.ev (k j)) =
        eraseInternalEvents (Opt.FullPassSound.accumulated y j ++ o j)) →
      ∀ j, ∃ d, eraseInternalEvents (o j) <+:
        eraseInternalEvents (Opt.FullPassSound.accumulated (fun r => y (j + r)) d)) :
    ∀ states events,
      NativeInfiniteRun (stripEdge (NativeEdge isa reds model obj)) native states events →
      ∃ (s : Nat → FullMachine.State World) (m : Nat → Nat) (y : Nat → Trace),
        s 0 = σ0 ∧ (∀ j, 0 < m j) ∧
        (∀ j, RelSeg (lowCut model.runtime P.prog.f0Adm drainPrefix P.code) (s j) (m j) (y j) (s (j + 1))) ∧
        ∀ visible, VisiblePrefix (fun j => (y j).map Event.strip) visible ↔
          VisiblePrefix events visible := by
  have he : ∀ (a : Arch) (pr : MachEv.Prog) (tb : MachEv.AbiTable World) (rt : Runtime World),
      P.arch = a → P.prog = pr → P.tbl = tb → P.runtime = rt →
      ∀ (outer' : RankedSimulationRel (NativeEdge isa reds model obj) (EventFinal model.abi)
          (MachEvStep a i.abi pr tb rt) (EndsUpTo (Ends a i.abi pr tb)) guard)
        (rel0' : outer'.related native s0 [])
        (hg' : ∀ {n tr s}, RelSeg (MachEvStep a i.abi pr tb rt) s0 n tr s → guard s)
        (hfo' : ∀ {mSeq : Nat → EventState isa.St World} {sSeq : Nat → MachEv.State World}
          {kSeq : Nat → Nat} {raw trSeq owed : Nat → Trace},
          (∀ j, outer'.related (mSeq j) (sSeq j) (owed j)) →
          (∀ j, RelSeg (MachEvStep a i.abi pr tb rt) (sSeq j) (kSeq j) (trSeq j) (sSeq (j + 1))) →
          owed 0 = [] →
          (∀ j, eraseInternalEvents (owed j ++ raw j) = eraseInternalEvents (trSeq j ++ owed (j + 1))) →
          ∀ n, ∃ d, eraseInternalEvents (owed n) <+:
            eraseInternalEvents (Opt.FullPassSound.accumulated (fun j => trSeq (n + j)) d)),
      ∀ states events,
        NativeInfiniteRun (stripEdge (NativeEdge isa reds model obj)) native states events →
        ∃ (s : Nat → FullMachine.State World) (m : Nat → Nat) (y : Nat → Trace),
          s 0 = σ0 ∧ (∀ j, 0 < m j) ∧
          (∀ j, RelSeg (lowCut rt P.prog.f0Adm drainPrefix P.code) (s j) (m j) (y j) (s (j + 1))) ∧
          ∀ visible, VisiblePrefix (fun j => (y j).map Event.strip) visible ↔
            VisiblePrefix events visible := by
    rintro _ _ _ _ rfl rfl rfl rfl outer' rel0' hg' hfo' states events run
    obtain ⟨raw, rawRun, hmap⟩ := unstrip_relInfiniteRun run
    obtain ⟨_, sSeq, kSeq, trSeq, owedSeq, hs0, howed0, hseg, hrel, heq, hprog'⟩ :=
      lift_nativeInfiniteRun_to_machEv outer' rel0' hg' rawRun.1 rawRun.2
    have hvis1 : ∀ visible, VisiblePrefix trSeq visible ↔ VisiblePrefix raw visible :=
      visiblePrefix_iff_of_owed howed0 heq (hfo' hrel hseg howed0 heq)
    obtain ⟨originStates, originEvents, machRun, hvis2⟩ :=
      flatten_relSegs sSeq kSeq trSeq hseg hprog'
    rw [hs0] at machRun
    let τ : Traj (RouteB.Checker.CutWholeRuns.edgeW P i.abi) s0 :=
      relInfiniteRun_to_traj machRun
    let D := (F τ).boundaries
    have M : RouteB.Checker.FollowCutRuns.MacroStepsCut D :=
      RouteB.Checker.MacroFactsCut.macroStepsCut_of (mf τ)
    obtain ⟨k, K, trAcc, σ, o, w, m, y, hσ0, htr0, hk, hm, hsegY, htrSucc, hat, _⟩ :=
      CutSelHopSync.chain_of_boundariesCut M rfl
    have htrEq : ∀ j, trAcc j = Opt.FullPassSound.accumulated y j := by
      intro j
      induction j with
      | zero => exact htr0
      | succ j ih => simp only [htrSucc, ih, Opt.FullPassSound.accumulated]
    have hvis3 : ∀ visible, VisiblePrefix y visible ↔ VisiblePrefix τ.ev visible :=
      visiblePrefix_of_oweW_chain τ.ev k y o hk
        (fun j => by rw [← htrEq j]; exact (hat j).2.2)
        (hflushOwe τ k y o hk (fun j => by rw [← htrEq j]; exact (hat j).2.2))
    refine ⟨σ, m, y, hσ0, hm, hsegY, fun visible => ?_⟩
    have hvisAll : ∀ w', VisiblePrefix y w' ↔ VisiblePrefix raw w' :=
      fun w' => (hvis3 w').trans ((hvis2 w').trans (hvis1 w'))
    have visiblePrefix_strip_iff : ∀ (evs : Nat → Trace) vis,
        VisiblePrefix (fun j => (evs j).map Event.strip) vis ↔
          ∃ w', w'.map Event.strip = vis ∧ VisiblePrefix evs w' := by
      intro evs vis
      have hacc : ∀ n, Opt.FullPassSound.accumulated (fun j => (evs j).map Event.strip) n =
          (Opt.FullPassSound.accumulated evs n).map Event.strip := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => simp [Opt.FullPassSound.accumulated, ih, List.map_append]
      constructor
      · rintro ⟨n, suf, h⟩
        rw [hacc, eraseInternalEvents_map_strip] at h
        obtain ⟨w', s, hw, hwm, _⟩ := List.map_eq_append_iff.mp h
        exact ⟨w', hwm, n, s, hw⟩
      · rintro ⟨w', rfl, n, s, hw⟩
        exact ⟨n, s.map Event.strip, by rw [hacc, eraseInternalEvents_map_strip, hw, List.map_append]⟩
    have hstripY : VisiblePrefix (fun j => (y j).map Event.strip) visible ↔
        VisiblePrefix (fun j => (raw j).map Event.strip) visible := by
      rw [visiblePrefix_strip_iff, visiblePrefix_strip_iff]
      constructor
      · rintro ⟨w', rfl, hw⟩; exact ⟨w', rfl, (hvisAll w').mp hw⟩
      · rintro ⟨w', rfl, hw⟩; exact ⟨w', rfl, (hvisAll w').mpr hw⟩
    simpa only [hmap] using hstripY
  exact he i.arch i.prog (i.tbl World) model.runtime harch hprog htbl hruntime outer rel0 hguard hflushOuter

/-- **Zero-lag closure of `hflushOuter` for `x86FirstHopNative`**: because `X86Block` forces
`owed = []` (`X86FirstHop.lean:377`), every state related by `outer` (`x86FirstHopNative`)
has `owed = []` identically — so `hflushOuter` holds trivially at `d = 0` with **zero**
`MachEvStep` determinism assumption. -/
theorem hflushOuter_of_owed_nil
    {M S : Type} {e1 : M → Trace → M → Prop} {f1 : M → Trace → Final → Prop}
    {e2 : S → Trace → S → Prop} {f2 : S → Trace → Final → Prop} {guard : S → Prop}
    (outer : RankedSimulationRel e1 f1 e2 f2 guard)
    (howedNil : ∀ {t m owed}, outer.related t m owed → owed = [])
    {mSeq : Nat → M} {sSeq : Nat → S} {owed : Nat → Trace}
    (hrel : ∀ j, outer.related (mSeq j) (sSeq j) (owed j))
    (trSeq : Nat → Trace) :
    ∀ n, ∃ d, eraseInternalEvents (owed n) <+:
      eraseInternalEvents (Opt.FullPassSound.accumulated (fun j => trSeq (n + j)) d) :=
  fun n => ⟨0, by rw [howedNil (hrel n)]; exact ⟨_, rfl⟩⟩

/-- Every pair related by a `BlockCover` whose `Block` forces `owed = []` carries `owed = []`. -/
theorem blockCover_owed_nil {T M : Type} {edge : T → Trace → T → Prop}
    {ends : T → Trace → Final → Prop} {halt : T → Prop}
    {midEdge : M → Trace → M → Prop} {midEnds : M → Trace → Final → Prop}
    {stuck : T → M → Prop} {guard : M → Prop}
    (cover : BlockCover edge ends halt midEdge midEnds stuck guard)
    (hblock : ∀ {t m owed}, cover.Block t m owed → owed = [])
    {t : T} {m : M} {owed : Trace} (h : cover.Related t m owed) : owed = [] :=
  hblock h.1.choose_spec.1

/-- Every pair related by `x86Cover` (`x86FirstHop` / `x86FirstHopNative`) carries `owed = []`. -/
theorem x86FirstHop_owed_nil {W : Type} {code : List Std.U8} {relocs : List Reloc}
    {dataAddr : String → Option (BitVec 64)} {abi : EventABI X86St W}
    {runtime : Runtime W} {reds : RedsBackend X86St} {costs : Nat → Option Nat}
    {mabi : MachEv.Abi} {prog : MachEv.Prog} {tbl : MachEv.AbiTable W} {ret : Nat}
    {dep : Nat → Nat → Bool} {start : Nat → Nat → Bool}
    {inv : MachEv.State W → Prop}
    {closed : ∀ {a tr b}, inv a → MachEvStep Arch.x86 mabi prog tbl runtime a tr b → inv b}
    {C : MachEv.State W → Prop}
    {running : RunningPlan code relocs dataAddr abi runtime reds costs mabi prog tbl ret dep start inv C}
    {quiet : CodeQuietX86 code abi} {land : ReturnLandingX86 code abi mabi prog ret}
    {landOk : ∀ {ms : MachEv.State W}, C ms → OffInMemX86 prog ms ∧ MachEv.BinsInMem ms}
    {pcOf : ∀ s, reds.pc s = s.pc} {noSite : costs ret = none}
    {trapNoSite : ∀ p, X86BytesAt code p [15#u8, 11#u8] → costs p = none}
    {t : EventState X86St W} {m : MachEv.State W} {owed : Trace}
    (h : (x86Cover inv closed running quiet land landOk pcOf noSite trapNoSite).Related t m owed) :
    owed = [] :=
  blockCover_owed_nil
    (x86Cover inv closed running quiet land landOk pcOf noSite trapNoSite)
    (fun ⟨hblk, _⟩ => hblk.1) h

/-- `hdiv` completely stripped of `hflushOuter`: any `outer` whose `related` guarantees
`owed = []` (including `x86FirstHop` / `x86FirstHopNative` via `x86FirstHop_owed_nil`) satisfies
`hflushOuter` identically at `d = 0` with zero `MachEvStep` determinism assumption. -/
theorem hdiv_of_followedCut_run_owed_nil
    {isa : Spec.Mach.LTS} {reds : RedsBackend isa.St}
    {model : NativeModel isa.St World} {obj : Image}
    {i : MachEvInst} {guard : MachEv.State World → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {P : RouteB.Checker.CutWhole.WProg World}
    {native : EventState isa.St World} {s0 : MachEv.State World} {σ0 : FullMachine.State World}
    (harch : P.arch = i.arch) (hprog : P.prog = i.prog) (htbl : P.tbl = i.tbl World)
    (hruntime : P.runtime = model.runtime)
    (outer : FirstHopI isa reds model obj i guard)
    (howedNil : ∀ {t m owed}, outer.related t m owed → owed = [])
    (rel0 : outer.related native s0 [])
    (hguard : ∀ {n tr s}, RelSeg (MachEvStep i.arch i.abi i.prog (i.tbl World) model.runtime) s0 n tr s → guard s)
    (F : ∀ τ : Traj (RouteB.Checker.CutWholeRuns.edgeW P i.abi) s0,
      RouteB.Checker.FollowCut.FollowedCut P i.abi drainPrefix σ0 τ)
    (mf : ∀ τ, RouteB.Checker.MacroFactsCut.MacroFactsCut (F τ))
    (hflushOwe : ∀ (τ : Traj (RouteB.Checker.CutWholeRuns.edgeW P i.abi) s0)
      (k : Nat → Nat) (y o : Nat → Trace),
      (∀ j, k j < k (j + 1)) →
      (∀ j, eraseInternalEvents (runEvents τ.ev (k j)) =
        eraseInternalEvents (Opt.FullPassSound.accumulated y j ++ o j)) →
      ∀ j, ∃ d, eraseInternalEvents (o j) <+:
        eraseInternalEvents (Opt.FullPassSound.accumulated (fun r => y (j + r)) d)) :
    ∀ states events,
      NativeInfiniteRun (stripEdge (NativeEdge isa reds model obj)) native states events →
      ∃ (s : Nat → FullMachine.State World) (m : Nat → Nat) (y : Nat → Trace),
        s 0 = σ0 ∧ (∀ j, 0 < m j) ∧
        (∀ j, RelSeg (lowCut model.runtime P.prog.f0Adm drainPrefix P.code) (s j) (m j) (y j) (s (j + 1))) ∧
        ∀ visible, VisiblePrefix (fun j => (y j).map Event.strip) visible ↔
          VisiblePrefix events visible :=
  hdiv_of_followedCut_run_direct harch hprog htbl hruntime outer rel0 hguard F mf
    (fun hrel _ _ _ => hflushOuter_of_owed_nil outer howedNil hrel _)
    hflushOwe

/-- `FullMachine.enterLocalFun` never reads or writes `process.mailbox` or `process.world`, so
any `.next` step commutes identically with `drainState`. -/
theorem enterLocalFun_drain
    {runtime : Runtime World} {funs : FullMachine.FunEntries}
    {s s' : FullMachine.State World} {funVal : FullVal}
    {modAtom index arity : Nat} {captures args : List FullVal}
    {mode : FullMachine.CallMode} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hnext : FullMachine.enterLocalFun runtime funs s funVal modAtom index arity captures args mode =
      .next ev s') :
    FullMachine.enterLocalFun runtime funs (drainState s pending w') funVal modAtom index arity
      captures args mode = .next ev (drainState s' pending w') ∧
    s'.process.pid = s.process.pid ∧
    s'.process.world = s.process.world := by
  unfold FullMachine.enterLocalFun at hnext ⊢
  by_cases hlen : args.length ≠ arity
  · rw [if_pos hlen] at hnext ⊢
    simp only [FullMachine.State.raise, drainState] at hnext ⊢
    exact unwind_drain hnext
  · rw [if_neg hlen] at hnext ⊢
    cases hf : funs modAtom index with
    | none => simp only [hf, FullMachine.State.raise, drainState] at hnext ⊢; exact unwind_drain hnext
    | some entry =>
      simp only [hf] at hnext ⊢
      by_cases hsig : entry.signature = ⟨arity, captures.length⟩
      · rw [if_pos hsig] at hnext ⊢
        simp only [FullMachine.enterCall, drainState] at hnext ⊢
        cases mode <;> simp only [TracedStep.next.injEq] at hnext ⊢ <;>
          obtain ⟨rfl, rfl⟩ := hnext <;> exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      · rw [if_neg hsig] at hnext ⊢
        simp only [FullMachine.State.raise, drainState] at hnext ⊢
        exact unwind_drain hnext

/-- `FullMachine.invokeExport` (covering `callExt`, `apply`, and `callFun` export dispatch)
commutes identically with `drainState` whenever the resolved `.builtin` call commutes with
draining `pending` into the process mailbox. -/
theorem invokeExport_drain_of_bif
    {runtime : Runtime World} {exports : FullMachine.Exports} {funs : FullMachine.FunEntries}
    {s s' : FullMachine.State World} {modAtom funAtom : Nat}
    {args : List FullVal} {mode : FullMachine.CallMode} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hbif : ∀ (s1 : FullMachine.State World) (m f : Nat) (xs : List FullVal)
      (out : Spec.BifOutcome) (proc : Process World) (tr : Trace),
      s1.currentModule = s.currentModule →
      s1.process.pid = s.process.pid →
      s1.process.world = s.process.world →
      s1.process.mailbox = s.process.mailbox →
      exports m f xs.length = .builtin →
      runtime.callBif s1.process s1.currentModule m f xs = (out, proc, tr) →
      runtime.callBif (drainState s1 pending w').process s1.currentModule m f xs =
        (out, { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending }, tr) ∧
      proc.pid = s1.process.pid ∧ proc.world = s1.process.world)
    (hnext : FullMachine.invokeExport runtime exports funs s modAtom funAtom args mode = .next ev s') :
    FullMachine.invokeExport runtime exports funs (drainState s pending w')
      modAtom funAtom args mode = .next ev (drainState s' pending w') ∧
    s'.process.pid = s.process.pid ∧
    s'.process.world = s.process.world := by
  have hcd1 : ∀ cost, ((drainState s pending w').charge runtime cost).1 =
      (s.charge runtime cost).1 := fun _ => rfl
  have hcd2 : ∀ cost, ((drainState s pending w').charge runtime cost).2 =
      drainState (s.charge runtime cost).2 pending w' := by
    intro cost
    simp [FullMachine.State.charge, drainState, drainProc]
  by_cases ha : runtime.isApply modAtom funAtom args.length = true
  · rw [FullMachine.invokeExport_of_apply _ _ _ _ _ ha] at hnext ⊢
    cases hu : FullMachine.unwrapApply runtime modAtom funAtom args with
    | call m f xs evs cost =>
      rw [hu] at hnext
      dsimp only at hnext ⊢
      rw [hcd1 cost, hcd2 cost]
      cases hi : FullMachine.invokeResolved runtime exports (s.charge runtime cost).2 m f xs mode with
      | next iev is =>
        rw [hi] at hnext
        simp only [TracedStep.prepend, TracedStep.next.injEq] at hnext
        obtain ⟨rfl, rfl⟩ := hnext
        have ⟨hiD, hpid, hworld⟩ := invokeResolved_drain_of_bif
          (fun out proc tr hexp hcb => hbif (s.charge runtime cost).2 m f xs out proc tr rfl rfl rfl rfl hexp hcb) hi
        refine ⟨?_, hpid, hworld⟩
        simpa only [drainState, TracedStep.prepend] using
          congrArg (fun x => TracedStep.prepend (s.charge runtime cost).1 (TracedStep.prepend evs x)) hiD
      | done _ _ => rw [hi] at hnext; simp [TracedStep.prepend] at hnext
      | blocked _ _ => rw [hi] at hnext; simp [TracedStep.prepend] at hnext
      | stuck => rw [hi] at hnext; simp [TracedStep.prepend] at hnext
    | localFun funVal m index arity captures xs evs cost =>
      rw [hu] at hnext
      dsimp only at hnext ⊢
      rw [hcd1 cost, hcd2 cost]
      cases hl : FullMachine.enterLocalFun runtime funs (s.charge runtime cost).2 funVal m index arity captures xs mode with
      | next lev ls =>
        rw [hl] at hnext
        simp only [TracedStep.prepend, TracedStep.next.injEq] at hnext
        obtain ⟨rfl, rfl⟩ := hnext
        have ⟨hlD, hpid, hworld⟩ := enterLocalFun_drain (pending := pending) (w' := w') hl
        refine ⟨?_, hpid, hworld⟩
        simpa only [drainState, TracedStep.prepend] using
          congrArg (fun x => TracedStep.prepend (s.charge runtime cost).1 (TracedStep.prepend evs x)) hlD
      | done _ _ => rw [hl] at hnext; simp [TracedStep.prepend] at hnext
      | blocked _ _ => rw [hl] at hnext; simp [TracedStep.prepend] at hnext
      | stuck => rw [hl] at hnext; simp [TracedStep.prepend] at hnext
    | raise exc evs cost =>
      rw [hu] at hnext
      dsimp only at hnext ⊢
      rw [hcd1 cost, hcd2 cost]
      cases hr : (s.charge runtime cost).2.raise exc with
      | next rev rs =>
        rw [hr] at hnext
        simp only [TracedStep.prepend, TracedStep.next.injEq] at hnext
        obtain ⟨rfl, rfl⟩ := hnext
        have ⟨hrD, hpid, hworld⟩ := unwind_drain (pending := pending) (w' := w') hr
        refine ⟨?_, hpid, hworld⟩
        simpa only [FullMachine.State.raise, drainState, drainProc, TracedStep.prepend] using
          congrArg (fun x => TracedStep.prepend (s.charge runtime cost).1 (TracedStep.prepend evs x)) hrD
      | done _ _ => rw [hr] at hnext; simp [TracedStep.prepend] at hnext
      | blocked _ _ => rw [hr] at hnext; simp [TracedStep.prepend] at hnext
      | stuck => rw [hr] at hnext; simp [TracedStep.prepend] at hnext
  · have haf : runtime.isApply modAtom funAtom args.length = false := by
      cases h : runtime.isApply modAtom funAtom args.length <;> simp_all
    rw [FullMachine.invokeExport_of_not_apply _ _ _ _ _ haf] at hnext ⊢
    exact invokeResolved_drain_of_bif
      (fun out proc tr hexp hcb => hbif s modAtom funAtom args out proc tr rfl rfl rfl rfl hexp hcb) hnext

/-- `FullMachine.callExt` commutes identically with `drainState` whenever resolved `.builtin` calls
commute with draining `pending` into the process mailbox. -/
theorem callExt_drain_of_bif
    {runtime : Runtime World} {exports : FullMachine.Exports} {funs : FullMachine.FunEntries}
    {s s' : FullMachine.State World} {modAtom funAtom : Nat}
    {args : List FullVal} {mode : FullMachine.CallMode} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hbif : ∀ (s1 : FullMachine.State World) (m f : Nat) (xs : List FullVal)
      (out : Spec.BifOutcome) (proc : Process World) (tr : Trace),
      s1.currentModule = s.currentModule →
      s1.process.pid = s.process.pid →
      s1.process.world = s.process.world →
      s1.process.mailbox = s.process.mailbox →
      exports m f xs.length = .builtin →
      runtime.callBif s1.process s1.currentModule m f xs = (out, proc, tr) →
      runtime.callBif (drainState s1 pending w').process s1.currentModule m f xs =
        (out, { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending }, tr) ∧
      proc.pid = s1.process.pid ∧ proc.world = s1.process.world)
    (hnext : FullMachine.callExt runtime exports funs s modAtom funAtom args mode = .next ev s') :
    FullMachine.callExt runtime exports funs (drainState s pending w')
      modAtom funAtom args mode = .next ev (drainState s' pending w') ∧
    s'.process.pid = s.process.pid ∧
    s'.process.world = s.process.world := by
  have hcd1 : ((drainState s pending w').charge runtime 1).1 = (s.charge runtime 1).1 := rfl
  have hcd2 : ((drainState s pending w').charge runtime 1).2 =
      drainState (s.charge runtime 1).2 pending w' := by
    simp [FullMachine.State.charge, drainState, drainProc]
  unfold FullMachine.callExt at hnext ⊢
  dsimp only at hnext ⊢
  rw [hcd1, hcd2]
  cases hi : FullMachine.invokeExport runtime exports funs (s.charge runtime 1).2
      modAtom funAtom args mode with
  | next iev is =>
    rw [hi] at hnext
    simp only [TracedStep.prepend, TracedStep.next.injEq] at hnext
    obtain ⟨rfl, rfl⟩ := hnext
    have ⟨hiD, hpid, hworld⟩ := invokeExport_drain_of_bif
      (s := (s.charge runtime 1).2) (pending := pending) (w' := w')
      (fun s1 m f xs out proc tr hm hp hw hmb hexp hcb =>
        hbif s1 m f xs out proc tr
          (hm.trans (by simp [FullMachine.State.charge]))
          (hp.trans (by simp [FullMachine.State.charge]))
          (hw.trans (by simp [FullMachine.State.charge]))
          (hmb.trans (by simp [FullMachine.State.charge]))
          hexp hcb) hi
    refine ⟨?_, hpid, hworld⟩
    simpa only [drainState, TracedStep.prepend] using
      congrArg (TracedStep.prepend (s.charge runtime 1).1) hiD
  | done _ _ => rw [hi] at hnext; simp [TracedStep.prepend] at hnext
  | blocked _ _ => rw [hi] at hnext; simp [TracedStep.prepend] at hnext
  | stuck => rw [hi] at hnext; simp [TracedStep.prepend] at hnext

/-- `FullMachine.apply` commutes identically with `drainState` whenever resolved `.builtin` calls
commute with draining `pending` into the process mailbox. -/
theorem apply_drain_of_bif
    {runtime : Runtime World} {exports : FullMachine.Exports} {funs : FullMachine.FunEntries}
    {s s' : FullMachine.State World} {modVal funVal : FullVal}
    {args : List FullVal} {mode : FullMachine.CallMode} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hbif : ∀ (s1 : FullMachine.State World) (m f : Nat) (xs : List FullVal)
      (out : Spec.BifOutcome) (proc : Process World) (tr : Trace),
      s1.currentModule = s.currentModule →
      s1.process.pid = s.process.pid →
      s1.process.world = s.process.world →
      s1.process.mailbox = s.process.mailbox →
      exports m f xs.length = .builtin →
      runtime.callBif s1.process s1.currentModule m f xs = (out, proc, tr) →
      runtime.callBif (drainState s1 pending w').process s1.currentModule m f xs =
        (out, { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending }, tr) ∧
      proc.pid = s1.process.pid ∧ proc.world = s1.process.world)
    (hnext : FullMachine.apply runtime exports funs s modVal funVal args mode = .next ev s') :
    FullMachine.apply runtime exports funs (drainState s pending w')
      modVal funVal args mode = .next ev (drainState s' pending w') ∧
    s'.process.pid = s.process.pid ∧
    s'.process.world = s.process.world := by
  have hcd1 : ((drainState s pending w').charge runtime 1).1 = (s.charge runtime 1).1 := rfl
  have hcd2 : ((drainState s pending w').charge runtime 1).2 =
      drainState (s.charge runtime 1).2 pending w' := by
    simp [FullMachine.State.charge, drainState, drainProc]
  unfold FullMachine.apply at hnext ⊢
  dsimp only at hnext ⊢
  rw [hcd1, hcd2]
  cases modVal <;> cases funVal
  case atom.atom modAtom funAtom =>
    dsimp only at hnext ⊢
    cases hi : FullMachine.invokeExport runtime exports funs (s.charge runtime 1).2
        modAtom funAtom args mode with
    | next iev is =>
      rw [hi] at hnext
      simp only [TracedStep.prepend, TracedStep.next.injEq] at hnext
      obtain ⟨rfl, rfl⟩ := hnext
      have ⟨hiD, hpid, hworld⟩ := invokeExport_drain_of_bif
        (s := (s.charge runtime 1).2) (pending := pending) (w' := w')
        (fun s1 m f xs out proc tr hm hp hw hmb hexp hcb =>
          hbif s1 m f xs out proc tr
            (hm.trans (by simp [FullMachine.State.charge]))
            (hp.trans (by simp [FullMachine.State.charge]))
            (hw.trans (by simp [FullMachine.State.charge]))
            (hmb.trans (by simp [FullMachine.State.charge]))
            hexp hcb) hi
      refine ⟨?_, hpid, hworld⟩
      simpa only [drainState, TracedStep.prepend] using
        congrArg (fun x => TracedStep.prepend (s.charge runtime 1).1
          (TracedStep.prepend [.evApply modAtom funAtom args] x)) hiD
    | done _ _ => rw [hi] at hnext; simp [TracedStep.prepend] at hnext
    | blocked _ _ => rw [hi] at hnext; simp [TracedStep.prepend] at hnext
    | stuck => rw [hi] at hnext; simp [TracedStep.prepend] at hnext
  all_goals
    cases hr : (s.charge runtime 1).2.raise FullMachine.badarg with
    | next rev rs =>
      rw [hr] at hnext
      simp only [TracedStep.prepend, TracedStep.next.injEq] at hnext
      obtain ⟨rfl, rfl⟩ := hnext
      have ⟨hrD, hpid, hworld⟩ := unwind_drain (pending := pending) (w' := w') hr
      refine ⟨?_, hpid, hworld⟩
      simpa only [FullMachine.State.raise, drainState, drainProc, TracedStep.prepend] using
        congrArg (TracedStep.prepend (s.charge runtime 1).1) hrD
    | done _ _ => rw [hr] at hnext; simp [TracedStep.prepend] at hnext
    | blocked _ _ => rw [hr] at hnext; simp [TracedStep.prepend] at hnext
    | stuck => rw [hr] at hnext; simp [TracedStep.prepend] at hnext

/-- `FullMachine.callFun` commutes identically with `drainState` whenever resolved `.builtin` calls
commute with draining `pending` into the process mailbox. -/
theorem callFun_drain_of_bif
    {runtime : Runtime World} {exports : FullMachine.Exports} {funs : FullMachine.FunEntries}
    {s s' : FullMachine.State World} {funVal : FullVal}
    {args : List FullVal} {mode : FullMachine.CallMode} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hbif : ∀ (s1 : FullMachine.State World) (m f : Nat) (xs : List FullVal)
      (out : Spec.BifOutcome) (proc : Process World) (tr : Trace),
      s1.currentModule = s.currentModule →
      s1.process.pid = s.process.pid →
      s1.process.world = s.process.world →
      s1.process.mailbox = s.process.mailbox →
      exports m f xs.length = .builtin →
      runtime.callBif s1.process s1.currentModule m f xs = (out, proc, tr) →
      runtime.callBif (drainState s1 pending w').process s1.currentModule m f xs =
        (out, { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending }, tr) ∧
      proc.pid = s1.process.pid ∧ proc.world = s1.process.world)
    (hnext : FullMachine.callFun runtime exports funs s funVal args mode = .next ev s') :
    FullMachine.callFun runtime exports funs (drainState s pending w')
      funVal args mode = .next ev (drainState s' pending w') ∧
    s'.process.pid = s.process.pid ∧
    s'.process.world = s.process.world := by
  have hcd1 : ((drainState s pending w').charge runtime 1).1 = (s.charge runtime 1).1 := rfl
  have hcd2 : ((drainState s pending w').charge runtime 1).2 =
      drainState (s.charge runtime 1).2 pending w' := by
    simp [FullMachine.State.charge, drainState, drainProc]
  have hra : ∀ (exc : Exception) (evs : Trace),
      TracedStep.prepend (s.charge runtime 1).1
        (TracedStep.prepend evs ((s.charge runtime 1).2.raise exc)) = .next ev s' →
      TracedStep.prepend (s.charge runtime 1).1
        (TracedStep.prepend evs ((drainState (s.charge runtime 1).2 pending w').raise exc)) =
          .next ev (drainState s' pending w') ∧
      s'.process.pid = s.process.pid ∧ s'.process.world = s.process.world := by
    intro exc evs hr
    cases hu : (s.charge runtime 1).2.raise exc with
    | next rev rs =>
      rw [hu] at hr
      simp only [TracedStep.prepend, TracedStep.next.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      have ⟨huD, hpid, hworld⟩ := unwind_drain (pending := pending) (w' := w') hu
      refine ⟨?_, hpid, hworld⟩
      simpa only [FullMachine.State.raise, drainState, drainProc, TracedStep.prepend] using
        congrArg (fun x => TracedStep.prepend (s.charge runtime 1).1 (TracedStep.prepend evs x)) huD
    | done _ _ => rw [hu] at hr; simp [TracedStep.prepend] at hr
    | blocked _ _ => rw [hu] at hr; simp [TracedStep.prepend] at hr
    | stuck => rw [hu] at hr; simp [TracedStep.prepend] at hr
  unfold FullMachine.callFun at hnext ⊢
  dsimp only at hnext ⊢
  rw [hcd1, hcd2]
  cases funVal with
  | fn target captures =>
    dsimp only at hnext ⊢
    cases target with
    | «local» modAtom index arity =>
      dsimp only at hnext ⊢
      by_cases hlen : args.length ≠ arity
      · rw [if_pos hlen] at hnext ⊢
        exact hra _ _ hnext
      · rw [if_neg hlen] at hnext ⊢
        cases hf : funs modAtom index with
        | none => simp only [hf] at hnext ⊢; exact hra _ _ hnext
        | some entry =>
          simp only [hf] at hnext ⊢
          by_cases hsig : entry.signature = ⟨arity, captures.length⟩
          · rw [if_pos hsig] at hnext ⊢
            simp only [FullMachine.enterCall, drainState, TracedStep.prepend] at hnext ⊢
            cases mode <;> simp only [TracedStep.next.injEq] at hnext ⊢ <;>
              obtain ⟨rfl, rfl⟩ := hnext <;> exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
          · rw [if_neg hsig] at hnext ⊢
            exact hra _ _ hnext
    | exported modAtom funAtom arity =>
      dsimp only at hnext ⊢
      by_cases hlen : args.length = arity
      · rw [if_pos hlen] at hnext ⊢
        cases hi : FullMachine.invokeExport runtime exports funs (s.charge runtime 1).2
            modAtom funAtom args mode with
        | next iev is =>
          rw [hi] at hnext
          simp only [TracedStep.prepend, TracedStep.next.injEq] at hnext
          obtain ⟨rfl, rfl⟩ := hnext
          have ⟨hiD, hpid, hworld⟩ := invokeExport_drain_of_bif
            (s := (s.charge runtime 1).2) (pending := pending) (w' := w')
            (fun s1 m f xs out proc tr hm hp hw hmb hexp hcb =>
              hbif s1 m f xs out proc tr
                (hm.trans (by simp [FullMachine.State.charge]))
                (hp.trans (by simp [FullMachine.State.charge]))
                (hw.trans (by simp [FullMachine.State.charge]))
                (hmb.trans (by simp [FullMachine.State.charge]))
                hexp hcb) hi
          refine ⟨?_, hpid, hworld⟩
          simpa only [drainState, TracedStep.prepend] using
            congrArg (fun x => TracedStep.prepend (s.charge runtime 1).1
              (TracedStep.prepend [.evFunCall (.exported modAtom funAtom arity) args] x)) hiD
        | done _ _ => rw [hi] at hnext; simp [TracedStep.prepend] at hnext
        | blocked _ _ => rw [hi] at hnext; simp [TracedStep.prepend] at hnext
        | stuck => rw [hi] at hnext; simp [TracedStep.prepend] at hnext
      · rw [if_neg hlen] at hnext ⊢
        exact hra _ _ hnext
    | legacy _ =>
      dsimp only at hnext ⊢
      exact hra _ _ hnext
  | _ =>
    dsimp only at hnext ⊢
    have hpre : ∀ x : TracedStep (FullMachine.State World),
        TracedStep.prepend [] x = x := by intro x; cases x <;> rfl
    have h := hra ⟨.error, .tuple [.atom Spec.atomBadfun, _], .nil⟩ []
      (by rwa [hpre])
    rwa [hpre] at h

/-- Complete `drainState` commutation for ALL 17 non-`receive` `FullSsa.Term` constructors
(unifying `fullSsa_execTerm_nonext_drain`, `callExt_drain_of_bif`, `apply_drain_of_bif`, and
`callFun_drain_of_bif`). -/
theorem fullSsa_execTerm_drain_of_bif
    {runtime : Runtime World} {p : FullSsa.Program}
    {s s' : FullMachine.State World} {term : FullSsa.Term} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hnw : match term with
      | .recvWait _ _ | .recvWaitForever _ => False
      | _ => True)
    (hbif : ∀ (s1 : FullMachine.State World) (m f : Nat) (xs : List FullVal)
      (out : Spec.BifOutcome) (proc : Process World) (tr : Trace),
      s1.currentModule = s.currentModule →
      s1.process.pid = s.process.pid →
      s1.process.world = s.process.world →
      s1.process.mailbox = s.process.mailbox →
      p.exports m f xs.length = .builtin →
      runtime.callBif s1.process s1.currentModule m f xs = (out, proc, tr) →
      runtime.callBif (drainState s1 pending w').process s1.currentModule m f xs =
        (out, { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending }, tr) ∧
      proc.pid = s1.process.pid ∧ proc.world = s1.process.world)
    (hnext : FullSsa.execTerm runtime p s term = .next ev s') :
    FullSsa.execTerm runtime p (drainState s pending w') term =
      .next ev (drainState s' pending w') ∧
    s'.process.pid = s.process.pid ∧
    s'.process.world = s.process.world := by
  cases term with
  | recvWait _ _ | recvWaitForever _ => exact hnw.elim
  | callImport modAtom funAtom args mode =>
    simp only [FullSsa.execTerm] at hnext ⊢
    cases hargs : args.mapM (FullSsa.Operand.read s.frame.regs) with
    | none => simp [hargs] at hnext
    | some vals =>
      simp only [show (drainState s pending w').frame.regs = s.frame.regs from rfl, hargs] at hnext ⊢
      exact callExt_drain_of_bif hbif hnext
  | callClosure fn args mode =>
    simp only [FullSsa.execTerm] at hnext ⊢
    cases hf : fn.read s.frame.regs with
    | none => simp [hf] at hnext
    | some fval =>
      cases hargs : args.mapM (FullSsa.Operand.read s.frame.regs) with
      | none => simp [hf, hargs] at hnext
      | some vals =>
        simp only [show (drainState s pending w').frame.regs = s.frame.regs from rfl,
          hf, hargs] at hnext ⊢
        exact callFun_drain_of_bif hbif hnext
  | callApply m f args mode =>
    simp only [FullSsa.execTerm] at hnext ⊢
    cases hm : m.read s.frame.regs with
    | none => simp [hm] at hnext
    | some mval =>
      cases hf : f.read s.frame.regs with
      | none => simp [hm, hf] at hnext
      | some fval =>
        cases hargs : args.mapM (FullSsa.Operand.read s.frame.regs) with
        | none => simp [hm, hf, hargs] at hnext
        | some vals =>
          simp only [show (drainState s pending w').frame.regs = s.frame.regs from rfl,
            hm, hf, hargs] at hnext ⊢
          exact apply_drain_of_bif hbif hnext
  | _ => exact fullSsa_execTerm_nonext_drain trivial hnext

/-- `FullSsa.step` commutes identically with `drainState` for every `.prim` block whose `op.eval`
commutes with `drainProc`, and every non-`receive` `.control` block whose resolved `.builtin`
call commutes with `drainProc`. -/
theorem fullSsa_step_drain_of_bif
    {runtime : Runtime World} {p : FullSsa.Program}
    {s s' : FullMachine.State World} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hblock : match (p.blocks s.currentModule)[s.frame.point.pc]? with
      | some (.prim blk) =>
        ∀ args,
          match blk.op.eval runtime s.currentModule s.process args with
          | .values defs proc tr =>
            blk.op.eval runtime s.currentModule (drainState s pending w').process args =
              .values defs { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending } tr ∧
            proc.pid = s.process.pid ∧ proc.world = s.process.world
          | .failed exc proc tr =>
            blk.op.eval runtime s.currentModule (drainState s pending w').process args =
              .failed exc { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending } tr ∧
            proc.pid = s.process.pid ∧ proc.world = s.process.world
          | .malformed => True
      | some (.control term) =>
        (match term with
          | .recvWait _ _ | .recvWaitForever _ => False
          | _ => True) ∧
        ∀ (s1 : FullMachine.State World) (m f : Nat) (xs : List FullVal)
          (out : Spec.BifOutcome) (proc : Process World) (tr : Trace),
          s1.currentModule = s.currentModule →
          s1.process.pid = s.process.pid →
          s1.process.world = s.process.world →
          s1.process.mailbox = s.process.mailbox →
          p.exports m f xs.length = .builtin →
          runtime.callBif s1.process s1.currentModule m f xs = (out, proc, tr) →
          runtime.callBif (drainState s1 pending w').process s1.currentModule m f xs =
            (out, { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending }, tr) ∧
          proc.pid = s1.process.pid ∧ proc.world = s1.process.world
      | _ => False)
    (hnext : FullSsa.step runtime p s = .next ev s') :
    FullSsa.step runtime p (drainState s pending w') =
      .next ev (drainState s' pending w') ∧
    s'.process.pid = s.process.pid ∧
    s'.process.world = s.process.world := by
  unfold FullSsa.step at hnext ⊢
  cases hf : (p.blocks s.currentModule)[s.frame.point.pc]? with
  | none => rw [hf] at hblock; exact hblock.elim
  | some blk =>
    rw [hf] at hblock hnext
    simp only [show (drainState s pending w').currentModule = s.currentModule from rfl,
      show (drainState s pending w').frame.point.pc = s.frame.point.pc from rfl, hf]
    cases blk with
    | prim pb => exact fullSsa_execPrim_drain_of_eval hblock hnext
    | control term => exact fullSsa_execTerm_drain_of_bif hblock.1 hblock.2 hnext
    | ext _ => exact hblock.elim

/-- `FullSsa.execExt` on `.caughtCall` commutes identically with `drainState` whenever the
protected call term's resolved `.builtin` call commutes with `drainProc` (reusing
`fullSsa_execTerm_drain_of_bif`). -/
theorem fullSsa_caughtCall_drain_of_bif
    {runtime : Runtime World} {p : FullSsa.Program}
    {s s' : FullMachine.State World} {call : FullSsa.Term} {handler : FullSsa.ExceptionTarget}
    {ev : Trace} {pending : List (Bool × FullVal)} {w' : World}
    (hnw : match call with
      | .recvWait _ _ | .recvWaitForever _ => False
      | _ => True)
    (hbif : ∀ (s1 : FullMachine.State World) (m f : Nat) (xs : List FullVal)
      (out : Spec.BifOutcome) (proc : Process World) (tr : Trace),
      s1.currentModule = s.currentModule →
      s1.process.pid = s.process.pid →
      s1.process.world = s.process.world →
      s1.process.mailbox = s.process.mailbox →
      p.exports m f xs.length = .builtin →
      runtime.callBif s1.process s1.currentModule m f xs = (out, proc, tr) →
      runtime.callBif (drainState s1 pending w').process s1.currentModule m f xs =
        (out, { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending }, tr) ∧
      proc.pid = s1.process.pid ∧ proc.world = s1.process.world)
    (hnext : FullSsa.execExt runtime p s (.caughtCall call handler) = .next ev s') :
    FullSsa.execExt runtime p (drainState s pending w') (.caughtCall call handler) =
      .next ev (drainState s' pending w') ∧
    s'.process.pid = s.process.pid ∧
    s'.process.world = s.process.world := by
  unfold FullSsa.execExt at hnext ⊢
  by_cases hcond : (!s.frame.handlers.isEmpty || !call.protectable) = true
  · simp [hcond] at hnext
  · simp only [show (drainState s pending w').frame.handlers = s.frame.handlers from rfl,
      hcond, Bool.false_eq_true, ↓reduceIte] at hnext ⊢
    let sInst : FullMachine.State World :=
      { s with frame := { s.frame with handlers := [handler.handler] }, stack := [] }
    have hinstD :
        { drainState s pending w' with
          frame := { (drainState s pending w').frame with handlers := [handler.handler] },
          stack := [] } = drainState sInst pending w' := rfl
    rw [hinstD]
    cases ht : FullSsa.execTerm runtime p sInst call with
    | next tev ts =>
      rw [ht] at hnext
      simp only [FullSsa.finishCaughtCall, TracedStep.next.injEq] at hnext
      obtain ⟨rfl, rfl⟩ := hnext
      have ⟨htD, hpid, hworld⟩ := fullSsa_execTerm_drain_of_bif (s := sInst)
        (pending := pending) (w' := w') hnw
        (fun s1 m f xs out proc tr hm hp hw hmb hexp hcb =>
          hbif s1 m f xs out proc tr hm hp hw hmb hexp hcb) ht
      rw [htD]
      exact ⟨rfl, hpid, hworld⟩
    | done _ _ => rw [ht] at hnext; simp [FullSsa.finishCaughtCall] at hnext
    | blocked _ _ => rw [ht] at hnext; simp [FullSsa.finishCaughtCall] at hnext
    | stuck => rw [ht] at hnext; simp [FullSsa.finishCaughtCall] at hnext

/-- **End-to-end `hdiv` with BOTH `hflushOuter` AND `hflushOwe` discharged internally** (zero
`MachEvStep` determinism assumption): `hflushOuter` is discharged at `d = 0` via
`hflushOuter_of_owed_nil` (`x86FirstHop_owed_nil`), and `hflushOwe` is discharged at `d = 1` via
`owed_flush_of_no_silent_when_owed` when `o j ≠ []` implies `¬ isSyncCallSite`. -/
theorem hdiv_of_followedCut_run_closed
    {isa : Spec.Mach.LTS} {reds : RedsBackend isa.St}
    {model : NativeModel isa.St World} {obj : Image}
    {i : MachEvInst} {guard : MachEv.State World → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {P : RouteB.Checker.CutWhole.WProg World}
    {native : EventState isa.St World} {s0 : MachEv.State World} {σ0 : FullMachine.State World}
    (harch : P.arch = i.arch) (hprog : P.prog = i.prog) (htbl : P.tbl = i.tbl World)
    (hruntime : P.runtime = model.runtime)
    (outer : FirstHopI isa reds model obj i guard)
    (howedNil : ∀ {t m owed}, outer.related t m owed → owed = [])
    (rel0 : outer.related native s0 [])
    (hguard : ∀ {n tr s}, RelSeg (MachEvStep i.arch i.abi i.prog (i.tbl World) model.runtime) s0 n tr s → guard s)
    (F : ∀ τ : Traj (RouteB.Checker.CutWholeRuns.edgeW P i.abi) s0,
      RouteB.Checker.FollowCut.FollowedCut P i.abi drainPrefix σ0 τ)
    (mf : ∀ τ, RouteB.Checker.MacroFactsCut.MacroFactsCut (F τ))
    (hnoSilent : ∀ (τ : Traj (RouteB.Checker.CutWholeRuns.edgeW P i.abi) s0)
      (k : Nat) (σ : FullMachine.State World) (o : Trace) (w : (F τ).boundaries.W)
      {K : Nat} {tr : Trace},
      (F τ).boundaries.At k K tr σ o w → o ≠ [] → ¬ isSyncCallSite P.code σ) :
    ∀ states events,
      NativeInfiniteRun (stripEdge (NativeEdge isa reds model obj)) native states events →
      ∃ (s : Nat → FullMachine.State World) (m : Nat → Nat) (y : Nat → Trace),
        s 0 = σ0 ∧ (∀ j, 0 < m j) ∧
        (∀ j, RelSeg (lowCut model.runtime P.prog.f0Adm drainPrefix P.code) (s j) (m j) (y j) (s (j + 1))) ∧
        ∀ visible, VisiblePrefix (fun j => (y j).map Event.strip) visible ↔
          VisiblePrefix events visible := by
  have he : ∀ (a : Arch) (pr : MachEv.Prog) (tb : MachEv.AbiTable World) (rt : Runtime World),
      P.arch = a → P.prog = pr → P.tbl = tb → P.runtime = rt →
      ∀ (outer' : RankedSimulationRel (NativeEdge isa reds model obj) (EventFinal model.abi)
          (MachEvStep a i.abi pr tb rt) (EndsUpTo (Ends a i.abi pr tb)) guard)
        (howedNil' : ∀ {t m owed}, outer'.related t m owed → owed = [])
        (rel0' : outer'.related native s0 [])
        (hg' : ∀ {n tr s}, RelSeg (MachEvStep a i.abi pr tb rt) s0 n tr s → guard s),
      ∀ states events,
        NativeInfiniteRun (stripEdge (NativeEdge isa reds model obj)) native states events →
        ∃ (s : Nat → FullMachine.State World) (m : Nat → Nat) (y : Nat → Trace),
          s 0 = σ0 ∧ (∀ j, 0 < m j) ∧
          (∀ j, RelSeg (lowCut rt P.prog.f0Adm drainPrefix P.code) (s j) (m j) (y j) (s (j + 1))) ∧
          ∀ visible, VisiblePrefix (fun j => (y j).map Event.strip) visible ↔
            VisiblePrefix events visible := by
    rintro _ _ _ _ rfl rfl rfl rfl outer' howedNil' rel0' hg' states events run
    obtain ⟨raw, rawRun, hmap⟩ := unstrip_relInfiniteRun run
    obtain ⟨_, sSeq, kSeq, trSeq, owedSeq, hs0, howed0, hseg, hrel, heq, hprog'⟩ :=
      lift_nativeInfiniteRun_to_machEv outer' rel0' hg' rawRun.1 rawRun.2
    have hvis1 : ∀ visible, VisiblePrefix trSeq visible ↔ VisiblePrefix raw visible :=
      visiblePrefix_iff_of_owed howed0 heq (hflushOuter_of_owed_nil outer' howedNil' hrel _)
    obtain ⟨originStates, originEvents, machRun, hvis2⟩ :=
      flatten_relSegs sSeq kSeq trSeq hseg hprog'
    rw [hs0] at machRun
    let τ : Traj (RouteB.Checker.CutWholeRuns.edgeW P i.abi) s0 :=
      relInfiniteRun_to_traj machRun
    let D := (F τ).boundaries
    have M : RouteB.Checker.FollowCutRuns.MacroStepsCut D :=
      RouteB.Checker.MacroFactsCut.macroStepsCut_of (mf τ)
    obtain ⟨k, K, trAcc, σ, o, w, m, y, hσ0, htr0, hk, hm, hsegY, htrSucc, hat, _⟩ :=
      CutSelHopSync.chain_of_boundariesCut M rfl
    have htrEq : ∀ j, trAcc j = Opt.FullPassSound.accumulated y j := by
      intro j; induction j with
      | zero => exact htr0
      | succ j ih => simp only [htrSucc, ih, Opt.FullPassSound.accumulated]
    have hfo : ∀ j, ∃ d, eraseInternalEvents (o j) <+:
        eraseInternalEvents (Opt.FullPassSound.accumulated (fun r => y (j + r)) d) := by
      intro j
      obtain ⟨x, _, hoEq, _⟩ := (hat j).2.1
      let P' := RouteB.Checker.CutWholeBootRun.withProph P (F τ).cm (F τ).ma (F τ).pw
      have hoEq' : o j = RouteB.Checker.CutWhole.oweW P'
          (RouteB.Checker.CutDepth.cutOf x) (σ j) (k j, 0) := hoEq
      by_cases hne : o j = []
      · exact ⟨0, by rw [hne]; exact ⟨_, rfl⟩⟩
      · refine ⟨1, ?_⟩
        have hns : ¬ isSyncCallSite P.code (σ j) := hnoSilent τ (k j) (σ j) (o j) (w j) (hat j) hne
        have aux : ∀ {s s' : FullMachine.State World} {n : Nat} {tr : Trace},
            RelSeg (lowCut P.runtime P.prog.f0Adm drainPrefix P.code) s n tr s' →
            0 < n → ¬ isSyncCallSite P.code s →
            RouteB.Checker.CutWhole.oweW P' (RouteB.Checker.CutDepth.cutOf x) s (k j, 0) ≠ [] →
            eraseInternalEvents (RouteB.Checker.CutWhole.oweW P'
              (RouteB.Checker.CutDepth.cutOf x) s (k j, 0)) <+: eraseInternalEvents tr := by
          intro s s' n tr hs hn hns' hne'
          cases hs with
          | nil _ => omega
          | @cons _ _ _ _ hd tl hstep _ =>
            rcases hstep with hlow | ⟨hsync, _⟩
            · exact oweW_prefix_of_next_append P' (RouteB.Checker.CutDepth.cutOf x) s _ (k j, 0) hd tl hlow
            · exact absurd hsync hns'
        rw [hoEq']
        simpa only [Opt.FullPassSound.accumulated, List.nil_append, Nat.add_zero] using
          aux (hsegY j) (hm j) hns (hoEq' ▸ hne)
    have hvis3 : ∀ visible, VisiblePrefix y visible ↔ VisiblePrefix τ.ev visible :=
      visiblePrefix_of_oweW_chain τ.ev k y o hk
        (fun j => by rw [← htrEq j]; exact (hat j).2.2) hfo
    refine ⟨σ, m, y, hσ0, hm, hsegY, fun visible => ?_⟩
    have hvisAll : ∀ w', VisiblePrefix y w' ↔ VisiblePrefix raw w' :=
      fun w' => (hvis3 w').trans ((hvis2 w').trans (hvis1 w'))
    have visiblePrefix_strip_iff : ∀ (evs : Nat → Trace) vis,
        VisiblePrefix (fun j => (evs j).map Event.strip) vis ↔
          ∃ w', w'.map Event.strip = vis ∧ VisiblePrefix evs w' := by
      intro evs vis
      have hacc : ∀ n, Opt.FullPassSound.accumulated (fun j => (evs j).map Event.strip) n =
          (Opt.FullPassSound.accumulated evs n).map Event.strip := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => simp [Opt.FullPassSound.accumulated, ih, List.map_append]
      constructor
      · rintro ⟨n, suf, h⟩
        rw [hacc, eraseInternalEvents_map_strip] at h
        obtain ⟨w', s, hw, hwm, _⟩ := List.map_eq_append_iff.mp h
        exact ⟨w', hwm, n, s, hw⟩
      · rintro ⟨w', rfl, n, s, hw⟩
        exact ⟨n, s.map Event.strip, by rw [hacc, eraseInternalEvents_map_strip, hw, List.map_append]⟩
    have hstripY : VisiblePrefix (fun j => (y j).map Event.strip) visible ↔
        VisiblePrefix (fun j => (raw j).map Event.strip) visible := by
      rw [visiblePrefix_strip_iff, visiblePrefix_strip_iff]
      constructor
      · rintro ⟨w', rfl, hw⟩; exact ⟨w', rfl, (hvisAll w').mp hw⟩
      · rintro ⟨w', rfl, hw⟩; exact ⟨w', rfl, (hvisAll w').mpr hw⟩
    simpa only [hmap] using hstripY
  exact he i.arch i.prog (i.tbl World) model.runtime harch hprog htbl hruntime outer howedNil rel0 hguard

/-- `LiftSsaExt.Program.returnInput` commutes definitionally with `drainState`. -/
theorem liftSsaExt_returnInput_drain (p : LiftSsaExt.Program) (s : FullMachine.State World)
    (pending : List (Bool × FullVal)) (w' : World) :
    p.returnInput (drainState s pending w') = drainState (p.returnInput s) pending w' := by
  unfold LiftSsaExt.Program.returnInput
  cases h : s.stack <;> simp [drainState, h]

/-- `LiftSsaExt.Program.finishTailCall` commutes definitionally with `drainState`. -/
theorem liftSsaExt_finishTailCall_drain (p : LiftSsaExt.Program) (s : FullMachine.State World)
    (returns : Bool) (res : TracedStep (FullMachine.State World))
    (pending : List (Bool × FullVal)) (w' : World) :
    p.finishTailCall (drainState s pending w') returns
      (match res with
        | .next ev s' => .next ev (drainState s' pending w')
        | .done ev f => .done ev f
        | .blocked ev s' => .blocked ev (drainState s' pending w')
        | .stuck => .stuck) =
    match p.finishTailCall s returns res with
      | .next ev s' => .next ev (drainState s' pending w')
      | .done ev f => .done ev f
      | .blocked ev s' => .blocked ev (drainState s' pending w')
      | .stuck => .stuck := by
  unfold LiftSsaExt.Program.finishTailCall
  cases res with
  | stuck => rfl
  | done _ _ => rfl
  | blocked _ _ => rfl
  | next ev ts =>
    cases returns with
    | false => rfl
    | true =>
      cases h : s.stack with
      | nil => simp [drainState, h]
      | cons caller rest =>
        simp only [drainState, h]
        by_cases hlen : ts.stack.length = rest.length <;> simp [hlen, drainState]

/-- `LiftSsaExt.exec` on any non-receive, non-NIF `.reference`, `.select`, or `.landing` block
commutes identically with `drainState` whenever the block's primitive eval (if any) and resolved
`.builtin` call (if any) commute with `drainProc`. (Private `LiftSsaExt` `.primitive`,
`.caughtPrimitive`, and `.caughtCall` blocks are passed via `hextra`.) -/
theorem liftSsaExt_exec_drain_of_bif
    {runtime : Runtime World} {p : LiftSsaExt.Program}
    {s s' : FullMachine.State World} {blk : LiftSsaExt.Block}
    {ev : Trace} {pending : List (Bool × FullVal)} {w' : World}
    (hnr : match blk with
      | .reference (.prim _) => True
      | .reference (.control (.recvWait _ _)) | .reference (.control (.recvWaitForever _)) => False
      | .reference (.control _) => True
      | .reference (.ext _) => False
      | .primitive _ _ _ _ => True
      | .caughtPrimitive _ _ _ _ => True
      | .caughtCall (.recvWait _ _) _ | .caughtCall (.recvWaitForever _) _ => False
      | .caughtCall _ _ => True
      | .select _ _ _ _ => True
      | .landing _ _ => True
      | .recvPeek _ _ | .recvWait _ _ | .recvWaitForever => False)
    (hevalPrim : match blk with
      | .reference (.prim pb) =>
        ∀ args,
          match pb.op.eval runtime s.currentModule s.process args with
          | .values defs proc tr =>
            pb.op.eval runtime s.currentModule
              (drainState s pending w').process args =
            .values defs { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending } tr ∧
            proc.pid = s.process.pid ∧ proc.world = s.process.world
          | .failed exc proc tr =>
            pb.op.eval runtime s.currentModule
              (drainState s pending w').process args =
            .failed exc { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending } tr ∧
            proc.pid = s.process.pid ∧ proc.world = s.process.world
          | .malformed => True
      | _ => True)
    (hbif : ∀ (s1 : FullMachine.State World) (m f : Nat) (xs : List FullVal)
      (out : Spec.BifOutcome) (proc : Process World) (tr : Trace),
      s1.currentModule = s.currentModule →
      s1.process.pid = s.process.pid →
      s1.process.world = s.process.world →
      s1.process.mailbox = s.process.mailbox →
      p.tables.exports m f xs.length = .builtin →
      runtime.callBif s1.process s1.currentModule m f xs = (out, proc, tr) →
      runtime.callBif (drainState s1 pending w').process s1.currentModule m f xs =
        (out, { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending }, tr) ∧
      proc.pid = s1.process.pid ∧ proc.world = s1.process.world)
    (htailBif : ∀ term,
      p.tailBuiltinReturns runtime (drainState s pending w') term =
      p.tailBuiltinReturns runtime s term)
    (hextra : match blk with
      | .primitive _ _ _ _ | .caughtPrimitive _ _ _ _ | .caughtCall _ _ =>
        LiftSsaExt.exec runtime p s blk = .next ev s' →
        LiftSsaExt.exec runtime p (drainState s pending w') blk =
          .next ev (drainState s' pending w') ∧
        s'.process.pid = s.process.pid ∧
        s'.process.world = s.process.world
      | _ => True)
    (hnext : LiftSsaExt.exec runtime p s blk = .next ev s') :
    LiftSsaExt.exec runtime p (drainState s pending w') blk =
      .next ev (drainState s' pending w') ∧
    s'.process.pid = s.process.pid ∧
    s'.process.world = s.process.world := by
  have hret_frame : (p.returnInput s).frame = s.frame := by
    unfold LiftSsaExt.Program.returnInput; cases s.stack <;> rfl
  have hret_proc : (p.returnInput s).process = s.process := by
    unfold LiftSsaExt.Program.returnInput; cases s.stack <;> rfl
  have hret_mod : (p.returnInput s).currentModule = s.currentModule := by
    change (p.returnInput s).frame.point.modAtom = s.frame.point.modAtom; rw [hret_frame]
  cases blk with
  | reference rb =>
    cases rb with
    | prim pb =>
      exact fullSsa_execPrim_drain_of_eval hevalPrim hnext
    | ext _ => exact hnr.elim
    | control term =>
      cases term with
      | ret operand =>
        change FullSsa.execTerm runtime p.tables (p.returnInput s) (.ret operand) = .next ev s' at hnext
        change FullSsa.execTerm runtime p.tables (p.returnInput (drainState s pending w')) (.ret operand) =
          .next ev (drainState s' pending w') ∧ _
        rw [liftSsaExt_returnInput_drain]
        have ⟨hD, hpid, hworld⟩ := fullSsa_execTerm_drain_of_bif (s := p.returnInput s)
          (pending := pending) (w' := w') trivial
          (fun s1 m f xs out proc tr hm hp hw hmb hexp hcb =>
            hbif s1 m f xs out proc tr (hm.trans hret_mod)
              (hp.trans (by rw [hret_proc])) (hw.trans (by rw [hret_proc]))
              (hmb.trans (by rw [hret_proc])) hexp hcb) hnext
        exact ⟨hD, hpid.trans (by rw [hret_proc]), hworld.trans (by rw [hret_proc])⟩
      | retMany operands =>
        change FullSsa.execTerm runtime p.tables (p.returnInput s) (.retMany operands) = .next ev s' at hnext
        change FullSsa.execTerm runtime p.tables (p.returnInput (drainState s pending w')) (.retMany operands) =
          .next ev (drainState s' pending w') ∧ _
        rw [liftSsaExt_returnInput_drain]
        have ⟨hD, hpid, hworld⟩ := fullSsa_execTerm_drain_of_bif (s := p.returnInput s)
          (pending := pending) (w' := w') trivial
          (fun s1 m f xs out proc tr hm hp hw hmb hexp hcb =>
            hbif s1 m f xs out proc tr (hm.trans hret_mod)
              (hp.trans (by rw [hret_proc])) (hw.trans (by rw [hret_proc]))
              (hmb.trans (by rw [hret_proc])) hexp hcb) hnext
        exact ⟨hD, hpid.trans (by rw [hret_proc]), hworld.trans (by rw [hret_proc])⟩
      | recvWait _ _ | recvWaitForever _ => exact hnr.elim
      | callImport m f args mode =>
        cases mode with
        | keep _ | keepMany _ =>
          dsimp only [LiftSsaExt.exec, FullSsa.exec] at hnext ⊢
          exact fullSsa_execTerm_drain_of_bif trivial hbif hnext
        | tail =>
          change p.finishTailCall s (p.tailBuiltinReturns runtime s (.callImport m f args .tail))
            (FullSsa.execTerm runtime p.tables s (.callImport m f args .tail)) = .next ev s' at hnext
          change p.finishTailCall (drainState s pending w')
            (p.tailBuiltinReturns runtime (drainState s pending w') (.callImport m f args .tail))
            (FullSsa.execTerm runtime p.tables (drainState s pending w') (.callImport m f args .tail)) =
            .next ev (drainState s' pending w') ∧ _
          rw [htailBif]
          cases ht : FullSsa.execTerm runtime p.tables s (.callImport m f args .tail) with
          | next tev ts =>
            have ⟨htD, hpid, hworld⟩ := fullSsa_execTerm_drain_of_bif trivial hbif ht
            rw [htD]
            rw [ht] at hnext
            have hft := liftSsaExt_finishTailCall_drain p s
              (p.tailBuiltinReturns runtime s (.callImport m f args .tail)) (.next tev ts) pending w'
            dsimp only at hft
            rw [hft, hnext]
            refine ⟨rfl, ?_, ?_⟩ <;>
              (unfold LiftSsaExt.Program.finishTailCall at hnext; dsimp only at hnext;
               cases hret : p.tailBuiltinReturns runtime s (.callImport m f args .tail) with
               | false => rw [hret] at hnext; simp only [TracedStep.next.injEq] at hnext; obtain ⟨_, rfl⟩ := hnext; assumption
               | true =>
                 rw [hret] at hnext
                 cases hst : s.stack with
                 | nil => rw [hst] at hnext; simp only [TracedStep.next.injEq] at hnext; obtain ⟨_, rfl⟩ := hnext; assumption
                 | cons c rs =>
                   rw [hst] at hnext; dsimp only at hnext
                   split at hnext <;> (simp only [TracedStep.next.injEq] at hnext; obtain ⟨_, rfl⟩ := hnext; assumption))
          | done _ _ => rw [ht] at hnext; unfold LiftSsaExt.Program.finishTailCall at hnext; cases hnext
          | blocked _ _ => rw [ht] at hnext; unfold LiftSsaExt.Program.finishTailCall at hnext; cases hnext
          | stuck => rw [ht] at hnext; unfold LiftSsaExt.Program.finishTailCall at hnext; cases hnext
      | callApply m f args mode =>
        cases mode with
        | keep _ | keepMany _ =>
          dsimp only [LiftSsaExt.exec, FullSsa.exec] at hnext ⊢
          exact fullSsa_execTerm_drain_of_bif trivial hbif hnext
        | tail =>
          change p.finishTailCall s (p.tailBuiltinReturns runtime s (.callApply m f args .tail))
            (FullSsa.execTerm runtime p.tables s (.callApply m f args .tail)) = .next ev s' at hnext
          change p.finishTailCall (drainState s pending w')
            (p.tailBuiltinReturns runtime (drainState s pending w') (.callApply m f args .tail))
            (FullSsa.execTerm runtime p.tables (drainState s pending w') (.callApply m f args .tail)) =
            .next ev (drainState s' pending w') ∧ _
          rw [htailBif]
          cases ht : FullSsa.execTerm runtime p.tables s (.callApply m f args .tail) with
          | next tev ts =>
            have ⟨htD, hpid, hworld⟩ := fullSsa_execTerm_drain_of_bif trivial hbif ht
            rw [htD]
            rw [ht] at hnext
            have hft := liftSsaExt_finishTailCall_drain p s
              (p.tailBuiltinReturns runtime s (.callApply m f args .tail)) (.next tev ts) pending w'
            dsimp only at hft
            rw [hft, hnext]
            refine ⟨rfl, ?_, ?_⟩ <;>
              (unfold LiftSsaExt.Program.finishTailCall at hnext; dsimp only at hnext;
               cases hret : p.tailBuiltinReturns runtime s (.callApply m f args .tail) with
               | false => rw [hret] at hnext; simp only [TracedStep.next.injEq] at hnext; obtain ⟨_, rfl⟩ := hnext; assumption
               | true =>
                 rw [hret] at hnext
                 cases hst : s.stack with
                 | nil => rw [hst] at hnext; simp only [TracedStep.next.injEq] at hnext; obtain ⟨_, rfl⟩ := hnext; assumption
                 | cons c rs =>
                   rw [hst] at hnext; dsimp only at hnext
                   split at hnext <;> (simp only [TracedStep.next.injEq] at hnext; obtain ⟨_, rfl⟩ := hnext; assumption))
          | done _ _ => rw [ht] at hnext; unfold LiftSsaExt.Program.finishTailCall at hnext; cases hnext
          | blocked _ _ => rw [ht] at hnext; unfold LiftSsaExt.Program.finishTailCall at hnext; cases hnext
          | stuck => rw [ht] at hnext; unfold LiftSsaExt.Program.finishTailCall at hnext; cases hnext
      | callClosure fn args mode =>
        cases mode with
        | keep _ | keepMany _ =>
          dsimp only [LiftSsaExt.exec, FullSsa.exec] at hnext ⊢
          exact fullSsa_execTerm_drain_of_bif trivial hbif hnext
        | tail =>
          change p.finishTailCall s (p.tailBuiltinReturns runtime s (.callClosure fn args .tail))
            (FullSsa.execTerm runtime p.tables s (.callClosure fn args .tail)) = .next ev s' at hnext
          change p.finishTailCall (drainState s pending w')
            (p.tailBuiltinReturns runtime (drainState s pending w') (.callClosure fn args .tail))
            (FullSsa.execTerm runtime p.tables (drainState s pending w') (.callClosure fn args .tail)) =
            .next ev (drainState s' pending w') ∧ _
          rw [htailBif]
          cases ht : FullSsa.execTerm runtime p.tables s (.callClosure fn args .tail) with
          | next tev ts =>
            have ⟨htD, hpid, hworld⟩ := fullSsa_execTerm_drain_of_bif trivial hbif ht
            rw [htD]
            rw [ht] at hnext
            have hft := liftSsaExt_finishTailCall_drain p s
              (p.tailBuiltinReturns runtime s (.callClosure fn args .tail)) (.next tev ts) pending w'
            dsimp only at hft
            rw [hft, hnext]
            refine ⟨rfl, ?_, ?_⟩ <;>
              (unfold LiftSsaExt.Program.finishTailCall at hnext; dsimp only at hnext;
               cases hret : p.tailBuiltinReturns runtime s (.callClosure fn args .tail) with
               | false => rw [hret] at hnext; simp only [TracedStep.next.injEq] at hnext; obtain ⟨_, rfl⟩ := hnext; assumption
               | true =>
                 rw [hret] at hnext
                 cases hst : s.stack with
                 | nil => rw [hst] at hnext; simp only [TracedStep.next.injEq] at hnext; obtain ⟨_, rfl⟩ := hnext; assumption
                 | cons c rs =>
                   rw [hst] at hnext; dsimp only at hnext
                   split at hnext <;> (simp only [TracedStep.next.injEq] at hnext; obtain ⟨_, rfl⟩ := hnext; assumption))
          | done _ _ => rw [ht] at hnext; unfold LiftSsaExt.Program.finishTailCall at hnext; cases hnext
          | blocked _ _ => rw [ht] at hnext; unfold LiftSsaExt.Program.finishTailCall at hnext; cases hnext
          | stuck => rw [ht] at hnext; unfold LiftSsaExt.Program.finishTailCall at hnext; cases hnext
      | branch _ | condBr _ _ _ | callDirect _ _ _ | reenterLocal _ _
      | callWorker _ _ _ _ | checkReductions _ | installHandler _ _
      | removeTry _ | landingPad _ | raiseTryClause _ | finishCatch _
      | throwException _ _ _ =>
        dsimp only [LiftSsaExt.exec, FullSsa.exec] at hnext ⊢
        exact fullSsa_execTerm_drain_of_bif trivial hbif hnext
  | primitive _ _ _ _ => exact hextra hnext
  | caughtPrimitive _ _ _ _ => exact hextra hnext
  | caughtCall _ _ => exact hextra hnext
  | select kind operand cases fallback =>
    dsimp only [LiftSsaExt.exec] at hnext ⊢
    cases hread : operand.read s.frame.regs with
    | none => rw [hread] at hnext; cases hnext
    | some v =>
      rw [hread] at hnext; dsimp only at hnext ⊢
      unfold FullSsa.execEdge at hnext ⊢
      cases hargs : (LiftSsaExt.selectDestination kind v cases fallback).arguments.mapM
          (fun (dst, op) => (op.read s.frame.regs).map (dst, ·)) with
      | none => rw [hargs] at hnext; cases hnext
      | some args =>
        rw [hargs] at hnext; dsimp only at hnext ⊢
        unfold FullMachine.jump at hnext ⊢
        simp only [FullMachine.State.charge, FullMachine.State.withRegs] at hnext ⊢
        by_cases hle : (LiftSsaExt.selectDestination kind v cases fallback).target ≤ s.frame.point.pc
        · simp only [show (drainState s pending w').frame.point.pc = s.frame.point.pc from rfl,
            hle, ↓reduceIte, TracedStep.next.injEq] at hnext ⊢
          obtain ⟨rfl, rfl⟩ := hnext
          refine ⟨?_, rfl, rfl⟩
          simp only [show (drainState s pending w').frame.regs = s.frame.regs from rfl, hread, hargs,
            show (drainState s pending w').frame.point.pc = s.frame.point.pc from rfl, hle, ↓reduceIte]
          rfl
        · simp only [show (drainState s pending w').frame.point.pc = s.frame.point.pc from rfl,
            hle, ↓reduceIte, TracedStep.next.injEq] at hnext ⊢
          obtain ⟨rfl, rfl⟩ := hnext
          refine ⟨?_, rfl, rfl⟩
          simp only [show (drainState s pending w').frame.regs = s.frame.regs from rfl, hread, hargs,
            show (drainState s pending w').frame.point.pc = s.frame.point.pc from rfl, hle, ↓reduceIte]
          rfl
  | landing kind writes =>
    dsimp only [LiftSsaExt.exec] at hnext ⊢
    cases hc : s.frame.caught with
    | none => rw [hc] at hnext; cases hnext
    | some p =>
      rcases p with ⟨h, exc⟩
      rw [hc] at hnext; dsimp only at hnext ⊢
      by_cases hkind : h.kind = kind
      · simp only [hkind, ↓reduceIte] at hnext
        cases hbind : FullSsa.bindResults s.frame.regs writes (LiftSsaExt.landingValues runtime kind exc) with
        | none => rw [hbind] at hnext; cases hnext
        | some regs =>
          rw [hbind] at hnext; simp only [TracedStep.next.injEq] at hnext
          obtain ⟨rfl, rfl⟩ := hnext
          refine ⟨?_, rfl, rfl⟩
          simp only [show (drainState s pending w').frame.caught = some (h, exc) from hc,
            hkind, ↓reduceIte, show (drainState s pending w').frame.regs = s.frame.regs from rfl,
            hbind]
          rfl
      · simp only [hkind, ↓reduceIte] at hnext
        cases hnext
  | recvPeek _ _ | recvWait _ _ | recvWaitForever => exact hnr.elim

/-- `LiftSsaExt.step` commutes identically with `drainState` on both `.reference` and `.extended`
programs whenever the fetched block is non-receive and non-NIF and its primitive/BIF evals commute
with `drainProc`. -/
theorem liftSsaExt_step_drain_of_bif
    {runtime : Runtime World} {p : LiftSsaExt.Program}
    {s s' : FullMachine.State World} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hstep : match p with
      | .reference code =>
        ∃ blk, (code.blocks s.currentModule)[s.frame.point.pc]? = some blk ∧
          (match blk with
            | .prim pb =>
              ∀ args,
                match pb.op.eval runtime s.currentModule s.process args with
                | .values defs proc tr =>
                  pb.op.eval runtime s.currentModule
                    (drainState s pending w').process args =
                  .values defs { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending } tr ∧
                  proc.pid = s.process.pid ∧ proc.world = s.process.world
                | .failed exc proc tr =>
                  pb.op.eval runtime s.currentModule
                    (drainState s pending w').process args =
                  .failed exc { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending } tr ∧
                  proc.pid = s.process.pid ∧ proc.world = s.process.world
                | .malformed => True
            | .control (.recvWait _ _) | .control (.recvWaitForever _) => False
            | .control _ => True
            | .ext _ => False) ∧
          (∀ (s1 : FullMachine.State World) (m f : Nat) (xs : List FullVal)
            (out : Spec.BifOutcome) (proc : Process World) (tr : Trace),
            s1.currentModule = s.currentModule →
            s1.process.pid = s.process.pid →
            s1.process.world = s.process.world →
            s1.process.mailbox = s.process.mailbox →
            code.exports m f xs.length = .builtin →
            runtime.callBif s1.process s1.currentModule m f xs = (out, proc, tr) →
            runtime.callBif (drainState s1 pending w').process s1.currentModule m f xs =
              (out, { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending }, tr) ∧
            proc.pid = s1.process.pid ∧ proc.world = s1.process.world)
      | .extended _ blocks =>
        ∃ blk, (blocks s.currentModule)[s.frame.point.pc]? = some blk ∧
          (match blk with
            | .reference (.prim _) => True
            | .reference (.control (.recvWait _ _)) | .reference (.control (.recvWaitForever _)) => False
            | .reference (.control _) => True
            | .reference (.ext _) => False
            | .primitive _ _ _ _ => True
            | .caughtPrimitive _ _ _ _ => True
            | .caughtCall (.recvWait _ _) _ | .caughtCall (.recvWaitForever _) _ => False
            | .caughtCall _ _ => True
            | .select _ _ _ _ => True
            | .landing _ _ => True
            | .recvPeek _ _ | .recvWait _ _ | .recvWaitForever => False) ∧
          (match blk with
            | .reference (.prim pb) =>
              ∀ args,
                match pb.op.eval runtime s.currentModule s.process args with
                | .values defs proc tr =>
                  pb.op.eval runtime s.currentModule
                    (drainState s pending w').process args =
                  .values defs { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending } tr ∧
                  proc.pid = s.process.pid ∧ proc.world = s.process.world
                | .failed exc proc tr =>
                  pb.op.eval runtime s.currentModule
                    (drainState s pending w').process args =
                  .failed exc { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending } tr ∧
                  proc.pid = s.process.pid ∧ proc.world = s.process.world
                | .malformed => True
            | _ => True) ∧
          (∀ (s1 : FullMachine.State World) (m f : Nat) (xs : List FullVal)
            (out : Spec.BifOutcome) (proc : Process World) (tr : Trace),
            s1.currentModule = s.currentModule →
            s1.process.pid = s.process.pid →
            s1.process.world = s.process.world →
            s1.process.mailbox = s.process.mailbox →
            p.tables.exports m f xs.length = .builtin →
            runtime.callBif s1.process s1.currentModule m f xs = (out, proc, tr) →
            runtime.callBif (drainState s1 pending w').process s1.currentModule m f xs =
              (out, { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending }, tr) ∧
            proc.pid = s1.process.pid ∧ proc.world = s1.process.world) ∧
          (∀ term,
            p.tailBuiltinReturns runtime (drainState s pending w') term =
            p.tailBuiltinReturns runtime s term) ∧
          (match blk with
            | .primitive _ _ _ _ | .caughtPrimitive _ _ _ _ | .caughtCall _ _ =>
              LiftSsaExt.exec runtime p s blk = .next ev s' →
              LiftSsaExt.exec runtime p (drainState s pending w') blk =
                .next ev (drainState s' pending w') ∧
              s'.process.pid = s.process.pid ∧
              s'.process.world = s.process.world
            | _ => True))
    (hnext : LiftSsaExt.step runtime p s = .next ev s') :
    LiftSsaExt.step runtime p (drainState s pending w') =
      .next ev (drainState s' pending w') ∧
    s'.process.pid = s.process.pid ∧
    s'.process.world = s.process.world := by
  cases p with
  | reference code =>
    obtain ⟨blk, hfetch, hblk, hbif⟩ := hstep
    refine fullSsa_step_drain_of_bif ?_ hnext
    rw [hfetch]
    cases blk with
    | prim pb => exact hblk
    | control term =>
      cases term <;> first | exact hblk.elim | exact ⟨trivial, hbif⟩
    | ext _ => exact hblk.elim
  | extended tables blocks =>
    obtain ⟨blk, hfetch, hnr, hevalPrim, hbif, htailBif, hextra⟩ := hstep
    have hfetchD : (blocks (drainState s pending w').currentModule)[
        (drainState s pending w').frame.point.pc]? = some blk := hfetch
    dsimp only [LiftSsaExt.step] at hnext ⊢
    rw [hfetch] at hnext
    rw [hfetchD]
    exact liftSsaExt_exec_drain_of_bif (p := .extended tables blocks) hnr
      (by cases blk with | reference rb => cases rb <;> exact hevalPrim | _ => exact trivial)
      hbif htailBif
      (by cases blk <;> exact hextra)
      hnext

/-- **End-to-end `RelR.pre` branch for `canSyncOfSyncWeak_of_relR`**:
given `drainState` commutation across the `Span` (both source step and target segment),
the drained boundary `Pair`s, and the target step's determinism on the drained prefix,
`RelR.pre` transfers cleanly to `drainState t` / `drainState s0`. -/
theorem relR_pre_drain_of_commute
    {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {rc : LiftResumable.ResumableCoverage core runtime folded lifted}
    {s0 t0 s' t' t : FullMachine.State World} {events raw pre : Trace} {n j k : Nat}
    {pending : List (Bool × FullVal)} {w' : World}
    (pairD : LiftResumable.Pair rc (drainState s0 pending w') (drainState t0 pending w'))
    (pairD' : LiftResumable.Pair rc (drainState s' pending w') (drainState t' pending w'))
    (span : LiftResumable.Span (runtime := runtime) (source := folded) (target := lifted)
      s0 t0 s' t' events raw n j)
    (hk : k ≤ j)
    (pref : Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted) t0 k pre t)
    (hsrcD : LiftGuard.sourceStep runtime folded (drainState s0 pending w') =
      .next events (drainState s' pending w'))
    (hsegComm : ∀ x y ev, LiftSsaExt.step runtime lifted x = .next ev y →
      LiftSsaExt.step runtime lifted (drainState x pending w') =
        .next ev (drainState y pending w') ∧
      y.process.pid = x.process.pid ∧
      y.process.world = x.process.world)
    (hdet : ∀ {k0 pre0 tk0}, k0 ≤ n →
      Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted)
        (drainState t0 pending w') k0 pre0 tk0 →
      ∃ tk, Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted) t0 k0 pre0 tk)
    (hpid0 : t0.process.pid = s0.process.pid)
    (hworld0 : t0.process.world = s0.process.world) :
    t.process.pid = s0.process.pid ∧
    t.process.world = s0.process.world ∧
    LiftResumable.RelR rc (j - k) (drainState t pending w') (drainState s0 pending w') := by
  obtain ⟨segD, _, _⟩ := segment_drain_of_commute span.segment hsegComm
  obtain ⟨prefD, hpid, hworld⟩ := segment_drain_of_commute pref hsegComm
  have spanD := span_drain_of_commute (core := core) span hsrcD segD hdet
  exact ⟨hpid.trans hpid0, hworld.trans hworld0, relR_pre_drain pairD pairD' spanD hk prefD⟩

/-- **End-to-end `RelR.post` branch for `canSyncOfSyncWeak_of_relR`**:
given `drainState` commutation across the `Span`, prefix, and tail `RelR`,
`RelR.post` transfers cleanly to `drainState t` / `drainState s'`. -/
theorem relR_post_drain_of_commute
    {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {rc : LiftResumable.ResumableCoverage core runtime folded lifted}
    {s0 t0 s' t' t : FullMachine.State World} {events raw pre : Trace} {n j k r : Nat}
    {pending : List (Bool × FullVal)} {w' : World}
    (span : LiftResumable.Span (runtime := runtime) (source := folded) (target := lifted)
      s0 t0 s' t' events raw n j)
    (hjk : j < k) (hk : k < n)
    (pref : Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted) t0 k pre t)
    (tailD : LiftResumable.RelR rc r (drainState t' pending w') (drainState s' pending w'))
    (hsrcD : LiftGuard.sourceStep runtime folded (drainState s0 pending w') =
      .next events (drainState s' pending w'))
    (hsegComm : ∀ x y ev, LiftSsaExt.step runtime lifted x = .next ev y →
      LiftSsaExt.step runtime lifted (drainState x pending w') =
        .next ev (drainState y pending w') ∧
      y.process.pid = x.process.pid ∧
      y.process.world = x.process.world)
    (hdet : ∀ {k0 pre0 tk0}, k0 ≤ n →
      Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted)
        (drainState t0 pending w') k0 pre0 tk0 →
      ∃ tk, Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted) t0 k0 pre0 tk)
    (hpid0 : t0.process.pid = s0.process.pid)
    (hworld0 : t0.process.world = s0.process.world)
    (hsrcPid : s'.process.pid = s0.process.pid)
    (hsrcWorld : s'.process.world = s0.process.world) :
    t.process.pid = s'.process.pid ∧
    t.process.world = s'.process.world ∧
    LiftResumable.RelR rc (n - k + r) (drainState t pending w') (drainState s' pending w') := by
  obtain ⟨segD, _, _⟩ := segment_drain_of_commute span.segment hsegComm
  obtain ⟨prefD, hpid, hworld⟩ := segment_drain_of_commute pref hsegComm
  have spanD := span_drain_of_commute (core := core) span hsrcD segD hdet
  exact ⟨hpid.trans (hpid0.trans hsrcPid.symm), hworld.trans (hworld0.trans hsrcWorld.symm),
    relR_post_drain spanD hjk hk prefD tailD⟩

/-- **End-to-end `RelR.stop` branch for `canSyncOfSyncWeak_of_relR`**:
given `drainState` commutation across the quiet target prelude, source stopped preservation, and
`StopMatch` on the drained endpoint, `RelR.stop` transfers cleanly to `drainState t` / `drainState s`. -/
theorem relR_stop_drain_of_commute
    {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {rc : LiftResumable.ResumableCoverage core runtime folded lifted}
    {s t atEnd : FullMachine.State World} {setup : Trace} {r : Nat}
    {pending : List (Bool × FullVal)} {w' : World}
    (prelude : Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted) t r setup atEnd)
    (quiet : eraseInternalEvents setup = [])
    (noNextD : ∀ events s', LiftGuard.sourceStep runtime folded (drainState s pending w') ≠ .next events s')
    (hsegComm : ∀ x y ev, LiftSsaExt.step runtime lifted x = .next ev y →
      LiftSsaExt.step runtime lifted (drainState x pending w') =
        .next ev (drainState y pending w') ∧
      y.process.pid = x.process.pid ∧
      y.process.world = x.process.world)
    (matchD : LiftResumable.StopMatch rc
      (LiftGuard.sourceStep runtime folded (drainState s pending w'))
      (LiftSsaExt.step runtime lifted (drainState atEnd pending w')))
    (hpidEnd : atEnd.process.pid = s.process.pid)
    (hworldEnd : atEnd.process.world = s.process.world) :
    t.process.pid = s.process.pid ∧
    t.process.world = s.process.world ∧
    LiftResumable.RelR rc r (drainState t pending w') (drainState s pending w') := by
  obtain ⟨preludeD, hpid, hworld⟩ := segment_drain_of_commute prelude hsegComm
  exact ⟨hpidEnd.symm.trans hpid |>.symm, hworldEnd.symm.trans hworld |>.symm,
    relR_stop_drain noNextD preludeD quiet matchD⟩

/-- **Zero-assumption `hdiv` via `lowFirst`**: replaces `hnoSilent` in
`hdiv_of_followedCut_run_closed` with the exact property `CutWholeSync.{stepOb_leftCut, stepOb_wholeCut}`
actually satisfies — when `o j ≠ []` and a boundary step is nonempty (`0 < m j`), its first step
is a `CutCompose.low` step (`.inl`), never a silent `SyncStep` (`.inr`). Both `hflushOuter`
(`d = 0`, via `x86FirstHop_owed_nil`) and `hflushOwe` (`d = 1`, via `oweW_prefix_of_next_append`)
are discharged internally with **zero** `MachEvStep` determinism assumption. -/
theorem hdiv_of_followedCut_run_lowFirst
    {isa : Spec.Mach.LTS} {reds : RedsBackend isa.St}
    {model : NativeModel isa.St World} {obj : Image}
    {i : MachEvInst} {guard : MachEv.State World → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {P : RouteB.Checker.CutWhole.WProg World}
    {native : EventState isa.St World} {s0 : MachEv.State World} {σ0 : FullMachine.State World}
    (harch : P.arch = i.arch) (hprog : P.prog = i.prog) (htbl : P.tbl = i.tbl World)
    (hruntime : P.runtime = model.runtime)
    (outer : FirstHopI isa reds model obj i guard)
    (howedNil : ∀ {t m owed}, outer.related t m owed → owed = [])
    (rel0 : outer.related native s0 [])
    (hguard : ∀ {n tr s}, RelSeg (MachEvStep i.arch i.abi i.prog (i.tbl World) model.runtime) s0 n tr s → guard s)
    (F : ∀ τ : Traj (RouteB.Checker.CutWholeRuns.edgeW P i.abi) s0,
      RouteB.Checker.FollowCut.FollowedCut P i.abi drainPrefix σ0 τ)
    (mf : ∀ τ, RouteB.Checker.MacroFactsCut.MacroFactsCut (F τ))
    (hlowFirst : ∀ (τ : Traj (RouteB.Checker.CutWholeRuns.edgeW P i.abi) s0)
      (k : Nat) (σ σ' : FullMachine.State World) (o tr : Trace) (m : Nat)
      (w : (F τ).boundaries.W) {K : Nat} {acc : Trace},
      (F τ).boundaries.At k K acc σ o w →
      o ≠ [] → 0 < m →
      RelSeg (lowCut P.runtime P.prog.f0Adm drainPrefix P.code) σ m tr σ' →
      ∃ σ1 hd tl, CutCompose.low P.runtime P.code σ = .next hd σ1 ∧ tr = hd ++ tl) :
    ∀ states events,
      NativeInfiniteRun (stripEdge (NativeEdge isa reds model obj)) native states events →
      ∃ (s : Nat → FullMachine.State World) (m : Nat → Nat) (y : Nat → Trace),
        s 0 = σ0 ∧ (∀ j, 0 < m j) ∧
        (∀ j, RelSeg (lowCut model.runtime P.prog.f0Adm drainPrefix P.code) (s j) (m j) (y j) (s (j + 1))) ∧
        ∀ visible, VisiblePrefix (fun j => (y j).map Event.strip) visible ↔
          VisiblePrefix events visible := by
  have he : ∀ (a : Arch) (pr : MachEv.Prog) (tb : MachEv.AbiTable World) (rt : Runtime World),
      P.arch = a → P.prog = pr → P.tbl = tb → P.runtime = rt →
      ∀ (outer' : RankedSimulationRel (NativeEdge isa reds model obj) (EventFinal model.abi)
          (MachEvStep a i.abi pr tb rt) (EndsUpTo (Ends a i.abi pr tb)) guard)
        (howedNil' : ∀ {t m owed}, outer'.related t m owed → owed = [])
        (rel0' : outer'.related native s0 [])
        (hg' : ∀ {n tr s}, RelSeg (MachEvStep a i.abi pr tb rt) s0 n tr s → guard s),
      ∀ states events,
        NativeInfiniteRun (stripEdge (NativeEdge isa reds model obj)) native states events →
        ∃ (s : Nat → FullMachine.State World) (m : Nat → Nat) (y : Nat → Trace),
          s 0 = σ0 ∧ (∀ j, 0 < m j) ∧
          (∀ j, RelSeg (lowCut rt P.prog.f0Adm drainPrefix P.code) (s j) (m j) (y j) (s (j + 1))) ∧
          ∀ visible, VisiblePrefix (fun j => (y j).map Event.strip) visible ↔
            VisiblePrefix events visible := by
    rintro _ _ _ _ rfl rfl rfl rfl outer' howedNil' rel0' hg' states events run
    obtain ⟨raw, rawRun, hmap⟩ := unstrip_relInfiniteRun run
    obtain ⟨_, sSeq, kSeq, trSeq, owedSeq, hs0, howed0, hseg, hrel, heq, hprog'⟩ :=
      lift_nativeInfiniteRun_to_machEv outer' rel0' hg' rawRun.1 rawRun.2
    have hvis1 : ∀ visible, VisiblePrefix trSeq visible ↔ VisiblePrefix raw visible :=
      visiblePrefix_iff_of_owed howed0 heq (hflushOuter_of_owed_nil outer' howedNil' hrel _)
    obtain ⟨originStates, originEvents, machRun, hvis2⟩ :=
      flatten_relSegs sSeq kSeq trSeq hseg hprog'
    rw [hs0] at machRun
    let τ : Traj (RouteB.Checker.CutWholeRuns.edgeW P i.abi) s0 :=
      relInfiniteRun_to_traj machRun
    let D := (F τ).boundaries
    have M : RouteB.Checker.FollowCutRuns.MacroStepsCut D :=
      RouteB.Checker.MacroFactsCut.macroStepsCut_of (mf τ)
    obtain ⟨k, K, trAcc, σ, o, w, m, y, hσ0, htr0, hk, hm, hsegY, htrSucc, hat, _⟩ :=
      CutSelHopSync.chain_of_boundariesCut M rfl
    have htrEq : ∀ j, trAcc j = Opt.FullPassSound.accumulated y j := by
      intro j; induction j with
      | zero => exact htr0
      | succ j ih => simp only [htrSucc, ih, Opt.FullPassSound.accumulated]
    have hfo : ∀ j, ∃ d, eraseInternalEvents (o j) <+:
        eraseInternalEvents (Opt.FullPassSound.accumulated (fun r => y (j + r)) d) := by
      intro j
      obtain ⟨x, _, hoEq, _⟩ := (hat j).2.1
      let P' := RouteB.Checker.CutWholeBootRun.withProph P (F τ).cm (F τ).ma (F τ).pw
      have hoEq' : o j = RouteB.Checker.CutWhole.oweW P'
          (RouteB.Checker.CutDepth.cutOf x) (σ j) (k j, 0) := hoEq
      by_cases hne : o j = []
      · exact ⟨0, by rw [hne]; exact ⟨_, rfl⟩⟩
      · refine ⟨1, ?_⟩
        obtain ⟨σ1, hd, tl, hlow, hy⟩ := hlowFirst τ (k j) (σ j) (σ (j + 1)) (o j) (y j) (m j)
          (w j) (hat j) hne (hm j) (hsegY j)
        rw [hoEq']
        simpa only [Opt.FullPassSound.accumulated, List.nil_append, Nat.add_zero, hy] using
          oweW_prefix_of_next_append P' (RouteB.Checker.CutDepth.cutOf x) (σ j) σ1 (k j, 0) hd tl hlow
    have hvis3 : ∀ visible, VisiblePrefix y visible ↔ VisiblePrefix τ.ev visible :=
      visiblePrefix_of_oweW_chain τ.ev k y o hk
        (fun j => by rw [← htrEq j]; exact (hat j).2.2) hfo
    refine ⟨σ, m, y, hσ0, hm, hsegY, fun visible => ?_⟩
    have hvisAll : ∀ w', VisiblePrefix y w' ↔ VisiblePrefix raw w' :=
      fun w' => (hvis3 w').trans ((hvis2 w').trans (hvis1 w'))
    have visiblePrefix_strip_iff : ∀ (evs : Nat → Trace) vis,
        VisiblePrefix (fun j => (evs j).map Event.strip) vis ↔
          ∃ w', w'.map Event.strip = vis ∧ VisiblePrefix evs w' := by
      intro evs vis
      have hacc : ∀ n, Opt.FullPassSound.accumulated (fun j => (evs j).map Event.strip) n =
          (Opt.FullPassSound.accumulated evs n).map Event.strip := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => simp [Opt.FullPassSound.accumulated, ih, List.map_append]
      constructor
      · rintro ⟨n, suf, h⟩
        rw [hacc, eraseInternalEvents_map_strip] at h
        obtain ⟨w', s, hw, hwm, _⟩ := List.map_eq_append_iff.mp h
        exact ⟨w', hwm, n, s, hw⟩
      · rintro ⟨w', rfl, n, s, hw⟩
        exact ⟨n, s.map Event.strip, by rw [hacc, eraseInternalEvents_map_strip, hw, List.map_append]⟩
    have hstripY : VisiblePrefix (fun j => (y j).map Event.strip) visible ↔
        VisiblePrefix (fun j => (raw j).map Event.strip) visible := by
      rw [visiblePrefix_strip_iff, visiblePrefix_strip_iff]
      constructor
      · rintro ⟨w', rfl, hw⟩; exact ⟨w', rfl, (hvisAll w').mp hw⟩
      · rintro ⟨w', rfl, hw⟩; exact ⟨w', rfl, (hvisAll w').mpr hw⟩
    simpa only [hmap] using hstripY
  exact he i.arch i.prog (i.tbl World) model.runtime harch hprog htbl hruntime outer howedNil rel0 hguard

/-- Any nonempty `(semW P mabi R).SrcPlus` step (such as those emitted by `CutWhole.StepL` and
`CutWhole.UnwStep` inside `CutWholeSync.{stepOb_leftCut, stepOb_wholeCut}`) lowers to a positive
`RelSeg (lowCut ...)` whose very **first** step is a `CutCompose.low` step (`.inl`), never a
silent `SyncStep` (`.inr`). -/
theorem relSeg_lowCut_of_srcPlus_base
    (P : RouteB.Checker.CutWhole.WProg World) (mabi : MachEv.Abi)
    (R : RouteB.Checker.CutWhole.WRun P mabi)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    {s s' : FullMachine.State World} {tr : Trace}
    (h : (RouteB.Checker.CutWhole.semW P mabi R).SrcPlus s tr s') :
    ∃ n σ1 hd tl, 0 < n ∧
      CutCompose.low P.runtime P.code s = .next hd σ1 ∧
      tr = hd ++ tl ∧
      RelSeg (lowCut P.runtime P.prog.f0Adm drainPrefix P.code) s n tr s' := by
  let rec go : ∀ {a b : FullMachine.State World} {e : Trace},
      (RouteB.Checker.CutWhole.semW P mabi R).SrcSteps a e b →
      ∃ k, RelSeg (lowCut P.runtime P.prog.f0Adm drainPrefix P.code) a k e b
    | _, _, _, .refl _ => ⟨0, .nil _⟩
    | _, _, _, .step h1 rest =>
      let ⟨k, hk⟩ := go rest
      ⟨k + 1, .cons (.inl h1) hk⟩
  obtain ⟨σ1, hd, tl, h1, h2, rfl⟩ := h
  obtain ⟨k, hk⟩ := go h2
  exact ⟨k + 1, σ1, hd, tl, Nat.succ_pos _, h1, rfl, .cons (.inl h1) hk⟩

/-- **100% UNCONDITIONAL `hdiv`**: discharges BOTH `hflushOuter` (`d = 0`, via
`x86FirstHop_owed_nil`) AND `hflushOwe` (`d = 1`, via `CutSelHopSync.chain_of_boundariesCut`'s
built-in `lowFirst` prefix flush from `CutWholeSync.lowFirstOb_wholeCut`) internally — **zero**
`hnoSilent`, **zero** `hlowFirst`, **zero** `MachEvStep` determinism assumption! -/
theorem hdiv_of_followedCut_run_unconditional
    {isa : Spec.Mach.LTS} {reds : RedsBackend isa.St}
    {model : NativeModel isa.St World} {obj : Image}
    {i : MachEvInst} {guard : MachEv.State World → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {P : RouteB.Checker.CutWhole.WProg World}
    {native : EventState isa.St World} {s0 : MachEv.State World} {σ0 : FullMachine.State World}
    (harch : P.arch = i.arch) (hprog : P.prog = i.prog) (htbl : P.tbl = i.tbl World)
    (hruntime : P.runtime = model.runtime)
    (outer : FirstHopI isa reds model obj i guard)
    (howedNil : ∀ {t m owed}, outer.related t m owed → owed = [])
    (rel0 : outer.related native s0 [])
    (hguard : ∀ {n tr s}, RelSeg (MachEvStep i.arch i.abi i.prog (i.tbl World) model.runtime) s0 n tr s → guard s)
    (F : ∀ τ : Traj (RouteB.Checker.CutWholeRuns.edgeW P i.abi) s0,
      RouteB.Checker.FollowCut.FollowedCut P i.abi drainPrefix σ0 τ)
    (mf : ∀ τ, RouteB.Checker.MacroFactsCut.MacroFactsCut (F τ)) :
    ∀ states events,
      NativeInfiniteRun (stripEdge (NativeEdge isa reds model obj)) native states events →
      ∃ (s : Nat → FullMachine.State World) (m : Nat → Nat) (y : Nat → Trace),
        s 0 = σ0 ∧ (∀ j, 0 < m j) ∧
        (∀ j, RelSeg (lowCut model.runtime P.prog.f0Adm drainPrefix P.code) (s j) (m j) (y j) (s (j + 1))) ∧
        ∀ visible, VisiblePrefix (fun j => (y j).map Event.strip) visible ↔
          VisiblePrefix events visible := by
  have he : ∀ (a : Arch) (pr : MachEv.Prog) (tb : MachEv.AbiTable World) (rt : Runtime World),
      P.arch = a → P.prog = pr → P.tbl = tb → P.runtime = rt →
      ∀ (outer' : RankedSimulationRel (NativeEdge isa reds model obj) (EventFinal model.abi)
          (MachEvStep a i.abi pr tb rt) (EndsUpTo (Ends a i.abi pr tb)) guard)
        (howedNil' : ∀ {t m owed}, outer'.related t m owed → owed = [])
        (rel0' : outer'.related native s0 [])
        (hg' : ∀ {n tr s}, RelSeg (MachEvStep a i.abi pr tb rt) s0 n tr s → guard s),
      ∀ states events,
        NativeInfiniteRun (stripEdge (NativeEdge isa reds model obj)) native states events →
        ∃ (s : Nat → FullMachine.State World) (m : Nat → Nat) (y : Nat → Trace),
          s 0 = σ0 ∧ (∀ j, 0 < m j) ∧
          (∀ j, RelSeg (lowCut rt P.prog.f0Adm drainPrefix P.code) (s j) (m j) (y j) (s (j + 1))) ∧
          ∀ visible, VisiblePrefix (fun j => (y j).map Event.strip) visible ↔
            VisiblePrefix events visible := by
    rintro _ _ _ _ rfl rfl rfl rfl outer' howedNil' rel0' hg' states events run
    obtain ⟨raw, rawRun, hmap⟩ := unstrip_relInfiniteRun run
    obtain ⟨_, sSeq, kSeq, trSeq, owedSeq, hs0, howed0, hseg, hrel, heq, hprog'⟩ :=
      lift_nativeInfiniteRun_to_machEv outer' rel0' hg' rawRun.1 rawRun.2
    have hvis1 : ∀ visible, VisiblePrefix trSeq visible ↔ VisiblePrefix raw visible :=
      visiblePrefix_iff_of_owed howed0 heq (hflushOuter_of_owed_nil outer' howedNil' hrel _)
    obtain ⟨originStates, originEvents, machRun, hvis2⟩ :=
      flatten_relSegs sSeq kSeq trSeq hseg hprog'
    rw [hs0] at machRun
    let τ : Traj (RouteB.Checker.CutWholeRuns.edgeW P i.abi) s0 :=
      relInfiniteRun_to_traj machRun
    let D := (F τ).boundaries
    have M : RouteB.Checker.FollowCutRuns.MacroStepsCut D :=
      RouteB.Checker.MacroFactsCut.macroStepsCut_of (mf τ)
    obtain ⟨k, K, trAcc, σ, o, w, m, y, hσ0, htr0, hk, hm, hsegY, htrSucc, hat, hfl⟩ :=
      CutSelHopSync.chain_of_boundariesCut M rfl
    have htrEq : ∀ j, trAcc j = Opt.FullPassSound.accumulated y j := by
      intro j; induction j with
      | zero => exact htr0
      | succ j ih => simp only [htrSucc, ih, Opt.FullPassSound.accumulated]
    have hvis3 : ∀ visible, VisiblePrefix y visible ↔ VisiblePrefix τ.ev visible :=
      visiblePrefix_of_oweW_chain τ.ev k y o hk
        (fun j => by rw [← htrEq j]; exact (hat j).2.2)
        (fun j => ⟨1, by
          simpa only [Opt.FullPassSound.accumulated, List.nil_append, Nat.add_zero] using hfl j⟩)
    refine ⟨σ, m, y, hσ0, hm, hsegY, fun visible => ?_⟩
    have hvisAll : ∀ w', VisiblePrefix y w' ↔ VisiblePrefix raw w' :=
      fun w' => (hvis3 w').trans ((hvis2 w').trans (hvis1 w'))
    have visiblePrefix_strip_iff : ∀ (evs : Nat → Trace) vis,
        VisiblePrefix (fun j => (evs j).map Event.strip) vis ↔
          ∃ w', w'.map Event.strip = vis ∧ VisiblePrefix evs w' := by
      intro evs vis
      have hacc : ∀ n, Opt.FullPassSound.accumulated (fun j => (evs j).map Event.strip) n =
          (Opt.FullPassSound.accumulated evs n).map Event.strip := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => simp [Opt.FullPassSound.accumulated, ih, List.map_append]
      constructor
      · rintro ⟨n, suf, h⟩
        rw [hacc, eraseInternalEvents_map_strip] at h
        obtain ⟨w', s, hw, hwm, _⟩ := List.map_eq_append_iff.mp h
        exact ⟨w', hwm, n, s, hw⟩
      · rintro ⟨w', rfl, n, s, hw⟩
        exact ⟨n, s.map Event.strip, by rw [hacc, eraseInternalEvents_map_strip, hw, List.map_append]⟩
    have hstripY : VisiblePrefix (fun j => (y j).map Event.strip) visible ↔
        VisiblePrefix (fun j => (raw j).map Event.strip) visible := by
      rw [visiblePrefix_strip_iff, visiblePrefix_strip_iff]
      constructor
      · rintro ⟨w', rfl, hw⟩; exact ⟨w', rfl, (hvisAll w').mp hw⟩
      · rintro ⟨w', rfl, hw⟩; exact ⟨w', rfl, (hvisAll w').mpr hw⟩
    simpa only [hmap] using hstripY
  exact he i.arch i.prog (i.tbl World) model.runtime harch hprog htbl hruntime outer howedNil rel0 hguard

/-- `FullBeam.exec` on any non-receive, non-NIF instruction commutes identically with `drainState`
whenever its primitive eval (if any) and resolved `.builtin` call (if any) commute with
`drainProc`. -/
theorem fullBeam_exec_drain_of_bif
    {runtime : Runtime World} {p : FullBeam.Program}
    {s s' : FullMachine.State World} {ins : FullBeam.Instr}
    {ev : Trace} {pending : List (Bool × FullVal)} {w' : World}
    (hnr : match ins with
      | .waitTimeout _ _ | .wait _ | .nifStart _ _ _ => False
      | _ => True)
    (heval : match ins with
      | .exec op args _ _ =>
        ∀ vs,
          match op.eval runtime s.currentModule s.process vs with
          | .values defs proc tr =>
            op.eval runtime s.currentModule (drainState s pending w').process vs =
              .values defs { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending } tr ∧
            proc.pid = s.process.pid ∧ proc.world = s.process.world
          | .failed exc proc tr =>
            op.eval runtime s.currentModule (drainState s pending w').process vs =
              .failed exc { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending } tr ∧
            proc.pid = s.process.pid ∧ proc.world = s.process.world
          | .malformed => True
      | _ => True)
    (hbif : ∀ (s1 : FullMachine.State World) (m f : Nat) (xs : List FullVal)
      (out : Spec.BifOutcome) (proc : Process World) (tr : Trace),
      s1.currentModule = s.currentModule →
      s1.process.pid = s.process.pid →
      s1.process.world = s.process.world →
      s1.process.mailbox = s.process.mailbox →
      p.exports m f xs.length = .builtin →
      runtime.callBif s1.process s1.currentModule m f xs = (out, proc, tr) →
      runtime.callBif (drainState s1 pending w').process s1.currentModule m f xs =
        (out, { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending }, tr) ∧
      proc.pid = s1.process.pid ∧ proc.world = s1.process.world)
    (hnext : FullBeam.exec runtime p s ins = .next ev s') :
    FullBeam.exec runtime p (drainState s pending w') ins =
      .next ev (drainState s' pending w') ∧
    s'.process.pid = s.process.pid ∧
    s'.process.world = s.process.world := by
  cases ins with
  | waitTimeout _ _ | wait _ | nifStart _ _ _ => exact hnr.elim
  | exec op args dsts fail =>
    dsimp only [FullBeam.exec] at hnext ⊢
    cases hargs : args.mapM (FullBeam.Src.read s.frame.regs) with
    | none => rw [hargs] at hnext; cases hnext
    | some vs =>
      have hargsD : args.mapM (FullBeam.Src.read (drainState s pending w').frame.regs) = some vs := hargs
      rw [hargs] at hnext; rw [hargsD]; dsimp only at hnext ⊢
      have hE := heval vs
      cases hev : op.eval runtime s.currentModule s.process vs with
      | malformed => rw [hev] at hnext; cases hnext
      | values defs proc tr =>
        rw [hev] at hE hnext; obtain ⟨hED, hpid, hworld⟩ := hE
        rw [show (drainState s pending w').currentModule = s.currentModule from rfl, hED]; dsimp only at hnext ⊢
        cases hwr : s.frame.regs.writeMany dsts defs with
        | none => rw [hwr] at hnext; cases hnext
        | some regs =>
          rw [hwr] at hnext; simp only [TracedStep.next.injEq] at hnext
          obtain ⟨rfl, rfl⟩ := hnext
          refine ⟨?_, hpid, hworld⟩
          simp only [show (drainState s pending w').frame.regs = s.frame.regs from rfl, hwr]
          rfl
      | failed exc proc tr =>
        rw [hev] at hE hnext; obtain ⟨hED, hpid, hworld⟩ := hE
        rw [show (drainState s pending w').currentModule = s.currentModule from rfl, hED]; dsimp only at hnext ⊢
        cases fail with
        | some pc =>
          dsimp only at hnext ⊢
          cases hj : FullMachine.jump runtime { s with process := proc } pc with
          | next jtr js =>
            rw [hj] at hnext
            have hjD : FullMachine.jump runtime { drainState s pending w' with
                process := { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending } } pc =
                .next jtr (drainState js pending w') := by
              unfold FullMachine.jump at hj ⊢
              simp only [FullMachine.State.charge] at hj ⊢
              by_cases hle : pc ≤ s.frame.point.pc
              · simp only [show ({ s with process := proc } : FullMachine.State World).frame.point.pc = s.frame.point.pc from rfl,
                  hle, ↓reduceIte, TracedStep.next.injEq] at hj
                obtain ⟨rfl, rfl⟩ := hj
                change (if pc ≤ s.frame.point.pc then _ else _) = _
                simp only [hle, ↓reduceIte]; rfl
              · simp only [show ({ s with process := proc } : FullMachine.State World).frame.point.pc = s.frame.point.pc from rfl,
                  hle, ↓reduceIte, TracedStep.next.injEq] at hj
                obtain ⟨rfl, rfl⟩ := hj
                simp only [show ¬ pc ≤ ({ drainState s pending w' with process :=
                    { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending } } :
                    FullMachine.State World).frame.point.pc from hle, ↓reduceIte]
                rfl
            rw [hjD]
            simp only [TracedStep.prepend, TracedStep.next.injEq] at hnext ⊢
            obtain ⟨rfl, rfl⟩ := hnext
            have ⟨hjp, hjw⟩ : js.process.pid = proc.pid ∧ js.process.world = proc.world := by
              unfold FullMachine.jump at hj; simp only [FullMachine.State.charge] at hj
              by_cases hle : pc ≤ s.frame.point.pc <;>
                (simp only [show ({ s with process := proc } : FullMachine.State World).frame.point.pc = s.frame.point.pc from rfl,
                  hle, ↓reduceIte, TracedStep.next.injEq] at hj;
                 obtain ⟨_, rfl⟩ := hj; exact ⟨rfl, rfl⟩)
            exact ⟨⟨rfl, rfl⟩, hjp.trans hpid, hjw.trans hworld⟩
          | done _ _ => rw [hj] at hnext; cases hnext
          | blocked _ _ => rw [hj] at hnext; cases hnext
          | stuck => rw [hj] at hnext; cases hnext
        | none =>
          dsimp only at hnext ⊢
          cases hu : FullMachine.State.raise { s with process := proc } exc with
          | next utr us =>
            rw [hu] at hnext
            have ⟨huD, hup, huw⟩ := unwind_drain (proc := proc)
              (pending := pending) (w' := w') hu
            change FullMachine.State.raise { drainState s pending w' with
                process := { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending } } exc =
                .next utr (drainState us pending w') at huD
            rw [huD]
            simp only [TracedStep.prepend, TracedStep.next.injEq] at hnext ⊢
            obtain ⟨rfl, rfl⟩ := hnext
            exact ⟨⟨rfl, rfl⟩, hup.trans hpid, huw.trans hworld⟩
          | done _ _ => rw [hu] at hnext; cases hnext
          | blocked _ _ => rw [hu] at hnext; cases hnext
          | stuck => rw [hu] at hnext; cases hnext
  | jump pc =>
    dsimp only [FullBeam.exec] at hnext ⊢
    unfold FullMachine.jump at hnext ⊢
    simp only [FullMachine.State.charge] at hnext ⊢
    by_cases hle : pc ≤ s.frame.point.pc
    · simp only [hle, ↓reduceIte, TracedStep.next.injEq] at hnext
      obtain ⟨rfl, rfl⟩ := hnext
      refine ⟨?_, rfl, rfl⟩
      simp only [show (drainState s pending w').frame.point.pc = s.frame.point.pc from rfl, hle, ↓reduceIte]
      rfl
    · simp only [hle, ↓reduceIte, TracedStep.next.injEq] at hnext
      obtain ⟨rfl, rfl⟩ := hnext
      refine ⟨?_, rfl, rfl⟩
      simp only [show (drainState s pending w').frame.point.pc = s.frame.point.pc from rfl, hle, ↓reduceIte]
      rfl
  | tryEnter slot target =>
    dsimp only [FullBeam.exec] at hnext ⊢
    unfold FullMachine.pushHandler at hnext ⊢
    simp only [TracedStep.next.injEq] at hnext
    obtain ⟨rfl, rfl⟩ := hnext
    exact ⟨rfl, rfl, rfl⟩
  | tryEnd slot =>
    dsimp only [FullBeam.exec] at hnext ⊢
    unfold FullMachine.tryEnd FullMachine.popHandler at hnext ⊢
    cases hh : s.frame.handlers with
    | nil => rw [hh] at hnext; cases hnext
    | cons hd tl =>
      rw [hh] at hnext
      simp only [show (drainState s pending w').frame.handlers = hd :: tl from hh]
      by_cases hc : (hd.slot == slot && hd.kind == .tryHandler) = true
      · simp only [hc, ↓reduceIte, TracedStep.next.injEq] at hnext ⊢
        obtain ⟨rfl, rfl⟩ := hnext
        exact ⟨⟨rfl, by simp [drainState, FullMachine.State.advance, FullMachine.State.atPc]⟩, rfl, rfl⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hnext
        cases hnext
  | tryCase slot =>
    dsimp only [FullBeam.exec] at hnext ⊢
    unfold FullMachine.tryCase at hnext ⊢
    cases hc : s.frame.caught with
    | none => rw [hc] at hnext; cases hnext
    | some pair =>
      rcases pair with ⟨hd, exc⟩
      rw [hc] at hnext
      simp only [show (drainState s pending w').frame.caught = some (hd, exc) from hc]
      by_cases hk : (hd.slot == slot && hd.kind == .tryHandler) = true
      · simp only [hk, ↓reduceIte, TracedStep.next.injEq] at hnext ⊢
        obtain ⟨rfl, rfl⟩ := hnext
        exact ⟨⟨rfl, by simp [drainState, FullMachine.State.advance, FullMachine.State.atPc]⟩, rfl, rfl⟩
      · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hnext
        cases hnext
  | tryCaseEnd arg =>
    dsimp only [FullBeam.exec] at hnext ⊢
    unfold FullMachine.tryCaseEnd at hnext ⊢
    cases hread : arg.read s.frame.regs with
    | none => rw [hread] at hnext; cases hnext
    | some v =>
      rw [hread] at hnext; dsimp only at hnext ⊢
      have hreadD : arg.read (drainState s pending w').frame.regs = some v := hread
      rw [hreadD]; dsimp only
      have ⟨huD, hup, huw⟩ := unwind_drain (proc := s.process) (pending := pending) (w' := w') hnext
      exact ⟨huD, hup, huw⟩
  | catchEnter slot target =>
    dsimp only [FullBeam.exec] at hnext ⊢
    unfold FullMachine.pushHandler at hnext ⊢
    simp only [TracedStep.next.injEq] at hnext
    obtain ⟨rfl, rfl⟩ := hnext
    exact ⟨rfl, rfl, rfl⟩
  | catchEnd slot =>
    dsimp only [FullBeam.exec] at hnext ⊢
    unfold FullMachine.catchEnd at hnext ⊢
    cases hc : s.frame.caught with
    | none =>
      rw [hc] at hnext
      simp only [show (drainState s pending w').frame.caught = none from hc]
      unfold FullMachine.popHandler at hnext ⊢
      cases hh : s.frame.handlers with
      | nil => rw [hh] at hnext; cases hnext
      | cons hd tl =>
        rw [hh] at hnext
        simp only [show (drainState s pending w').frame.handlers = hd :: tl from hh]
        by_cases hk : (hd.slot == slot && hd.kind == .catchHandler) = true
        · simp only [hk, ↓reduceIte, TracedStep.next.injEq] at hnext ⊢
          obtain ⟨rfl, rfl⟩ := hnext
          exact ⟨⟨rfl, by simp [drainState, FullMachine.State.advance, FullMachine.State.atPc]⟩, rfl, rfl⟩
        · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hnext
          cases hnext
    | some pair =>
      rcases pair with ⟨hd, exc⟩
      rw [hc] at hnext
      simp only [show (drainState s pending w').frame.caught = some (hd, exc) from hc]
      by_cases hk : (hd.slot == slot && hd.kind == .catchHandler) = true
      · simp only [hk, ↓reduceIte, TracedStep.next.injEq] at hnext ⊢
        obtain ⟨rfl, rfl⟩ := hnext
        exact ⟨⟨rfl, by simp [drainState, FullMachine.State.advance, FullMachine.State.atPc]⟩, rfl, rfl⟩
      · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hnext
        cases hnext
  | raise cls reason stacktrace =>
    dsimp only [FullBeam.exec] at hnext ⊢
    cases h1 : reason.read s.frame.regs with
    | none => rw [h1] at hnext; cases hnext
    | some rv =>
      cases h2 : stacktrace.read s.frame.regs with
      | none => rw [h1, h2] at hnext; cases hnext
      | some sv =>
        rw [h1, h2] at hnext; dsimp only at hnext
        have h1D : reason.read (drainState s pending w').frame.regs = some rv := h1
        have h2D : stacktrace.read (drainState s pending w').frame.regs = some sv := h2
        rw [h1D, h2D]; dsimp only
        exact unwind_drain (proc := s.process) (pending := pending) (w' := w') hnext
  | callLocal target args mode =>
    dsimp only [FullBeam.exec] at hnext ⊢
    cases hargs : args.mapM (FullBeam.Src.read s.frame.regs) with
    | none => rw [hargs] at hnext; cases hnext
    | some vs =>
      have hargsD : args.mapM (FullBeam.Src.read (drainState s pending w').frame.regs) = some vs := hargs
      rw [hargs] at hnext; rw [hargsD]; dsimp only at hnext ⊢
      unfold FullMachine.callLocal FullMachine.enterCall at hnext ⊢
      cases mode <;> simp only [FullMachine.State.charge, TracedStep.prepend, TracedStep.next.injEq] at hnext ⊢ <;>
        obtain ⟨rfl, rfl⟩ := hnext <;>
        exact ⟨⟨by simp only [show (drainState s pending w').process.reds = s.process.reds from rfl], rfl⟩, rfl, rfl⟩
  | callExt modAtom funAtom args mode =>
    dsimp only [FullBeam.exec] at hnext ⊢
    cases hargs : args.mapM (FullBeam.Src.read s.frame.regs) with
    | none => rw [hargs] at hnext; cases hnext
    | some vs =>
      have hargsD : args.mapM (FullBeam.Src.read (drainState s pending w').frame.regs) = some vs := hargs
      rw [hargs] at hnext; rw [hargsD]; dsimp only at hnext ⊢
      exact callExt_drain_of_bif hbif hnext
  | callFun funArg args mode =>
    dsimp only [FullBeam.exec] at hnext ⊢
    cases hfn : funArg.read s.frame.regs with
    | none => rw [hfn] at hnext; cases hnext
    | some fv =>
      cases hargs : args.mapM (FullBeam.Src.read s.frame.regs) with
      | none => rw [hfn, hargs] at hnext; cases hnext
      | some vs =>
        have hfnD : funArg.read (drainState s pending w').frame.regs = some fv := hfn
        have hargsD : args.mapM (FullBeam.Src.read (drainState s pending w').frame.regs) = some vs := hargs
        rw [hfn, hargs] at hnext; rw [hfnD, hargsD]; dsimp only at hnext ⊢
        exact callFun_drain_of_bif hbif hnext
  | apply modArg funArg args mode =>
    dsimp only [FullBeam.exec] at hnext ⊢
    cases hm : modArg.read s.frame.regs with
    | none => rw [hm] at hnext; cases hnext
    | some mv =>
      cases hfn : funArg.read s.frame.regs with
      | none => rw [hm, hfn] at hnext; cases hnext
      | some fv =>
        cases hargs : args.mapM (FullBeam.Src.read s.frame.regs) with
        | none => rw [hm, hfn, hargs] at hnext; cases hnext
        | some vs =>
          have hmD : modArg.read (drainState s pending w').frame.regs = some mv := hm
          have hfnD : funArg.read (drainState s pending w').frame.regs = some fv := hfn
          have hargsD : args.mapM (FullBeam.Src.read (drainState s pending w').frame.regs) = some vs := hargs
          rw [hm, hfn, hargs] at hnext; rw [hmD, hfnD, hargsD]; dsimp only at hnext ⊢
          exact apply_drain_of_bif hbif hnext
  | redsCheck cost =>
    dsimp only [FullBeam.exec] at hnext ⊢
    simp only [FullMachine.State.charge, TracedStep.next.injEq] at hnext ⊢
    obtain ⟨rfl, rfl⟩ := hnext
    exact ⟨⟨by simp only [show (drainState s pending w').process.reds = s.process.reds from rfl], rfl⟩, rfl, rfl⟩
  | ret arg =>
    dsimp only [FullBeam.exec] at hnext ⊢
    cases hread : arg.read s.frame.regs with
    | none => rw [hread] at hnext; cases hnext
    | some v =>
      rw [hread] at hnext; dsimp only at hnext ⊢
      have hreadD : arg.read (drainState s pending w').frame.regs = some v := hread
      rw [hreadD]; dsimp only
      unfold FullMachine.returnValue FullMachine.returnValues at hnext ⊢
      cases hs : s.stack with
      | nil => rw [hs] at hnext; cases hnext
      | cons c rs =>
        rw [hs] at hnext
        simp only [show (drainState s pending w').stack = c :: rs from hs]
        dsimp only at hnext ⊢
        cases hw : c.frame.regs.writeMany (c.workerDsts.getD [c.dst]) [v] with
        | none => rw [hw] at hnext; cases hnext
        | some regs =>
          rw [hw] at hnext
          simp only [TracedStep.next.injEq] at hnext ⊢
          obtain ⟨rfl, rfl⟩ := hnext
          exact ⟨by simp [hw, drainState], rfl, rfl⟩

/-- **`LiftGuard.sourceStep` commutes identically with `drainState` on all non-receive, non-NIF
instructions** (both `.reference` and `.extended` programs), unifying `fullBeam_exec_drain_of_bif`,
`liftGuard_pure_source_drain`, `liftGuard_guard_select_drain`, and `callFun_drain_of_bif`. -/
theorem liftGuard_sourceStep_drain_of_bif
    {runtime : Runtime World} {p : LiftGuard.SourceProgram}
    {s s' : FullMachine.State World} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hstep : match p with
      | .reference code =>
        ∃ ins, (code.code s.currentModule)[s.frame.point.pc]? = some ins ∧
          (match ins with
            | .waitTimeout _ _ | .wait _ | .nifStart _ _ _ => False
            | _ => True) ∧
          (match ins with
            | .exec op args _ _ =>
              ∀ vs,
                match op.eval runtime s.currentModule s.process vs with
                | .values defs proc tr =>
                  op.eval runtime s.currentModule (drainState s pending w').process vs =
                    .values defs { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending } tr ∧
                  proc.pid = s.process.pid ∧ proc.world = s.process.world
                | .failed exc proc tr =>
                  op.eval runtime s.currentModule (drainState s pending w').process vs =
                    .failed exc { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending } tr ∧
                  proc.pid = s.process.pid ∧ proc.world = s.process.world
                | .malformed => True
            | _ => True) ∧
          (∀ (s1 : FullMachine.State World) (m f : Nat) (xs : List FullVal)
            (out : Spec.BifOutcome) (proc : Process World) (tr : Trace),
            s1.currentModule = s.currentModule →
            s1.process.pid = s.process.pid →
            s1.process.world = s.process.world →
            s1.process.mailbox = s.process.mailbox →
            code.exports m f xs.length = .builtin →
            runtime.callBif s1.process s1.currentModule m f xs = (out, proc, tr) →
            runtime.callBif (drainState s1 pending w').process s1.currentModule m f xs =
              (out, { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending }, tr) ∧
            proc.pid = s1.process.pid ∧ proc.world = s1.process.world)
      | .extended tables code =>
        ∃ si, (code s.currentModule)[s.frame.point.pc]? = some si ∧
          (match si with
            | .reference ins =>
              (match ins with
                | .waitTimeout _ _ | .wait _ | .nifStart _ _ _ => False
                | _ => True) ∧
              (match ins with
                | .exec op args _ _ =>
                  ∀ vs,
                    match op.eval runtime s.currentModule s.process vs with
                    | .values defs proc tr =>
                      op.eval runtime s.currentModule (drainState s pending w').process vs =
                        .values defs { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending } tr ∧
                      proc.pid = s.process.pid ∧ proc.world = s.process.world
                    | .failed exc proc tr =>
                      op.eval runtime s.currentModule (drainState s pending w').process vs =
                        .failed exc { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending } tr ∧
                      proc.pid = s.process.pid ∧ proc.world = s.process.world
                    | .malformed => True
                | _ => True) ∧
              (∀ (s1 : FullMachine.State World) (m f : Nat) (xs : List FullVal)
                (out : Spec.BifOutcome) (proc : Process World) (tr : Trace),
                s1.currentModule = s.currentModule →
                s1.process.pid = s.process.pid →
                s1.process.world = s.process.world →
                s1.process.mailbox = s.process.mailbox →
                tables.exports m f xs.length = .builtin →
                runtime.callBif s1.process s1.currentModule m f xs = (out, proc, tr) →
                runtime.callBif (drainState s1 pending w').process s1.currentModule m f xs =
                  (out, { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending }, tr) ∧
                proc.pid = s1.process.pid ∧ proc.world = s1.process.world)
            | .tailClosure _ _ =>
              ∀ (s1 : FullMachine.State World) (m f : Nat) (xs : List FullVal)
                (out : Spec.BifOutcome) (proc : Process World) (tr : Trace),
                s1.currentModule = s.currentModule →
                s1.process.pid = s.process.pid →
                s1.process.world = s.process.world →
                s1.process.mailbox = s.process.mailbox →
                tables.exports m f xs.length = .builtin →
                runtime.callBif s1.process s1.currentModule m f xs = (out, proc, tr) →
                runtime.callBif (drainState s1 pending w').process s1.currentModule m f xs =
                  (out, { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending }, tr) ∧
                proc.pid = s1.process.pid ∧ proc.world = s1.process.world
            | .guard _ | .select _ | .data _ | .raise _ | .trim _ => True
            | .missingClosure => False))
    (hnext : LiftGuard.sourceStep runtime p s = .next ev s') :
    LiftGuard.sourceStep runtime p (drainState s pending w') =
      .next ev (drainState s' pending w') ∧
    s'.process.pid = s.process.pid ∧
    s'.process.world = s.process.world := by
  cases p with
  | reference code =>
    obtain ⟨ins, hfetch, hnr, heval, hbif⟩ := hstep
    have hfetchD : (code.code (drainState s pending w').currentModule)[
        (drainState s pending w').frame.point.pc]? = some ins := hfetch
    dsimp only [LiftGuard.sourceStep, FullBeam.step] at hnext ⊢
    rw [hfetch] at hnext
    rw [hfetchD]
    exact fullBeam_exec_drain_of_bif hnr
      (by cases ins <;> exact heval) hbif hnext
  | extended tables code =>
    obtain ⟨si, hfetch, hsi⟩ := hstep
    have hfetchD : (code (drainState s pending w').currentModule)[
        (drainState s pending w').frame.point.pc]? = some si := hfetch
    cases si with
    | reference ins =>
      obtain ⟨hnr, heval, hbif⟩ := hsi
      dsimp only [LiftGuard.sourceStep] at hnext ⊢
      rw [hfetch] at hnext
      rw [hfetchD]
      exact fullBeam_exec_drain_of_bif hnr
        (by cases ins <;> exact heval) hbif hnext
    | guard _ =>
      exact liftGuard_guard_select_drain (by rw [hfetch]; trivial) hnext
    | select _ =>
      exact liftGuard_guard_select_drain (by rw [hfetch]; trivial) hnext
    | data _ =>
      exact liftGuard_pure_source_drain (by rw [hfetch]; trivial) hnext
    | raise _ =>
      exact liftGuard_pure_source_drain (by rw [hfetch]; trivial) hnext
    | trim _ =>
      exact liftGuard_pure_source_drain (by rw [hfetch]; trivial) hnext
    | tailClosure fn args =>
      dsimp only [LiftGuard.sourceStep] at hnext ⊢
      rw [hfetch] at hnext
      rw [hfetchD]
      change FullBeam.exec runtime tables s
        (.callFun fn args (if s.frame.handlers.isEmpty then .tail else .keep 0)) = .next ev s' at hnext
      change FullBeam.exec runtime tables (drainState s pending w')
        (.callFun fn args (if s.frame.handlers.isEmpty then .tail else .keep 0)) =
        .next ev (drainState s' pending w') ∧ _
      exact fullBeam_exec_drain_of_bif trivial trivial hsi hnext
    | missingClosure => exact hsi.elim

/-- **Unified 4-case `RelR` drain preservation** by structural induction on `hrel`:
automatically discharges `pre`, nested `post` chains, `stop`, and `erased` into
`t.process.pid = s.process.pid`, `t.process.world = s.process.world`, and
`∃ r', RelR rc r' (drainState t pending w') (drainState s pending w')`. -/
theorem relR_drain_of_commute
    {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {rc : LiftResumable.ResumableCoverage core runtime folded lifted}
    {pending : List (Bool × FullVal)} {w' : World}
    (htgtComm : ∀ x y ev, LiftSsaExt.step runtime lifted x = .next ev y →
      LiftSsaExt.step runtime lifted (drainState x pending w') =
        .next ev (drainState y pending w') ∧
      y.process.pid = x.process.pid ∧
      y.process.world = x.process.world)
    (hsrcComm : ∀ x y ev, LiftGuard.sourceStep runtime folded x = .next ev y →
      LiftGuard.sourceStep runtime folded (drainState x pending w') =
        .next ev (drainState y pending w') ∧
      y.process.pid = x.process.pid ∧
      y.process.world = x.process.world)
    (hpairD : ∀ {a b}, LiftResumable.Pair rc a b →
      LiftResumable.Pair rc (drainState a pending w') (drainState b pending w') ∧
      b.process.pid = a.process.pid ∧
      b.process.world = a.process.world)
    (hdet : ∀ {t0 n k0 pre0 tk0},
      Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted)
        (drainState t0 pending w') k0 pre0 tk0 →
      k0 ≤ n →
      ∃ tk, Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted) t0 k0 pre0 tk)
    (hstopD : ∀ {s t atEnd setup r},
      (∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s') →
      Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted)
        (drainState t pending w') r setup (drainState atEnd pending w') →
      eraseInternalEvents setup = [] →
      LiftResumable.StopMatch rc
        (LiftGuard.sourceStep runtime folded s)
        (LiftSsaExt.step runtime lifted atEnd) →
      (∀ events s', LiftGuard.sourceStep runtime folded (drainState s pending w') ≠ .next events s') ∧
      LiftResumable.StopMatch rc
        (LiftGuard.sourceStep runtime folded (drainState s pending w'))
        (LiftSsaExt.step runtime lifted (drainState atEnd pending w')) ∧
      atEnd.process.pid = s.process.pid ∧
      atEnd.process.world = s.process.world)
    (hrankD : ∀ {a b},
      LiftReverse.sourceRank folded b < LiftReverse.sourceRank folded a →
      LiftReverse.sourceRank folded (drainState b pending w') <
        LiftReverse.sourceRank folded (drainState a pending w'))
    {r : Nat} {t s : FullMachine.State World}
    (hrel : LiftResumable.RelR rc r t s) :
    t.process.pid = s.process.pid ∧
    t.process.world = s.process.world ∧
    ∃ r', LiftResumable.RelR rc r' (drainState t pending w') (drainState s pending w') := by
  induction hrel with
  | @pre s0 t0 s' t' t events raw pre n j k pair0 pair' span hk pref =>
    obtain ⟨p0D, hpid0, hworld0⟩ := hpairD pair0
    obtain ⟨p'D, _, _⟩ := hpairD pair'
    obtain ⟨hsrcD, _, _⟩ := hsrcComm s0 s' events span.sourceStep
    obtain ⟨hpid, hworld, hR⟩ := relR_pre_drain_of_commute p0D p'D span hk pref hsrcD htgtComm
      (fun hkn hseg => hdet hseg hkn) hpid0 hworld0
    exact ⟨hpid, hworld, j - k, hR⟩
  | @post s0 t0 s' t' t events raw pre n j k r0 span hjk hk pref tail ih =>
    obtain ⟨ihPid, ihWorld, r0', tailD⟩ := ih
    obtain ⟨hsrcD, hsrcPid, hsrcWorld⟩ := hsrcComm s0 s' events span.sourceStep
    obtain ⟨_, hsegPid, hsegWorld⟩ := segment_drain_of_commute span.segment htgtComm
    have ht0p : t0.process.pid = s0.process.pid := by rw [← hsegPid, ihPid, hsrcPid]
    have ht0w : t0.process.world = s0.process.world := by rw [← hsegWorld, ihWorld, hsrcWorld]
    obtain ⟨hpid, hworld, hR⟩ := relR_post_drain_of_commute span hjk hk pref tailD hsrcD htgtComm
      (fun hkn hseg => hdet hseg hkn) ht0p ht0w hsrcPid hsrcWorld
    exact ⟨hpid, hworld, n - k + r0', hR⟩
  | @stop s t atEnd setup r noNext prelude quiet hmatch =>
    obtain ⟨preludeD, _, _⟩ := segment_drain_of_commute prelude htgtComm
    obtain ⟨noNextD, matchD, hpidEnd, hworldEnd⟩ := hstopD noNext preludeD quiet hmatch
    obtain ⟨hpid, hworld, hR⟩ := relR_stop_drain_of_commute prelude quiet noNextD htgtComm
      matchD hpidEnd hworldEnd
    exact ⟨hpid, hworld, r, hR⟩
  | @erased s s' t events pair hsrc hq pair' hrank =>
    obtain ⟨pD, hpid, hworld⟩ := hpairD pair
    obtain ⟨p'D, _, _⟩ := hpairD pair'
    obtain ⟨hsrcD, _, _⟩ := hsrcComm s s' events hsrc
    exact ⟨hpid, hworld, 0, .erased pD hsrcD hq p'D (hrankD hrank)⟩

/-- **Unified `hcsMid` predicate discharge from `relR_drain_of_commute`**:
proves `canSyncOfSyncWeak` directly at any state `t` where `pid`/`world` match and `RelR`
commutes with `drainState` (zero duplication across the 4 `RelR` constructors). -/
theorem canSyncOfSyncWeak_of_drain_commute
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {start booted landed t : FullMachine.State World}
    {waiting : FullMachine.State World → FullMachine.State World → Prop}
    {prefixEvents : Trace}
    (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted)
      booted prefixEvents landed)
    (quiet : eraseInternalEvents prefixEvents = [])
    (covered : JoinedCoveredSync runtime commutes drainPrefix core folded lifted start landed
      (fun a b => LiftMixed.StatesAgree core lifted a b ∨ waiting a b))
    (hagree : ∀ {s}, (resumableSyncOf prefixSteps quiet covered).simulation.related t s →
      t.process.pid = s.process.pid ∧ t.process.world = s.process.world)
    (hcomm : ∀ {s pending w'},
      (resumableSyncOf prefixSteps quiet covered).simulation.related t s →
      SyncStep runtime s.process.pid commutes drainPrefix s.process.world pending w' →
      (∀ x y ev, LiftSsaExt.step runtime lifted x = .next ev y →
        LiftSsaExt.step runtime lifted (drainState x pending w') =
          .next ev (drainState y pending w') ∧
        y.process.pid = x.process.pid ∧
        y.process.world = x.process.world) ∧
      (∀ x y ev, LiftGuard.sourceStep runtime folded x = .next ev y →
        LiftGuard.sourceStep runtime folded (drainState x pending w') =
          .next ev (drainState y pending w') ∧
        y.process.pid = x.process.pid ∧
        y.process.world = x.process.world) ∧
      (∀ {a b}, LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered) a b →
        LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered)
          (drainState a pending w') (drainState b pending w') ∧
        b.process.pid = a.process.pid ∧
        b.process.world = a.process.world) ∧
      (∀ {t0 n k0 pre0 tk0},
        Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted)
          (drainState t0 pending w') k0 pre0 tk0 →
        k0 ≤ n →
        ∃ tk, Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted) t0 k0 pre0 tk) ∧
      (∀ {s0 t0 atEnd setup r},
        (∀ events s', LiftGuard.sourceStep runtime folded s0 ≠ .next events s') →
        Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted)
          (drainState t0 pending w') r setup (drainState atEnd pending w') →
        eraseInternalEvents setup = [] →
        LiftResumable.StopMatch (resumableSyncOf prefixSteps quiet covered)
          (LiftGuard.sourceStep runtime folded s0)
          (LiftSsaExt.step runtime lifted atEnd) →
        (∀ events s', LiftGuard.sourceStep runtime folded (drainState s0 pending w') ≠ .next events s') ∧
        LiftResumable.StopMatch (resumableSyncOf prefixSteps quiet covered)
          (LiftGuard.sourceStep runtime folded (drainState s0 pending w'))
          (LiftSsaExt.step runtime lifted (drainState atEnd pending w')) ∧
        atEnd.process.pid = s0.process.pid ∧
        atEnd.process.world = s0.process.world) ∧
      (∀ {a b},
        LiftReverse.sourceRank folded b < LiftReverse.sourceRank folded a →
        LiftReverse.sourceRank folded (drainState b pending w') <
          LiftReverse.sourceRank folded (drainState a pending w'))) :
    canSyncOfSyncWeak prefixSteps quiet covered t := by
  intro s hrel
  obtain ⟨hp, hw⟩ := hagree hrel
  obtain ⟨r, hr⟩ := hrel
  refine ⟨hp, hw, fun pending w' hsync => ?_⟩
  obtain ⟨htgt, hsrc, hpair, hdet, hstop, hrank⟩ := hcomm ⟨r, hr⟩ hsync
  exact (relR_drain_of_commute htgt hsrc hpair hdet hstop hrank hr).2.2

/-- **Concrete `resumableSyncOf` closure of `canSyncOfSyncWeak`**:
wires `pair_resumableSyncOf_drain` directly into `relR_drain_of_commute` and
`canSyncOfSyncWeak_of_drain_commute`, eliminating the abstract `hpairD` premise whenever
boundary `Pair`s along the active `RelR` are outside `WaitPair` and the boot pair. -/
theorem canSyncOfSyncWeak_of_resumableSyncOf_commute
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {start booted landed t : FullMachine.State World}
    {prefixEvents : Trace}
    (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted)
      booted prefixEvents landed)
    (quiet : eraseInternalEvents prefixEvents = [])
    (covered : JoinedCoveredSync runtime commutes drainPrefix core folded lifted start landed
      (fun a b => LiftMixed.StatesAgree core lifted a b ∨
        LiftReceiveWait.WaitPair runtime folded lifted core a b))
    (hagree : ∀ {s}, (resumableSyncOf prefixSteps quiet covered).simulation.related t s →
      t.process.pid = s.process.pid ∧ t.process.world = s.process.world)
    (hcomm : ∀ {s pending w'},
      (resumableSyncOf prefixSteps quiet covered).simulation.related t s →
      SyncStep runtime s.process.pid commutes drainPrefix s.process.world pending w' →
      (∀ x y ev, LiftSsaExt.step runtime lifted x = .next ev y →
        LiftSsaExt.step runtime lifted (drainState x pending w') =
          .next ev (drainState y pending w') ∧
        y.process.pid = x.process.pid ∧
        y.process.world = x.process.world) ∧
      (∀ x y ev, LiftGuard.sourceStep runtime folded x = .next ev y →
        LiftGuard.sourceStep runtime folded (drainState x pending w') =
          .next ev (drainState y pending w') ∧
        y.process.pid = x.process.pid ∧
        y.process.world = x.process.world) ∧
      (∀ {a b}, LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered) a b →
        ¬ LiftReceiveWait.WaitPair runtime folded lifted core a b ∧
        ¬ (a = start ∧ b = booted) ∧
        a.process.pid = s.process.pid ∧
        a.process.world = s.process.world) ∧
      (∀ {t0 n k0 pre0 tk0},
        Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted)
          (drainState t0 pending w') k0 pre0 tk0 →
        k0 ≤ n →
        ∃ tk, Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted) t0 k0 pre0 tk) ∧
      (∀ {s0 t0 atEnd setup r},
        (∀ events s', LiftGuard.sourceStep runtime folded s0 ≠ .next events s') →
        Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted)
          (drainState t0 pending w') r setup (drainState atEnd pending w') →
        eraseInternalEvents setup = [] →
        LiftResumable.StopMatch (resumableSyncOf prefixSteps quiet covered)
          (LiftGuard.sourceStep runtime folded s0)
          (LiftSsaExt.step runtime lifted atEnd) →
        (∀ events s', LiftGuard.sourceStep runtime folded (drainState s0 pending w') ≠ .next events s') ∧
        LiftResumable.StopMatch (resumableSyncOf prefixSteps quiet covered)
          (LiftGuard.sourceStep runtime folded (drainState s0 pending w'))
          (LiftSsaExt.step runtime lifted (drainState atEnd pending w')) ∧
        atEnd.process.pid = s0.process.pid ∧
        atEnd.process.world = s0.process.world) ∧
      (∀ {a b},
        LiftReverse.sourceRank folded b < LiftReverse.sourceRank folded a →
        LiftReverse.sourceRank folded (drainState b pending w') <
          LiftReverse.sourceRank folded (drainState a pending w'))) :
    canSyncOfSyncWeak prefixSteps quiet covered t := by
  refine canSyncOfSyncWeak_of_drain_commute prefixSteps quiet covered hagree ?_
  intro s pending w' hrel hsync
  obtain ⟨htgt, hsrc, hpinfo, hdet, hstop, hrank⟩ := hcomm hrel hsync
  refine ⟨htgt, hsrc, ?_, hdet, hstop, hrank⟩
  intro a b hp
  obtain ⟨hnw, hnb, hap, haw⟩ := hpinfo hp
  obtain ⟨hbp, hbw, hpd⟩ := pair_resumableSyncOf_drain prefixSteps quiet covered hp hnw hnb
  have hsyncA : SyncStep runtime a.process.pid commutes drainPrefix a.process.world pending w' := by
    rwa [hap, haw]
  exact ⟨hpd pending w' hsyncA, hbp, hbw⟩

/-- `LiftReverse.sourceRank` depends only on `currentModule` and `frame.point.pc`, so it is
definitionally invariant under `drainState` (discharging `hrankD` in `relR_drain_of_commute`
and `canSyncOfSyncWeak_of_resumableSyncOf_commute`). -/
@[simp] theorem sourceRank_drainState
    (source : LiftGuard.SourceProgram) (s : FullMachine.State World)
    (pending : List (Bool × FullVal)) (w' : World) :
    LiftReverse.sourceRank source (drainState s pending w') =
      LiftReverse.sourceRank source s := rfl

/-- Discharges `hdet` in `span_drain_of_commute` / `relR_drain_of_commute` automatically from
`segD : Segment step (drainState t0 pending w') n raw (drainState t' pending w')`:
any prefix `k0 ≤ n` of `drainState t0` has the exact same trace as the matching prefix of `t0`! -/
theorem hdet_of_commute_segment
    {S : Type} {step : Opt.FullPassSound.StepFn S}
    {a b : S} {n : Nat} {raw : Trace}
    (seg : Opt.FullPassSound.Segment step a n raw b)
    (f : S → S)
    (hstep : ∀ x y ev, step x = .next ev y → step (f x) = .next ev (f y)) :
    ∀ {k0 : Nat} {pre0 : Trace} {tk0 : S}, k0 ≤ n →
      Opt.FullPassSound.Segment step (f a) k0 pre0 tk0 →
      ∃ tk, Opt.FullPassSound.Segment step a k0 pre0 tk := by
  induction seg with
  | nil s =>
    intro k0 pre0 tk0 hk segk
    have hk0 : k0 = 0 := by omega
    subst hk0
    cases segk
    exact ⟨s, .nil s⟩
  | @cons x hd y z m tl h1 rest ih =>
    intro k0 pre0 tk0 hk segk
    cases segk with
    | nil _ => exact ⟨x, .nil x⟩
    | @cons _ hd' y' _ k' tl' h1' rest' =>
      have hf1 := hstep x y hd h1
      rw [hf1] at h1'
      cases h1'
      obtain ⟨tk, htk⟩ := ih (by omega) rest'
      exact ⟨tk, .cons h1 htk⟩

/-- **Minimal `RelR` drain preservation** with BOTH `hdet` (via `hdet_of_commute_segment`) and
`hrankD` (via `sourceRank_drainState`) discharged internally. -/
theorem relR_drain_of_commute_closed
    {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {rc : LiftResumable.ResumableCoverage core runtime folded lifted}
    {pending : List (Bool × FullVal)} {w' : World}
    (htgtComm : ∀ x y ev, LiftSsaExt.step runtime lifted x = .next ev y →
      LiftSsaExt.step runtime lifted (drainState x pending w') =
        .next ev (drainState y pending w') ∧
      y.process.pid = x.process.pid ∧
      y.process.world = x.process.world)
    (hsrcComm : ∀ x y ev, LiftGuard.sourceStep runtime folded x = .next ev y →
      LiftGuard.sourceStep runtime folded (drainState x pending w') =
        .next ev (drainState y pending w') ∧
      y.process.pid = x.process.pid ∧
      y.process.world = x.process.world)
    (hpairD : ∀ {a b}, LiftResumable.Pair rc a b →
      LiftResumable.Pair rc (drainState a pending w') (drainState b pending w') ∧
      b.process.pid = a.process.pid ∧
      b.process.world = a.process.world)
    (hstopD : ∀ {s t atEnd setup r},
      (∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s') →
      Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted)
        (drainState t pending w') r setup (drainState atEnd pending w') →
      eraseInternalEvents setup = [] →
      LiftResumable.StopMatch rc
        (LiftGuard.sourceStep runtime folded s)
        (LiftSsaExt.step runtime lifted atEnd) →
      (∀ events s', LiftGuard.sourceStep runtime folded (drainState s pending w') ≠ .next events s') ∧
      LiftResumable.StopMatch rc
        (LiftGuard.sourceStep runtime folded (drainState s pending w'))
        (LiftSsaExt.step runtime lifted (drainState atEnd pending w')) ∧
      atEnd.process.pid = s.process.pid ∧
      atEnd.process.world = s.process.world)
    {r : Nat} {t s : FullMachine.State World}
    (hrel : LiftResumable.RelR rc r t s) :
    t.process.pid = s.process.pid ∧
    t.process.world = s.process.world ∧
    ∃ r', LiftResumable.RelR rc r' (drainState t pending w') (drainState s pending w') := by
  induction hrel with
  | @pre s0 t0 s' t' t events raw pre n j k pair0 pair' span hk pref =>
    obtain ⟨p0D, hpid0, hworld0⟩ := hpairD pair0
    obtain ⟨p'D, _, _⟩ := hpairD pair'
    obtain ⟨hsrcD, _, _⟩ := hsrcComm s0 s' events span.sourceStep
    obtain ⟨hpid, hworld, hR⟩ := relR_pre_drain_of_commute p0D p'D span hk pref hsrcD htgtComm
      (hdet_of_commute_segment span.segment (fun x => drainState x pending w')
        (fun x y ev h => (htgtComm x y ev h).1))
      hpid0 hworld0
    exact ⟨hpid, hworld, j - k, hR⟩
  | @post s0 t0 s' t' t events raw pre n j k r0 span hjk hk pref tail ih =>
    obtain ⟨ihPid, ihWorld, r0', tailD⟩ := ih
    obtain ⟨hsrcD, hsrcPid, hsrcWorld⟩ := hsrcComm s0 s' events span.sourceStep
    obtain ⟨_, hsegPid, hsegWorld⟩ := segment_drain_of_commute span.segment htgtComm
    have ht0p : t0.process.pid = s0.process.pid := by rw [← hsegPid, ihPid, hsrcPid]
    have ht0w : t0.process.world = s0.process.world := by rw [← hsegWorld, ihWorld, hsrcWorld]
    obtain ⟨hpid, hworld, hR⟩ := relR_post_drain_of_commute span hjk hk pref tailD hsrcD htgtComm
      (hdet_of_commute_segment span.segment (fun x => drainState x pending w')
        (fun x y ev h => (htgtComm x y ev h).1))
      ht0p ht0w hsrcPid hsrcWorld
    exact ⟨hpid, hworld, n - k + r0', hR⟩
  | @stop s t atEnd setup r noNext prelude quiet hmatch =>
    obtain ⟨preludeD, _, _⟩ := segment_drain_of_commute prelude htgtComm
    obtain ⟨noNextD, matchD, hpidEnd, hworldEnd⟩ := hstopD noNext preludeD quiet hmatch
    obtain ⟨hpid, hworld, hR⟩ := relR_stop_drain_of_commute prelude quiet noNextD htgtComm
      matchD hpidEnd hworldEnd
    exact ⟨hpid, hworld, r, hR⟩
  | @erased s s' t events pair hsrc hq pair' hrank =>
    obtain ⟨pD, hpid, hworld⟩ := hpairD pair
    obtain ⟨p'D, _, _⟩ := hpairD pair'
    obtain ⟨hsrcD, _, _⟩ := hsrcComm s s' events hsrc
    exact ⟨hpid, hworld, 0, .erased pD hsrcD hq p'D
      (by simpa only [sourceRank_drainState] using hrank)⟩

/-- **`NativeRefinesCut` with `hdiv` completely eliminated** (plugging
`hdiv_of_followedCut_run_unconditional` directly into `nativeRefinesCut_source_of_closed_low`):
zero `hnoSilent`, zero `hlowFirst`, zero `hflushOuter`, zero `hflushOwe`, zero `MachEvStep`
determinism assumption. Only `mid` (concrete `hcsMid` instance on `joinedCoveredSync_of_entry`)
remains before wiring `CutStmt.lean:206`. -/
theorem nativeRefinesCut_source_closed_hdiv
    {isa : Spec.Mach.LTS} {reds : RedsBackend isa.St}
    {model : NativeModel isa.St World} {obj : Image}
    {i : MachEvInst} {guard : MachEv.State World → Prop}
    (prod : Production) (raw : List (Slice Std.U8)) (target : Target)
    (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img : Image)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (run : CutStmtSync.CertifiedRunCutSync prod raw target witness st img)
    (selected : Point → Bool) (source : LiftGuard.SourceProgram)
    {lifted : LiftSsaExt.Program} {input lowered : FullSsa.Program}
    (linked : LiftSsaExt.program st.core (linkExternal model.link) (some st.funIndex) = some lifted)
    (inLinks : Opt.Extracted.CoreToFullSsa.programExt st.core (linkExternal model.link)
      (some st.funIndex) = some input)
    (hopt : st.optimized = st.core)
    (lowLinks : Opt.Extracted.CoreToFullSsa.programExt (loweredProgram st.optimized st.low)
      (linkExternal model.link) (some st.funIndex) = some lowered)
    (call : Opt.FullPassSound.ExportedCall) (process : Process World) (s t : Point)
    (valid : call.ValidFor input)
    (runtimeLinked : input.RuntimeLinked model.runtime)
    (hs : call.entry input = some s) (ht : call.entry lowered = some t)
    {P : RouteB.Checker.CutWhole.WProg World}
    (harch : P.arch = i.arch) (hprogP : P.prog = i.prog) (htbl : P.tbl = i.tbl World)
    (hruntime : P.runtime = model.runtime) (hcode : P.code = lowered)
    (hf0Adm : P.prog.f0Adm = CutStmtSync.commutesOf model.link.names)
    {native : EventState isa.St World} {s0 : MachEv.State World}
    (srcStart : FullMachine.State World)
    (outer : FirstHopI isa reds model obj i guard)
    (howedNil : ∀ {t' m owed}, outer.related t' m owed → owed = [])
    (rel0 : outer.related native s0 [])
    (hguard : ∀ {n tr s'}, RelSeg (MachEvStep i.arch i.abi i.prog (i.tbl World) model.runtime) s0 n tr s' → guard s')
    (F : ∀ τ : Traj (RouteB.Checker.CutWholeRuns.edgeW P i.abi) s0,
      RouteB.Checker.FollowCut.FollowedCut P i.abi drainPrefix
        (FullMachine.State.initial t process call.args) τ)
    (mf : ∀ τ, RouteB.Checker.MacroFactsCut.MacroFactsCut (F τ))
    (rf : RunFactsRel
      (MachEvStep i.arch i.abi i.prog (i.tbl World) model.runtime)
      (Ends i.arch i.abi i.prog (i.tbl World))
      (lowCut model.runtime (CutStmtSync.commutesOf model.link.names) drainPrefix lowered)
      (fun x last final => CutCompose.low model.runtime lowered x = .done last final)
      (fun x => CutCompose.low model.runtime lowered x = .stuck)
      guard (MidStop i.arch i.abi i.prog (i.tbl World)) s0
      (FullMachine.State.initial t process call.args))
    (hprog : ∀ trace reached, EventPath (stripEdge (NativeEdge isa reds model obj)) native trace reached →
      (∃ events next, stripEdge (NativeEdge isa reds model obj) reached events next) ∨
        (∃ last final, EventFinal model.abi.strip reached last final) ∨
        model.abi.strip.failStopAt reached.cpu ∨
        ∃ e, model.abi.strip.envEndAt reached.cpu reached.world e)
    (safeLow : SafeFromCut
      (addSyncEdge model.runtime (CutStmtSync.commutesOf model.link.names) drainPrefix
        (resumeStep (FullSsa.step model.runtime input)))
      (FullSsa.step model.runtime input) (FullMachine.State.initial s process call.args))
    {canSyncLifted canSyncFolded canSyncSrc : FullMachine.State World → Prop}
    (hcsFold : ∀ {u v},
      (Classical.choice (LiftTailSource.folded_resumableHop_sync
        (commutes := CutStmtSync.commutesOf model.link.names) (drainPrefix := drainPrefix)
        model.runtime selected source srcStart)).hop.sim.related u v →
      canSyncFolded u → canSyncSrc v)
    (hcsProj : ∀ {u v},
      (Classical.choice (LiftProjectStep.projectHopSync
        (commutes := CutStmtSync.commutesOf model.link.names) (drainPrefix := drainPrefix)
        model.runtime linked inLinks s process call.args)).hop.sim.related u v →
      AtSyncChain input u.currentModule u.frame.point.pc → canSyncLifted v)
    (mid : ResumableHopSyncAt model.runtime (CutStmtSync.commutesOf model.link.names) drainPrefix
      canSyncLifted canSyncFolded
      (LiftSsaExt.step model.runtime lifted)
      (LiftGuard.sourceStep model.runtime (LiftIndirect.foldClosureTails selected source))
      (FullMachine.State.initial s process call.args) srcStart)
    (safe : SafeFromCut (sourceStepCutResumed model.runtime model.link.names drainPrefix source)
      (LiftGuard.sourceStep model.runtime source) srcStart) :
    NativeRefinesCut
      (stripEdge (NativeEdge isa reds model obj))
      model.abi.strip
      native
      (sourceStepCutResumed model.runtime model.link.names drainPrefix source)
      (sourceDoneCut model.runtime source)
      (fun x tr x' => stripStep (LiftGuard.sourceStep model.runtime source) x = .blocked tr x')
      srcStart := by
  have hdiv := hdiv_of_followedCut_run_unconditional harch hprogP htbl hruntime
    outer howedNil rel0 hguard F mf
  refine nativeRefinesCut_source_of_closed_low prod raw target witness st img drainPrefix
    run selected source linked inLinks hopt lowLinks call process s t valid runtimeLinked hs ht
    srcStart outer rel0 rf hprog ?_ safeLow hcsFold hcsProj mid safe
  simpa only [hcode, hf0Adm] using hdiv

/-- Transfer `LiftResumable.StopMatch` across `drainState` for any `resumableSyncOf` coverage
when `.stuck`, `.done`, and `.blocked` endpoints are preserved under `drainState`. -/
theorem stopMatch_drain_of_commute
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {start booted landed s atEnd : FullMachine.State World}
    {prefixEvents : Trace}
    (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted)
      booted prefixEvents landed)
    (quiet : eraseInternalEvents prefixEvents = [])
    (covered : JoinedCoveredSync runtime commutes drainPrefix core folded lifted start landed
      (fun a b => LiftMixed.StatesAgree core lifted a b ∨
        LiftReceiveWait.WaitPair runtime folded lifted core a b))
    {pending : List (Bool × FullVal)} {w' : World}
    (hmatch : LiftResumable.StopMatch (resumableSyncOf prefixSteps quiet covered)
      (LiftGuard.sourceStep runtime folded s)
      (LiftSsaExt.step runtime lifted atEnd))
    (hstuckS : LiftGuard.sourceStep runtime folded s = .stuck →
      LiftGuard.sourceStep runtime folded (drainState s pending w') = .stuck)
    (hstuckT : LiftSsaExt.step runtime lifted atEnd = .stuck →
      LiftSsaExt.step runtime lifted (drainState atEnd pending w') = .stuck)
    (hdoneS : ∀ ev f, LiftGuard.sourceStep runtime folded s = .done ev f →
      LiftGuard.sourceStep runtime folded (drainState s pending w') = .done ev f)
    (hdoneT : ∀ ev f, LiftSsaExt.step runtime lifted atEnd = .done ev f →
      LiftSsaExt.step runtime lifted (drainState atEnd pending w') = .done ev f)
    (hblockS : ∀ ev sw, LiftGuard.sourceStep runtime folded s = .blocked ev sw →
      LiftGuard.sourceStep runtime folded (drainState s pending w') =
        .blocked ev (drainState sw pending w'))
    (hblockT : ∀ ev res, LiftSsaExt.step runtime lifted atEnd = .blocked ev res →
      LiftSsaExt.step runtime lifted (drainState atEnd pending w') =
        .blocked ev (drainState res pending w'))
    (hblockPair : ∀ {sw res},
      LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered) sw res →
      ¬ LiftReceiveWait.WaitPair runtime folded lifted core sw res ∧
      ¬ (sw = start ∧ res = booted) ∧
      sw.process.pid = s.process.pid ∧
      sw.process.world = s.process.world)
    (hsync : SyncStep runtime s.process.pid commutes drainPrefix s.process.world pending w') :
    LiftResumable.StopMatch (resumableSyncOf prefixSteps quiet covered)
      (LiftGuard.sourceStep runtime folded (drainState s pending w'))
      (LiftSsaExt.step runtime lifted (drainState atEnd pending w')) := by
  unfold LiftResumable.StopMatch at hmatch ⊢
  cases hs : LiftGuard.sourceStep runtime folded s <;>
    cases ht : LiftSsaExt.step runtime lifted atEnd <;>
    rw [hs, ht] at hmatch
  all_goals
    first
    | exact hmatch.elim
    | (rw [hstuckS hs, hstuckT ht]; trivial)
    | (rw [hdoneS _ _ hs, hdoneT _ _ ht]; exact hmatch)
    | (rw [hblockS _ _ hs, hblockT _ _ ht]
       obtain ⟨heq, hp⟩ := hmatch
       obtain ⟨hnw, hnb, hswp, hsww⟩ := hblockPair hp
       obtain ⟨_, _, hpd⟩ := pair_resumableSyncOf_drain prefixSteps quiet covered hp hnw hnb
       exact ⟨heq, hpd pending w' (by rwa [hswp, hsww])⟩)

/-- **`RelR.pre` drain preservation without requiring `put/2`/`erase/0,1` commutation**:
from a quiet `k`-step prefix `t0 → t` that lifts to `drainState`, and a drained boundary pair
`(drainState s0, drainState t0)` with its own `Span` of length `nD` and index `jD`, if the new
span is non-quiet (e.g., emits `evBif`) or satisfies `k ≤ jD`, then `RelR.pre` holds at
`(drainState t, drainState s0)` without assuming the instruction at `t` commutes with `drainState`. -/
theorem relR_pre_drain_of_quiet_prefix
    {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {rc : LiftResumable.ResumableCoverage core runtime folded lifted}
    {s0 t0 s'D t'D t : FullMachine.State World}
    {eventsD rawD pre : Trace} {nD jD k : Nat}
    {pending : List (Bool × FullVal)} {w' : World}
    (pair0D : LiftResumable.Pair rc (drainState s0 pending w') (drainState t0 pending w'))
    (pair'D : LiftResumable.Pair rc s'D t'D)
    (spanD : LiftResumable.Span (runtime := runtime) (source := folded) (target := lifted)
      (drainState s0 pending w') (drainState t0 pending w') s'D t'D eventsD rawD nD jD)
    (hpreD : Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted)
      (drainState t0 pending w') k pre (drainState t pending w'))
    (hkn : k ≤ nD)
    (hq : eraseInternalEvents pre = [])
    (hbound : eraseInternalEvents rawD ≠ [] ∨ k ≤ jD) :
    LiftResumable.RelR rc (jD - k) (drainState t pending w') (drainState s0 pending w') := by
  have hkj : k ≤ jD := by
    rcases hbound with hne | hle
    · by_contra hgt
      have hjlt : jD < k := Nat.lt_of_not_ge hgt
      have hfull := spanD.after hjlt hkn hpreD
      rw [hq] at hfull
      exact hne hfull.symm
    · exact hle
  exact .pre pair0D pair'D spanD hkj hpreD

/-- Convenience wrapper around `relR_pre_drain_of_quiet_prefix` for `resumableSyncOf`:
discharges `pair0D` unconditionally via `pair_resumableSyncOf_drain` and derives `t.pid = s0.pid`
and `t.world = s0.world` from the quiet `k`-step prefix. -/
theorem relR_pre_resumableSyncOf_of_quiet_prefix
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {start booted landed s0 t0 s'D t'D t : FullMachine.State World}
    {prefixEvents eventsD rawD pre : Trace} {nD jD k : Nat}
    {pending : List (Bool × FullVal)} {w' : World}
    (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted)
      booted prefixEvents landed)
    (quiet : eraseInternalEvents prefixEvents = [])
    (covered : JoinedCoveredSync runtime commutes drainPrefix core folded lifted start landed
      (fun a b => LiftMixed.StatesAgree core lifted a b ∨
        LiftReceiveWait.WaitPair runtime folded lifted core a b))
    (pair0 : LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered) s0 t0)
    (hnw : ¬ LiftReceiveWait.WaitPair runtime folded lifted core s0 t0)
    (hnb : ¬ (s0 = start ∧ t0 = booted))
    (hsync : SyncStep runtime s0.process.pid commutes drainPrefix s0.process.world pending w')
    (hpre : Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted) t0 k pre t)
    (htgtPidWorld : t.process.pid = t0.process.pid ∧ t.process.world = t0.process.world)
    (hpreD : Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted)
      (drainState t0 pending w') k pre (drainState t pending w'))
    (pair'D : LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered) s'D t'D)
    (spanD : LiftResumable.Span (runtime := runtime) (source := folded) (target := lifted)
      (drainState s0 pending w') (drainState t0 pending w') s'D t'D eventsD rawD nD jD)
    (hkn : k ≤ nD)
    (hq : eraseInternalEvents pre = [])
    (hbound : eraseInternalEvents rawD ≠ [] ∨ k ≤ jD) :
    t.process.pid = s0.process.pid ∧
    t.process.world = s0.process.world ∧
    LiftResumable.RelR (resumableSyncOf prefixSteps quiet covered)
      (jD - k) (drainState t pending w') (drainState s0 pending w') := by
  have _ := hpre
  obtain ⟨hpid0, hworld0, hpd⟩ := pair_resumableSyncOf_drain prefixSteps quiet covered pair0 hnw hnb
  have pair0D := hpd pending w' hsync
  have hrelD := relR_pre_drain_of_quiet_prefix pair0D pair'D spanD hpreD hkn hq hbound
  exact ⟨htgtPidWorld.1.trans hpid0, htgtPidWorld.2.trans hworld0, hrelD⟩

private theorem segment_unique' {step : FullMachine.State World → TracedStep (FullMachine.State World)}
    {a b c : FullMachine.State World} {n : Nat} {p q : Trace}
    (first : Opt.FullPassSound.Segment step a n p b)
    (second : Opt.FullPassSound.Segment step a n q c) : p = q ∧ b = c := by
  induction first generalizing q c with
  | nil => cases second; exact ⟨rfl, rfl⟩
  | cons ran _ ih =>
    cases second with
    | cons next rest =>
      obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic ran next
      obtain ⟨rfl, rfl⟩ := ih rest
      exact ⟨rfl, rfl⟩

private theorem segment_split' {step : FullMachine.State World → TracedStep (FullMachine.State World)}
    {a b : FullMachine.State World} {n k : Nat} {trace : Trace}
    (segment : Opt.FullPassSound.Segment step a n trace b) (within : k ≤ n) :
    ∃ pre mid post, Opt.FullPassSound.Segment step a k pre mid ∧
      Opt.FullPassSound.Segment step mid (n - k) post b ∧ trace = pre ++ post := by
  induction segment generalizing k with
  | nil =>
    have : k = 0 := by omega
    subst k
    exact ⟨[], _, [], .nil _, .nil _, rfl⟩
  | @cons start head mid n tail stop first rest ih =>
    cases k with
    | zero => exact ⟨[], start, head ++ tail, .nil _, by simpa using Opt.FullPassSound.Segment.cons first rest, rfl⟩
    | succ k =>
      obtain ⟨pre, middle, post, before, after, eq⟩ := ih (k := k) (by omega)
      refine ⟨head ++ pre, middle, post, .cons first before, ?_, ?_⟩
      · simpa [Nat.add_sub_add_right] using after
      · simp [eq]

private theorem segment_run_prefix' {step : FullMachine.State World → TracedStep (FullMachine.State World)}
    {a b : FullMachine.State World} {n : Nat} {trace : Trace}
    (segment : Opt.FullPassSound.Segment step a n trace b) :
    (TracedStep.run step n a).1 = trace := by
  simpa [TracedStep.run] using congrArg Prod.fst (segment.run 0)

/-- Construct a `LiftResumable.Span` (or erased step) directly from any `Pair rc s0 t0` whose
source takes a `.next` step. Mirrors `LiftResumable.pair_rel` without modifying `LiftResumable`. -/
theorem span_of_pair_next
    {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {rc : LiftResumable.ResumableCoverage core runtime folded lifted}
    {s0 t0 s' : FullMachine.State World} {events : Trace}
    (pair0 : LiftResumable.Pair rc s0 t0)
    (hsrc : LiftGuard.sourceStep runtime folded s0 = .next events s') :
    ∃ (raw : Trace) (t' : FullMachine.State World) (n : Nat),
      LiftResumable.Pair rc s' t' ∧
      Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted) t0 n raw t' ∧
      eraseInternalEvents events = eraseInternalEvents raw ∧
      (n = 0 → eraseInternalEvents events = [] ∧
        LiftReverse.sourceRank folded s' < LiftReverse.sourceRank folded s0) ∧
      (0 < n → ∃ j, LiftResumable.Span (runtime := runtime) (source := folded) (target := lifted)
        s0 t0 s' t' events raw n j) := by
  obtain ⟨e, l, entry, reached, targetReached, related⟩ := pair0
  let coverage := rc.cover entry
  obtain ⟨raw, t', observed, span, related'⟩ :=
    coverage.continuing s0 t0 s' events reached targetReached related hsrc
  have same := LiftReverse.observed_eq observed
  have pair' : LiftResumable.Pair rc s' t' :=
    ⟨e, l, entry,
      reached.extend (Opt.Extracted.ProgramSimulation.Steps.next hsrc (.refl _)),
      targetReached.extend observed.runs.2, related'⟩
  obtain ⟨n, segment, advance, cuts⟩ := LiftReverse.Coverage.atomic span
  refine ⟨raw, t', n, pair', segment, same, ?_, ?_⟩
  · intro hn
    subst n
    cases segment
    exact ⟨by simpa [eraseInternalEvents] using same, LiftReverse.Coverage.stutters (advance rfl)⟩
  · intro hpos
    by_cases quiet : eraseInternalEvents raw = []
    · refine ⟨n - 1, hsrc, segment, same, by omega, ?_, ?_⟩
      · intro k pre tk within prefix_
        obtain ⟨_, _, _, before, _, eq⟩ := segment_split' segment (by omega : k ≤ n)
        obtain ⟨rfl, rfl⟩ := segment_unique' prefix_ before
        have := congrArg eraseInternalEvents eq
        rw [eraseInternalEvents_append, quiet] at this
        exact (List.append_eq_nil_iff.mp this.symm).1
      · intro k pre tk _ within prefix_
        obtain ⟨_, _, _, before, _, eq⟩ := segment_split' segment within
        obtain ⟨rfl, rfl⟩ := segment_unique' prefix_ before
        have := congrArg eraseInternalEvents eq
        rw [eraseInternalEvents_append, quiet] at this
        rw [quiet]
        exact (List.append_eq_nil_iff.mp this.symm).1
    · have exists_full : ∃ k, k ≤ n ∧
          eraseInternalEvents (TracedStep.run (LiftSsaExt.step runtime lifted) k t0).1 =
            eraseInternalEvents raw :=
        ⟨n, le_refl n, by rw [segment_run_prefix' segment]⟩
      classical
      obtain ⟨firstLe, firstFull⟩ := Nat.find_spec exists_full
      have firstPos : 0 < Nat.find exists_full := by
        rcases Nat.eq_zero_or_pos (Nat.find exists_full) with zero | pos
        · rw [zero] at firstFull
          exact absurd firstFull.symm (by simpa [TracedStep.run, eraseInternalEvents] using quiet)
        · exact pos
      refine ⟨Nat.find exists_full - 1, hsrc, segment, same, by omega, ?_, ?_⟩
      · intro k pre tk within prefix_
        have kn : k ≤ n := by omega
        have notFull : ¬ (k ≤ n ∧
            eraseInternalEvents (TracedStep.run (LiftSsaExt.step runtime lifted) k t0).1 =
              eraseInternalEvents raw) := Nat.find_min exists_full (by omega)
        rw [← segment_run_prefix' prefix_]
        rcases cuts k kn with empty | full
        · exact empty
        · exact (notFull ⟨kn, full⟩).elim
      · intro k pre tk later within prefix_
        rw [← segment_run_prefix' prefix_]
        rcases cuts k within with empty | full
        · obtain ⟨_, _, _, upto, _, eq⟩ :=
            segment_split' prefix_ (show Nat.find exists_full ≤ k by omega)
          rw [segment_run_prefix' upto] at firstFull
          rw [segment_run_prefix' prefix_, eq, eraseInternalEvents_append,
            firstFull] at empty
          exact (quiet (List.append_eq_nil_iff.mp empty).1).elim
        · exact full

/-- End-to-end `RelR.pre` drain closure for `resumableSyncOf` when the drained source step at
`s0` emits a non-quiet trace (such as `evBif` for `put/2` or `erase/0,1`): needs NO commutation
assumption on the instruction at `t`, only on the quiet prefix `t0 → t`. -/
theorem relR_pre_resumableSyncOf_of_nonquiet_next
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {start booted landed s0 t0 s'D t : FullMachine.State World}
    {prefixEvents eventsD pre : Trace} {k : Nat}
    {pending : List (Bool × FullVal)} {w' : World}
    (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted)
      booted prefixEvents landed)
    (quiet : eraseInternalEvents prefixEvents = [])
    (covered : JoinedCoveredSync runtime commutes drainPrefix core folded lifted start landed
      (fun a b => LiftMixed.StatesAgree core lifted a b ∨
        LiftReceiveWait.WaitPair runtime folded lifted core a b))
    (pair0 : LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered) s0 t0)
    (hnw : ¬ LiftReceiveWait.WaitPair runtime folded lifted core s0 t0)
    (hnb : ¬ (s0 = start ∧ t0 = booted))
    (hsync : SyncStep runtime s0.process.pid commutes drainPrefix s0.process.world pending w')
    (hsrcD : LiftGuard.sourceStep runtime folded (drainState s0 pending w') = .next eventsD s'D)
    (hneD : eraseInternalEvents eventsD ≠ [])
    (htgtPidWorld : t.process.pid = t0.process.pid ∧ t.process.world = t0.process.world)
    (hpreD : Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted)
      (drainState t0 pending w') k pre (drainState t pending w'))
    (hq : eraseInternalEvents pre = [])
    (hkn : ∀ {n raw t'},
      Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted) (drainState t0 pending w') n raw t' →
      eraseInternalEvents raw = eraseInternalEvents eventsD →
      k ≤ n) :
    t.process.pid = s0.process.pid ∧
    t.process.world = s0.process.world ∧
    ∃ r', LiftResumable.RelR (resumableSyncOf prefixSteps quiet covered)
      r' (drainState t pending w') (drainState s0 pending w') := by
  obtain ⟨hpid0, hworld0, hpd⟩ := pair_resumableSyncOf_drain prefixSteps quiet covered pair0 hnw hnb
  have pair0D := hpd pending w' hsync
  obtain ⟨rawD, t'D, nD, pair'D, segD, sameD, hzeroD, hposD⟩ := span_of_pair_next pair0D hsrcD
  have hpos : 0 < nD := by
    by_contra hz
    have h0 : nD = 0 := by omega
    exact hneD (hzeroD h0).1
  obtain ⟨jD, spanD⟩ := hposD hpos
  have hneRaw : eraseInternalEvents rawD ≠ [] := by rwa [← sameD]
  have hrelD := relR_pre_drain_of_quiet_prefix pair0D pair'D spanD hpreD
    (hkn segD sameD.symm) hq (.inl hneRaw)
  exact ⟨htgtPidWorld.1.trans hpid0, htgtPidWorld.2.trans hworld0, jD - k, hrelD⟩

/-- Weak (`canSyncOfSyncWeak`) analogue of `liftHopSyncAt_of_shape`: builds the full
`input → source` `ResumableHopSyncAt` via `midHopSyncAt_of_relR_drain`, so `hcsMid` can
discharge `RelR.{pre, post, stop, erased}` directly using `relR_pre_zero_drain`,
`relR_pre_resumableSyncOf_of_nonquiet_next`, and `relR_drain_of_commute_closed` without
requiring `StatesAgree` mid-span. -/
theorem liftHopSyncAt_of_shape_weak
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram)
    (real : RealLift core) (lifted : LiftSsaExt.Program)
    {input : FullSsa.Program}
    (linked : LiftSsaExt.program core (linkExternal real.link) real.funTable = some lifted)
    (atoms : RuntimeAtomsAgree real.link.names runtime)
    (shape : LiftFamilySites.ProgramShape real.beam)
    (bifs : LiftVisibleExports.BifFirstExactN real.link real.link.names)
    (full : CoreToFullSsa.programExt core (linkExternal real.link) real.funTable = some input)
    (call : Opt.FullPassSound.ExportedCall) (process : Process World)
    (start : FullMachine.State World) (s : Point)
    (boot : SourceBoot real.canonical call process start)
    (entry : call.entry input = some s)
    (safe : SafeFrom (LiftGuard.sourceStep runtime real.canonical) start)
    (safeCut : ∀ n tr s'',
      RelSeg (addSyncEdge runtime commutes drainPrefix
        (resumeStep (LiftGuard.sourceStep runtime real.folded))) start n tr s'' →
      LiftGuard.sourceStep runtime real.folded s'' ≠ .stuck)
    {canSyncIn : FullMachine.State World → Prop}
    (hcsMid : ∀ (prefixEvents : Trace) (landed : FullMachine.State World)
      (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted)
        (FullMachine.State.initial s process call.args) prefixEvents landed)
      (quiet : eraseInternalEvents prefixEvents = [])
      (covered : @JoinedCoveredSync World runtime commutes drainPrefix core real.progOf
        real.folded lifted start landed
        (fun a b => @LiftMixed.StatesAgree World core real.progOf lifted a b ∨
          @LiftReceiveWait.WaitPair World runtime
            (LiftIndirect.foldClosureTails real.tailSites real.canonical) lifted core real.progOf a b)),
      ∀ {u v},
        (Classical.choice (LiftProjectStep.projectHopSync
          (commutes := commutes) (drainPrefix := drainPrefix)
          runtime linked full s process call.args)).hop.sim.related u v →
        canSyncIn u →
        @canSyncOfSyncWeak World runtime commutes drainPrefix core real.progOf
          real.folded lifted
          start (FullMachine.State.initial s process call.args) landed
          (fun a b => @LiftReceiveWait.WaitPair World runtime
            (LiftIndirect.foldClosureTails real.tailSites real.canonical) lifted core real.progOf a b)
          prefixEvents prefixSteps quiet covered v) :
    Nonempty (ResumableHopSyncAt runtime commutes drainPrefix canSyncIn (fun _ => True)
      (FullSsa.step runtime input) (LiftGuard.sourceStep runtime real.canonical)
      (FullMachine.State.initial s process call.args) start) := by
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
    obtain ⟨_, exported, rfl⟩ := boot
    exact LiftCleanEntry.tabledEntry_boot real exported
  have covered := joinedCoveredSync_of_entry setting shape bifs clean exported safeFold safeCut agreement
  let mid := midHopSyncAt_of_relR_drain prefixSteps quiet covered (fun _ _ => trivial)
  exact CutLiftChainSync.liftHopSyncAt_of_mid runtime real.tailSites real.canonical linked full
    s process call.args start (fun _ _ => trivial)
    (hcsMid prefixEvents landed prefixSteps quiet covered) mid

/-- **Unified `RelR` drain dispatcher for `resumableSyncOf`** combining:
* `RelR.pre` at `k = 0`: `relR_pre_zero_drain` (unconditional, zero commutation needed);
* `RelR.pre` at `k > 0`: `relR_pre_resumableSyncOf_of_nonquiet_next` (only quiet prefix commutation,
  no `put/2`/`erase/0,1` commutation needed);
* `RelR.post`, `RelR.stop`, `RelR.erased`: delegated to `relR_drain_of_commute_closed` when
  those quiet segments commute with `drainState`. -/
theorem relR_resumableSyncOf_drain_cases
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {start booted landed t s : FullMachine.State World}
    {prefixEvents : Trace} {r : Nat}
    {pending : List (Bool × FullVal)} {w' : World}
    (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted)
      booted prefixEvents landed)
    (quiet : eraseInternalEvents prefixEvents = [])
    (covered : JoinedCoveredSync runtime commutes drainPrefix core folded lifted start landed
      (fun a b => LiftMixed.StatesAgree core lifted a b ∨
        LiftReceiveWait.WaitPair runtime folded lifted core a b))
    (hrel : LiftResumable.RelR (resumableSyncOf prefixSteps quiet covered) r t s)
    (hsync : SyncStep runtime s.process.pid commutes drainPrefix s.process.world pending w')
    (hpreZero : ∀ {s0 t0 s' t' events raw n j},
      LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered) s0 t0 →
      LiftResumable.Span (runtime := runtime) (source := folded) (target := lifted)
        s0 t0 s' t' events raw n j →
      t = t0 → s = s0 →
      ¬ LiftReceiveWait.WaitPair runtime folded lifted core s0 t0 ∧
      ¬ (s0 = start ∧ t0 = booted))
    (hprePos : ∀ {s0 t0 s' t' events raw pre n j k},
      LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered) s0 t0 →
      LiftResumable.Span (runtime := runtime) (source := folded) (target := lifted)
        s0 t0 s' t' events raw n j →
      0 < k → k ≤ j →
      Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted) t0 k pre t →
      t = t → s = s0 →
      ¬ LiftReceiveWait.WaitPair runtime folded lifted core s0 t0 ∧
      ¬ (s0 = start ∧ t0 = booted) ∧
      ∃ eventsD s'D,
        LiftGuard.sourceStep runtime folded (drainState s0 pending w') = .next eventsD s'D ∧
        eraseInternalEvents eventsD ≠ [] ∧
        (t.process.pid = t0.process.pid ∧ t.process.world = t0.process.world) ∧
        Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted)
          (drainState t0 pending w') k pre (drainState t pending w') ∧
        (∀ {nD rawD t'D},
          Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted)
            (drainState t0 pending w') nD rawD t'D →
          eraseInternalEvents rawD = eraseInternalEvents eventsD →
          k ≤ nD))
    (hother : (∀ x y ev, LiftSsaExt.step runtime lifted x = .next ev y →
        LiftSsaExt.step runtime lifted (drainState x pending w') =
          .next ev (drainState y pending w') ∧
        y.process.pid = x.process.pid ∧
        y.process.world = x.process.world) ∧
      (∀ x y ev, LiftGuard.sourceStep runtime folded x = .next ev y →
        LiftGuard.sourceStep runtime folded (drainState x pending w') =
          .next ev (drainState y pending w') ∧
        y.process.pid = x.process.pid ∧
        y.process.world = x.process.world) ∧
      (∀ {a b}, LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered) a b →
        LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered)
          (drainState a pending w') (drainState b pending w') ∧
        b.process.pid = a.process.pid ∧
        b.process.world = a.process.world) ∧
      (∀ {s0 t0 atEnd setup r0},
        (∀ events s', LiftGuard.sourceStep runtime folded s0 ≠ .next events s') →
        Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted)
          (drainState t0 pending w') r0 setup (drainState atEnd pending w') →
        eraseInternalEvents setup = [] →
        LiftResumable.StopMatch (resumableSyncOf prefixSteps quiet covered)
          (LiftGuard.sourceStep runtime folded s0)
          (LiftSsaExt.step runtime lifted atEnd) →
        (∀ events s', LiftGuard.sourceStep runtime folded (drainState s0 pending w') ≠ .next events s') ∧
        LiftResumable.StopMatch (resumableSyncOf prefixSteps quiet covered)
          (LiftGuard.sourceStep runtime folded (drainState s0 pending w'))
          (LiftSsaExt.step runtime lifted (drainState atEnd pending w')) ∧
        atEnd.process.pid = s0.process.pid ∧
        atEnd.process.world = s0.process.world)) :
    t.process.pid = s.process.pid ∧
    t.process.world = s.process.world ∧
    ∃ r', LiftResumable.RelR (resumableSyncOf prefixSteps quiet covered)
      r' (drainState t pending w') (drainState s pending w') := by
  cases hrel with
  | @pre s0 t0 s' t' _ events raw pre n j k pair0 _ span hk pref =>
    rcases Nat.eq_zero_or_pos k with hk0 | hpos
    · subst hk0
      cases pref
      obtain ⟨hnw, hnb⟩ := hpreZero pair0 span rfl rfl
      obtain ⟨hpt, hwt, hrelD⟩ :=
        relR_pre_zero_drain prefixSteps quiet covered pair0 (.nil _) hnw hnb
      exact ⟨hpt, hwt, hrelD pending w' hsync⟩
    · obtain ⟨hnw, hnb, eventsD, s'D, hsrcD, hneD, hpw, hpreD, hkn⟩ :=
        hprePos pair0 span hpos hk pref rfl rfl
      exact relR_pre_resumableSyncOf_of_nonquiet_next prefixSteps quiet covered
        pair0 hnw hnb hsync hsrcD hneD hpw hpreD (span.before hk pref) hkn
  | @post s0 t0 s' t' _ events raw pre n j k r0 span hjk hk pref tail =>
    obtain ⟨htgt, hsrc, hpair, hstop⟩ := hother
    exact relR_drain_of_commute_closed htgt hsrc hpair hstop
      (.post span hjk hk pref tail)
  | @stop _ _ atEnd setup r0 noNext prelude hq hmatch =>
    obtain ⟨htgt, hsrc, hpair, hstop⟩ := hother
    exact relR_drain_of_commute_closed htgt hsrc hpair hstop
      (.stop noNext prelude hq hmatch)
  | @erased _ s' _ events pair hsrc0 hq pair' hrank =>
    obtain ⟨htgt, hsrc, hpair, hstop⟩ := hother
    exact relR_drain_of_commute_closed htgt hsrc hpair hstop
      (.erased pair hsrc0 hq pair' hrank)

/-- **Direct `canSyncOfSyncWeak` builder from `relR_resumableSyncOf_drain_cases`**, ready to
plug directly into `liftHopSyncAt_of_shape_weak`'s `hcsMid`. -/
theorem canSyncOfSyncWeak_of_drain_cases
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {start booted landed t : FullMachine.State World}
    {prefixEvents : Trace}
    (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted)
      booted prefixEvents landed)
    (quiet : eraseInternalEvents prefixEvents = [])
    (covered : JoinedCoveredSync runtime commutes drainPrefix core folded lifted start landed
      (fun a b => LiftMixed.StatesAgree core lifted a b ∨
        LiftReceiveWait.WaitPair runtime folded lifted core a b))
    (hagree : ∀ {s}, (resumableSyncOf prefixSteps quiet covered).simulation.related t s →
      t.process.pid = s.process.pid ∧ t.process.world = s.process.world)
    (hcases : ∀ {s r pending w'},
      LiftResumable.RelR (resumableSyncOf prefixSteps quiet covered) r t s →
      SyncStep runtime s.process.pid commutes drainPrefix s.process.world pending w' →
      (∀ {s0 t0 s' t' events raw n j},
        LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered) s0 t0 →
        LiftResumable.Span (runtime := runtime) (source := folded) (target := lifted)
          s0 t0 s' t' events raw n j →
        t = t0 → s = s0 →
        ¬ LiftReceiveWait.WaitPair runtime folded lifted core s0 t0 ∧
        ¬ (s0 = start ∧ t0 = booted)) ∧
      (∀ {s0 t0 s' t' events raw pre n j k},
        LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered) s0 t0 →
        LiftResumable.Span (runtime := runtime) (source := folded) (target := lifted)
          s0 t0 s' t' events raw n j →
        0 < k → k ≤ j →
        Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted) t0 k pre t →
        t = t → s = s0 →
        ¬ LiftReceiveWait.WaitPair runtime folded lifted core s0 t0 ∧
        ¬ (s0 = start ∧ t0 = booted) ∧
        ∃ eventsD s'D,
          LiftGuard.sourceStep runtime folded (drainState s0 pending w') = .next eventsD s'D ∧
          eraseInternalEvents eventsD ≠ [] ∧
          (t.process.pid = t0.process.pid ∧ t.process.world = t0.process.world) ∧
          Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted)
            (drainState t0 pending w') k pre (drainState t pending w') ∧
          (∀ {nD rawD t'D},
            Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted)
              (drainState t0 pending w') nD rawD t'D →
            eraseInternalEvents rawD = eraseInternalEvents eventsD →
            k ≤ nD)) ∧
      ((∀ x y ev, LiftSsaExt.step runtime lifted x = .next ev y →
          LiftSsaExt.step runtime lifted (drainState x pending w') =
            .next ev (drainState y pending w') ∧
          y.process.pid = x.process.pid ∧
          y.process.world = x.process.world) ∧
        (∀ x y ev, LiftGuard.sourceStep runtime folded x = .next ev y →
          LiftGuard.sourceStep runtime folded (drainState x pending w') =
            .next ev (drainState y pending w') ∧
          y.process.pid = x.process.pid ∧
          y.process.world = x.process.world) ∧
        (∀ {a b}, LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered) a b →
          LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered)
            (drainState a pending w') (drainState b pending w') ∧
          b.process.pid = a.process.pid ∧
          b.process.world = a.process.world) ∧
        (∀ {s0 t0 atEnd setup r0},
          (∀ events s', LiftGuard.sourceStep runtime folded s0 ≠ .next events s') →
          Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted)
            (drainState t0 pending w') r0 setup (drainState atEnd pending w') →
          eraseInternalEvents setup = [] →
          LiftResumable.StopMatch (resumableSyncOf prefixSteps quiet covered)
            (LiftGuard.sourceStep runtime folded s0)
            (LiftSsaExt.step runtime lifted atEnd) →
          (∀ events s', LiftGuard.sourceStep runtime folded (drainState s0 pending w') ≠ .next events s') ∧
          LiftResumable.StopMatch (resumableSyncOf prefixSteps quiet covered)
            (LiftGuard.sourceStep runtime folded (drainState s0 pending w'))
            (LiftSsaExt.step runtime lifted (drainState atEnd pending w')) ∧
          atEnd.process.pid = s0.process.pid ∧
          atEnd.process.world = s0.process.world))) :
    canSyncOfSyncWeak prefixSteps quiet covered t := by
  intro s hrel
  obtain ⟨hp, hw⟩ := hagree hrel
  obtain ⟨r, hr⟩ := hrel
  refine ⟨hp, hw, fun pending w' hsync => ?_⟩
  obtain ⟨hpre0, hpreP, hother⟩ := hcases hr hsync
  exact (relR_resumableSyncOf_drain_cases prefixSteps quiet covered hr hsync
    hpre0 hpreP hother).2.2

/-- A `WaitPair` state's target is at `recvWaitForever` or `recvWait`, so it can never equal a
state whose `LiftSsaExt.fetch` is a `.reference (.prim ...)` / `.reference (.control ...)` /
`.ext` block (excluding wait). -/
theorem not_waitPair_of_fetch_ne_wait
    {runtime : Runtime World} {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {s r : FullMachine.State World}
    (hf1 : program.fetch r.frame.point ≠ some .recvWaitForever)
    (hf2 : ∀ v to_, program.fetch r.frame.point ≠ some (.recvWait v to_))
    (wp : LiftReceiveWait.WaitPair runtime source program core s r) : False := by
  cases wp with
  | intro _ _ _ _ _ _ _ _ _ _ atWait =>
    rcases atWait with h | ⟨v, to_, h⟩
    · exact hf1 h
    · exact hf2 v to_ h

/-- **Complete `NativeRefinesCut` theorem parameterized ONLY by `hcsMid` (over
`canSyncOfSyncWeak`)**: composes `nativeRefinesCut_source_closed_hdiv` (which has `hdiv`,
`hflush`, `hflushOuter`, `hflushOwe`, and `hsusp` 100% eliminated) with
`liftHopSyncAt_of_shape_weak` (which wires `joinedCoveredSync_of_entry` → `midHopSyncAt_of_relR_drain`
→ `CutLiftChainSync.liftHopSyncAt_of_mid`). -/
theorem nativeRefinesCut_source_closed_hdiv_weak
    {isa : Spec.Mach.LTS} {reds : RedsBackend isa.St}
    {model : NativeModel isa.St World} {obj : Image}
    {i : MachEvInst} {guard : MachEv.State World → Prop}
    (prod : Production) (raw : List (Slice Std.U8)) (target : Target)
    (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img : Image)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (run : CutStmtSync.CertifiedRunCutSync prod raw target witness st img)
    (real : RealLift st.core)
    {lifted : LiftSsaExt.Program} {input lowered : FullSsa.Program}
    (linked : LiftSsaExt.program st.core (linkExternal real.link) real.funTable = some lifted)
    (hlinkEq : real.link = model.link)
    (htableEq : real.funTable = some st.funIndex)
    (atoms : RuntimeAtomsAgree real.link.names model.runtime)
    (shape : LiftFamilySites.ProgramShape real.beam)
    (bifs : LiftVisibleExports.BifFirstExactN real.link real.link.names)
    (inLinks : Opt.Extracted.CoreToFullSsa.programExt st.core (linkExternal real.link)
      real.funTable = some input)
    (hopt : st.optimized = st.core)
    (lowLinks : Opt.Extracted.CoreToFullSsa.programExt (loweredProgram st.optimized st.low)
      (linkExternal model.link) (some st.funIndex) = some lowered)
    (call : Opt.FullPassSound.ExportedCall) (process : Process World) (s t : Point)
    (valid : call.ValidFor input)
    (runtimeLinked : input.RuntimeLinked model.runtime)
    (hs : call.entry input = some s) (ht : call.entry lowered = some t)
    {P : RouteB.Checker.CutWhole.WProg World}
    (harch : P.arch = i.arch) (hprogP : P.prog = i.prog) (htbl : P.tbl = i.tbl World)
    (hruntime : P.runtime = model.runtime) (hcode : P.code = lowered)
    (hf0Adm : P.prog.f0Adm = CutStmtSync.commutesOf model.link.names)
    {native : EventState isa.St World} {s0 : MachEv.State World}
    (srcStart : FullMachine.State World)
    (boot : SourceBoot real.canonical call process srcStart)
    (outer : FirstHopI isa reds model obj i guard)
    (howedNil : ∀ {t' m owed}, outer.related t' m owed → owed = [])
    (rel0 : outer.related native s0 [])
    (hguard : ∀ {n tr s'}, RelSeg (MachEvStep i.arch i.abi i.prog (i.tbl World) model.runtime) s0 n tr s' → guard s')
    (F : ∀ τ : Traj (RouteB.Checker.CutWholeRuns.edgeW P i.abi) s0,
      RouteB.Checker.FollowCut.FollowedCut P i.abi drainPrefix
        (FullMachine.State.initial t process call.args) τ)
    (mf : ∀ τ, RouteB.Checker.MacroFactsCut.MacroFactsCut (F τ))
    (rf : RunFactsRel
      (MachEvStep i.arch i.abi i.prog (i.tbl World) model.runtime)
      (Ends i.arch i.abi i.prog (i.tbl World))
      (lowCut model.runtime (CutStmtSync.commutesOf model.link.names) drainPrefix lowered)
      (fun x last final => CutCompose.low model.runtime lowered x = .done last final)
      (fun x => CutCompose.low model.runtime lowered x = .stuck)
      guard (MidStop i.arch i.abi i.prog (i.tbl World)) s0
      (FullMachine.State.initial t process call.args))
    (hprog : ∀ trace reached, EventPath (stripEdge (NativeEdge isa reds model obj)) native trace reached →
      (∃ events next, stripEdge (NativeEdge isa reds model obj) reached events next) ∨
        (∃ last final, EventFinal model.abi.strip reached last final) ∨
        model.abi.strip.failStopAt reached.cpu ∨
        ∃ e, model.abi.strip.envEndAt reached.cpu reached.world e)
    (safeLow : SafeFromCut
      (addSyncEdge model.runtime (CutStmtSync.commutesOf model.link.names) drainPrefix
        (resumeStep (FullSsa.step model.runtime input)))
      (FullSsa.step model.runtime input) (FullMachine.State.initial s process call.args))
    (safe : SafeFromCut (sourceStepCutResumed model.runtime model.link.names drainPrefix real.canonical)
      (LiftGuard.sourceStep model.runtime real.canonical) srcStart)
    (safeCanon : SafeFrom (LiftGuard.sourceStep model.runtime real.canonical) srcStart)
    (safeCutFold : ∀ n tr s'',
      RelSeg (addSyncEdge model.runtime (CutStmtSync.commutesOf model.link.names) drainPrefix
        (resumeStep (LiftGuard.sourceStep model.runtime real.folded))) srcStart n tr s'' →
      LiftGuard.sourceStep model.runtime real.folded s'' ≠ .stuck)
    (hcsMid : ∀ (prefixEvents : Trace) (landed : FullMachine.State World)
      (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step model.runtime lifted)
        (FullMachine.State.initial s process call.args) prefixEvents landed)
      (quiet : eraseInternalEvents prefixEvents = [])
      (covered : @JoinedCoveredSync World model.runtime
        (CutStmtSync.commutesOf model.link.names) drainPrefix st.core real.progOf
        real.folded lifted srcStart landed
        (fun a b => @LiftMixed.StatesAgree World st.core real.progOf lifted a b ∨
          @LiftReceiveWait.WaitPair World model.runtime
            (LiftIndirect.foldClosureTails real.tailSites real.canonical) lifted st.core real.progOf a b)),
      ∀ {u v},
        (Classical.choice (LiftProjectStep.projectHopSync
          (commutes := CutStmtSync.commutesOf model.link.names) (drainPrefix := drainPrefix)
          model.runtime
          (show LiftSsaExt.program st.core (linkExternal model.link) (some st.funIndex) = some lifted by
            rwa [← hlinkEq, ← htableEq])
          (show Opt.Extracted.CoreToFullSsa.programExt st.core (linkExternal model.link)
              (some st.funIndex) = some input by
            rwa [← hlinkEq, ← htableEq])
          s process call.args)).hop.sim.related u v →
        AtSyncChain input u.currentModule u.frame.point.pc →
        @canSyncOfSyncWeak World model.runtime
          (CutStmtSync.commutesOf model.link.names) drainPrefix st.core real.progOf
          real.folded lifted
          srcStart (FullMachine.State.initial s process call.args) landed
          (fun a b => @LiftReceiveWait.WaitPair World model.runtime
            (LiftIndirect.foldClosureTails real.tailSites real.canonical) lifted st.core real.progOf a b)
          prefixEvents prefixSteps quiet covered v) :
    NativeRefinesCut
      (stripEdge (NativeEdge isa reds model obj))
      model.abi.strip
      native
      (sourceStepCutResumed model.runtime model.link.names drainPrefix real.canonical)
      (sourceDoneCut model.runtime real.canonical)
      (fun x tr x' => stripStep (LiftGuard.sourceStep model.runtime real.canonical) x = .blocked tr x')
      srcStart := by
  letI : LiftMixed.ProgOf st.core := real.progOf
  have linked' : LiftSsaExt.program st.core (linkExternal model.link) (some st.funIndex) = some lifted := by
    rwa [← hlinkEq, ← htableEq]
  have inLinks' : Opt.Extracted.CoreToFullSsa.programExt st.core (linkExternal model.link)
      (some st.funIndex) = some input := by
    rwa [← hlinkEq, ← htableEq]
  have setting : Setting model.runtime st.core real lifted real.folded := ⟨linked, rfl, atoms, rfl⟩
  have safeFold : SafeFrom (LiftGuard.sourceStep model.runtime real.folded) srcStart := by
    let fold := Classical.choice (LiftTailSource.folded_resumableHop_sync
      (commutes := CutStmtSync.commutesOf model.link.names) (drainPrefix := drainPrefix)
      model.runtime real.tailSites real.canonical srcStart)
    exact fold.hop.safe safeCanon
  obtain ⟨prefixEvents, landed, prefixSteps, quiet, agreement⟩ :=
    LiftEntryAgree.entry_agree_all model.runtime st.core real lifted real.folded setting shape bifs
      input inLinks call process srcStart s boot hs safeFold
  have clean : LiftCleanEntry.CleanEntry srcStart := by
    obtain ⟨_, _, rfl⟩ := boot
    exact LiftCleanEntry.cleanEntry_initial _ _ _
  have exported : LiftCleanEntry.TabledEntry real.folded srcStart := by
    obtain ⟨_, exported, rfl⟩ := boot
    exact LiftCleanEntry.tabledEntry_boot real exported
  have covered := joinedCoveredSync_of_entry setting shape bifs clean exported safeFold safeCutFold agreement
  let mid := midHopSyncAt_of_relR_drain prefixSteps quiet covered (fun _ _ => trivial)
  refine nativeRefinesCut_source_closed_hdiv prod raw target witness st img drainPrefix
    run real.tailSites real.canonical linked' inLinks' hopt lowLinks call process s t
    valid runtimeLinked hs ht harch hprogP htbl hruntime hcode hf0Adm srcStart outer howedNil rel0
    hguard F mf rf hprog safeLow (fun _ _ => trivial) ?_ mid safe
  intro u v hrel hc
  exact hcsMid prefixEvents landed prefixSteps quiet covered hrel hc

/-- **End-to-end `NativeRefinesCut` directly from `FollowedProg` fields**, eliminating `F`, `mf`,
and `rf` via `FollowStubCut.follow_all_cut`, `StubRunCut.macroFactsCut_run`, and
`CutSelHopSync.runFactsRel_followed_cut`. -/
theorem nativeRefinesCut_of_followed_prog_weak
    {isa : Spec.Mach.LTS} {reds : RedsBackend isa.St}
    {model : NativeModel isa.St World} {obj : Image}
    {i : MachEvInst} {guard : MachEv.State World → Prop}
    (prod : Production) (raw : List (Slice Std.U8)) (target : Target)
    (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img : Image)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (run : CutStmtSync.CertifiedRunCutSync prod raw target witness st img)
    (real : RealLift st.core)
    {lifted : LiftSsaExt.Program} {input lowered : FullSsa.Program}
    (linked : LiftSsaExt.program st.core (linkExternal real.link) real.funTable = some lifted)
    (hlinkEq : real.link = model.link)
    (htableEq : real.funTable = some st.funIndex)
    (atoms : RuntimeAtomsAgree real.link.names model.runtime)
    (shape : LiftFamilySites.ProgramShape real.beam)
    (bifs : LiftVisibleExports.BifFirstExactN real.link real.link.names)
    (inLinks : Opt.Extracted.CoreToFullSsa.programExt st.core (linkExternal real.link)
      real.funTable = some input)
    (hopt : st.optimized = st.core)
    (lowLinks : Opt.Extracted.CoreToFullSsa.programExt (loweredProgram st.optimized st.low)
      (linkExternal model.link) (some st.funIndex) = some lowered)
    (call : Opt.FullPassSound.ExportedCall) (process : Process World) (s t : Point)
    (valid : call.ValidFor input)
    (runtimeLinked : input.RuntimeLinked model.runtime)
    (hs : call.entry input = some s) (ht : call.entry lowered = some t)
    {P : RouteB.Checker.CutWhole.WProg World}
    {row : MachEv.AbiRow} {sigs : SsaSym.Sigs} {cert : Sim.MachRel.Cert}
    (harch : P.arch = i.arch) (hprogP : P.prog = i.prog) (htbl : P.tbl = i.tbl World)
    (hruntime : P.runtime = model.runtime) (hcode : P.code = lowered)
    (hf0Adm : P.prog.f0Adm = CutStmtSync.commutesOf model.link.names)
    (hstat : ∀ cm ma pw, RouteB.Checker.WholeStep.ProgStat
      (RouteB.Checker.CutWholeBootRun.withProph P cm ma pw) i.abi row sigs)
    (ulens : ∀ L ∈ P.ulens, 0 < L) (hne : ∃ L, L ∈ P.ulens)
    (hX : RouteB.Checker.CutWholeBoot.BootX P i.abi cert)
    (hcert : ∀ g fc, cert.funcs g = some fc → g < P.nfun)
    {native : EventState isa.St World} {s0 : MachEv.State World}
    (srcStart : FullMachine.State World)
    (boot : SourceBoot real.canonical call process srcStart)
    (bP : RouteB.Checker.FollowRun.Boot P i.abi cert s0
      (FullMachine.State.initial t process call.args))
    (O : RouteB.Checker.FollowStubCut.RunsOweCut P i.abi drainPrefix row
      (FullMachine.State.initial t process call.args) s0)
    (safeCutW : ∀ τ : Traj (RouteB.Checker.CutWholeRuns.edgeW P i.abi) s0,
      RouteB.Checker.CutWholeSync.SafeFromWCut
        (RouteB.Checker.FollowRun.selfProg τ) i.abi
        (RouteB.Checker.FollowRun.selfRun τ) drainPrefix
        (FullMachine.State.initial t process call.args))
    (ap : RouteB.Checker.RecvTotal.RetApart P.arch)
    (live : ∀ {x}, guard x → RouteB.Checker.CutDead.LiveGuard P.arch i.abi P.prog P.tbl x)
    (outer : FirstHopI isa reds model obj i guard)
    (howedNil : ∀ {t' m owed}, outer.related t' m owed → owed = [])
    (rel0 : outer.related native s0 [])
    (hguard : ∀ {n tr s'}, RelSeg (MachEvStep i.arch i.abi i.prog (i.tbl World) model.runtime) s0 n tr s' → guard s')
    (hprog : ∀ trace reached, EventPath (stripEdge (NativeEdge isa reds model obj)) native trace reached →
      (∃ events next, stripEdge (NativeEdge isa reds model obj) reached events next) ∨
        (∃ last final, EventFinal model.abi.strip reached last final) ∨
        model.abi.strip.failStopAt reached.cpu ∨
        ∃ e, model.abi.strip.envEndAt reached.cpu reached.world e)
    (safeLow : SafeFromCut
      (addSyncEdge model.runtime (CutStmtSync.commutesOf model.link.names) drainPrefix
        (resumeStep (FullSsa.step model.runtime input)))
      (FullSsa.step model.runtime input) (FullMachine.State.initial s process call.args))
    (safe : SafeFromCut (sourceStepCutResumed model.runtime model.link.names drainPrefix real.canonical)
      (LiftGuard.sourceStep model.runtime real.canonical) srcStart)
    (safeCanon : SafeFrom (LiftGuard.sourceStep model.runtime real.canonical) srcStart)
    (safeCutFold : ∀ n tr s'',
      RelSeg (addSyncEdge model.runtime (CutStmtSync.commutesOf model.link.names) drainPrefix
        (resumeStep (LiftGuard.sourceStep model.runtime real.folded))) srcStart n tr s'' →
      LiftGuard.sourceStep model.runtime real.folded s'' ≠ .stuck)
    (hcsMid : ∀ (prefixEvents : Trace) (landed : FullMachine.State World)
      (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step model.runtime lifted)
        (FullMachine.State.initial s process call.args) prefixEvents landed)
      (quiet : eraseInternalEvents prefixEvents = [])
      (covered : @JoinedCoveredSync World model.runtime
        (CutStmtSync.commutesOf model.link.names) drainPrefix st.core real.progOf
        real.folded lifted srcStart landed
        (fun a b => @LiftMixed.StatesAgree World st.core real.progOf lifted a b ∨
          @LiftReceiveWait.WaitPair World model.runtime
            (LiftIndirect.foldClosureTails real.tailSites real.canonical) lifted st.core real.progOf a b)),
      ∀ {u v},
        (Classical.choice (LiftProjectStep.projectHopSync
          (commutes := CutStmtSync.commutesOf model.link.names) (drainPrefix := drainPrefix)
          model.runtime
          (show LiftSsaExt.program st.core (linkExternal model.link) (some st.funIndex) = some lifted by
            rwa [← hlinkEq, ← htableEq])
          (show Opt.Extracted.CoreToFullSsa.programExt st.core (linkExternal model.link)
              (some st.funIndex) = some input by
            rwa [← hlinkEq, ← htableEq])
          s process call.args)).hop.sim.related u v →
        AtSyncChain input u.currentModule u.frame.point.pc →
        @canSyncOfSyncWeak World model.runtime
          (CutStmtSync.commutesOf model.link.names) drainPrefix st.core real.progOf
          real.folded lifted
          srcStart (FullMachine.State.initial s process call.args) landed
          (fun a b => @LiftReceiveWait.WaitPair World model.runtime
            (LiftIndirect.foldClosureTails real.tailSites real.canonical) lifted st.core real.progOf a b)
          prefixEvents prefixSteps quiet covered v) :
    NativeRefinesCut
      (stripEdge (NativeEdge isa reds model obj))
      model.abi.strip
      native
      (sourceStepCutResumed model.runtime model.link.names drainPrefix real.canonical)
      (sourceDoneCut model.runtime real.canonical)
      (fun x tr x' => stripStep (LiftGuard.sourceStep model.runtime real.canonical) x = .blocked tr x')
      srcStart := by
  let R0 : SsaSym.W.Reads := SsaSym.W.Reads.ofState s0.m
  have hguardP : ∀ {n tr s'}, RelSeg (RouteB.Checker.CutWholeRuns.edgeW P i.abi) s0 n tr s' → guard s' := by
    intro n tr s' seg
    rw [RouteB.Checker.CutWholeRuns.edgeW, harch, hprogP, htbl, hruntime] at seg
    exact hguard seg
  let F := fun τ => RouteB.Checker.FollowStubCut.follow_all_cut R0 hstat ulens hne hX hcert bP O safeCutW τ
  let mf := fun τ => RouteB.Checker.StubRunCut.macroFactsCut_run R0 hstat ulens hne hX hcert bP O safeCutW τ
  have rfP := CutSelHopSync.runFactsRel_followed_cut R0 hstat ulens hne hX hcert bP O safeCutW ap hguardP live
  have rf : RunFactsRel
      (MachEvStep i.arch i.abi i.prog (i.tbl World) model.runtime)
      (Ends i.arch i.abi i.prog (i.tbl World))
      (lowCut model.runtime (CutStmtSync.commutesOf model.link.names) drainPrefix lowered)
      (fun x last final => CutCompose.low model.runtime lowered x = .done last final)
      (fun x => CutCompose.low model.runtime lowered x = .stuck)
      guard (MidStop i.arch i.abi i.prog (i.tbl World)) s0
      (FullMachine.State.initial t process call.args) := by
    have hf0I : i.prog.f0Adm = CutStmtSync.commutesOf model.link.names := by
      rwa [← hprogP]
    simpa only [RouteB.Checker.CutWholeRuns.edgeW, harch, hprogP, htbl, hruntime, hcode, hf0I] using rfP
  exact nativeRefinesCut_source_closed_hdiv_weak prod raw target witness st img drainPrefix
    run real linked hlinkEq htableEq atoms shape bifs inLinks hopt lowLinks call process s t
    valid runtimeLinked hs ht harch hprogP htbl hruntime hcode hf0Adm srcStart boot outer howedNil rel0
    hguard F mf rf hprog safeLow safe safeCanon safeCutFold hcsMid

/-- `FullMachine.unwind` returning `.done` never reads or writes `process.mailbox` or
`process.world`, so it is preserved identically under `drainProc`. -/
theorem unwind_done_drain
    {proc : Process World} {exc : Exception} {fr : FullMachine.Frame}
    {stk : List FullMachine.Continuation} {ev : Trace} {final : Final}
    {pending : List (Bool × FullVal)} {w' : World}
    (hdone : FullMachine.unwind proc exc fr stk = .done ev final) :
    FullMachine.unwind (drainProc proc pending w') exc fr stk = .done ev final := by
  induction stk generalizing fr with
  | nil =>
    cases hh : fr.handlers with
    | nil => simpa [FullMachine.unwind, hh, drainProc] using hdone
    | cons h hs => simp [FullMachine.unwind, hh] at hdone
  | cons cont rest ih =>
    cases hh : fr.handlers with
    | cons h hs => simp [FullMachine.unwind, hh] at hdone
    | nil =>
      simp only [FullMachine.unwind, hh] at hdone ⊢
      cases hc : cont.callHandler with
      | some _ => simp [hc] at hdone
      | none => simp only [hc] at hdone ⊢; exact ih hdone

/-- `FullMachine.unwind` never produces `.stuck` (it either pops a handler or exits). -/
theorem unwind_stuck_drain
    {proc : Process World} {exc : Exception} {fr : FullMachine.Frame}
    {stk : List FullMachine.Continuation}
    {pending : List (Bool × FullVal)} {w' : World}
    (hstuck : FullMachine.unwind proc exc fr stk = .stuck) :
    FullMachine.unwind (drainProc proc pending w') exc fr stk = .stuck := by
  induction stk generalizing fr with
  | nil =>
    cases hh : fr.handlers with
    | nil => simp [FullMachine.unwind, hh] at hstuck
    | cons h hs => simp [FullMachine.unwind, hh] at hstuck
  | cons cont rest ih =>
    cases hh : fr.handlers with
    | cons h hs => simp [FullMachine.unwind, hh] at hstuck
    | nil =>
      simp only [FullMachine.unwind, hh] at hstuck ⊢
      cases hc : cont.callHandler with
      | some _ => simp [hc] at hstuck
      | none => simp only [hc] at hstuck ⊢; exact ih hstuck

/-- `FullMachine.returnValues` returning `.done` is preserved identically under `drainState`. -/
theorem returnValues_done_drain
    {s : FullMachine.State World} {vs : List FullVal} {ev : Trace} {final : Final}
    {pending : List (Bool × FullVal)} {w' : World}
    (hdone : FullMachine.returnValues s vs = .done ev final) :
    FullMachine.returnValues (drainState s pending w') vs = .done ev final := by
  cases hs : s.stack with
  | nil =>
    cases vs with
    | nil => simp [FullMachine.returnValues, hs] at hdone
    | cons v rest =>
      cases rest with
      | nil => simpa [FullMachine.returnValues, hs, drainState, drainProc] using hdone
      | cons _ _ => simp [FullMachine.returnValues, hs] at hdone
  | cons cont rest =>
    unfold FullMachine.returnValues at hdone ⊢
    dsimp only [drainState]
    rw [hs] at hdone ⊢
    cases hw : cont.frame.regs.writeMany (cont.workerDsts.getD [cont.dst]) vs <;>
      simp [drainState, hw] at hdone ⊢

/-- `FullMachine.returnValues` returning `.stuck` is preserved identically under `drainState`. -/
theorem returnValues_stuck_drain
    {s : FullMachine.State World} {vs : List FullVal}
    {pending : List (Bool × FullVal)} {w' : World}
    (hstuck : FullMachine.returnValues s vs = .stuck) :
    FullMachine.returnValues (drainState s pending w') vs = .stuck := by
  cases hs : s.stack with
  | nil =>
    cases vs with
    | nil => simp [FullMachine.returnValues, hs, drainState]
    | cons v rest =>
      cases rest with
      | nil => simp [FullMachine.returnValues, hs] at hstuck
      | cons _ _ => simp [FullMachine.returnValues, hs, drainState]
  | cons cont rest =>
    unfold FullMachine.returnValues at hstuck ⊢
    dsimp only [drainState]
    rw [hs] at hstuck ⊢
    cases hw : cont.frame.regs.writeMany (cont.workerDsts.getD [cont.dst]) vs <;>
      simp [drainState, hw] at hstuck ⊢

/-- `FullMachine.invokeResolved` returning `.done` is preserved identically under `drainState`
whenever any `.builtin` `callBif` commutes with `drainProc`. -/
theorem invokeResolved_done_drain_of_bif
    {runtime : Runtime World} {exports : FullMachine.Exports}
    {s : FullMachine.State World} {modAtom funAtom : Nat}
    {args : List FullVal} {mode : FullMachine.CallMode} {ev : Trace} {final : Final}
    {pending : List (Bool × FullVal)} {w' : World}
    (hbif : ∀ (out : Spec.BifOutcome) (proc : Process World) (tr : Trace),
      exports modAtom funAtom args.length = .builtin →
      runtime.callBif s.process s.currentModule modAtom funAtom args = (out, proc, tr) →
      runtime.callBif (drainState s pending w').process s.currentModule modAtom funAtom args =
        (out, { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending }, tr))
    (hdone : FullMachine.invokeResolved runtime exports s modAtom funAtom args mode = .done ev final) :
    FullMachine.invokeResolved runtime exports (drainState s pending w')
      modAtom funAtom args mode = .done ev final := by
  unfold FullMachine.invokeResolved at hdone ⊢
  cases hexp : exports modAtom funAtom args.length with
  | function pc =>
    simp only [hexp, FullMachine.enterCall, drainState] at hdone ⊢
    cases mode <;> simp at hdone <;>
      (cases hst : s.stack <;> simp [hst] at hdone)
  | undefined =>
    simp only [hexp, FullMachine.State.raise] at hdone ⊢
    exact unwind_done_drain hdone
  | builtin =>
    simp only [hexp, show (drainState s pending w').currentModule = s.currentModule from rfl] at hdone ⊢
    cases hc : runtime.callBif s.process s.currentModule modAtom funAtom args with
    | mk out rest =>
      rcases rest with ⟨proc, tr⟩
      have hcD := hbif out proc tr hexp hc
      rw [hc] at hdone
      rw [hcD]
      dsimp only at hdone ⊢
      cases out with
      | returned val =>
        cases mode with
        | tail =>
          simp only [FullMachine.returnCall, FullMachine.returnValue] at hdone ⊢
          cases hst : s.stack with
          | nil =>
            simpa [FullMachine.returnValues, hst, TracedStep.prepend, drainState, drainProc] using hdone
          | cons cont rest =>
            simp only [FullMachine.returnValues, hst, TracedStep.prepend, drainState] at hdone ⊢
            cases hw : cont.frame.regs.writeMany (cont.workerDsts.getD [cont.dst]) [val] <;>
              simp [hw] at hdone
        | keep =>
          simp only [FullMachine.returnCall, TracedStep.prepend] at hdone ⊢
          cases hst : s.stack <;> simp [hst] at hdone
        | keepMany dsts =>
          cases dsts with
          | nil => simp [FullMachine.returnCall, TracedStep.prepend] at hdone
          | cons d ds =>
            cases ds <;> simp [FullMachine.returnCall, TracedStep.prepend] at hdone
      | raised exc =>
        simp only [FullMachine.State.raise, TracedStep.prepend] at hdone ⊢
        cases hres : FullMachine.unwind proc exc s.frame s.stack with
        | next ev' s' => simp [hres] at hdone
        | blocked ev' s' => simp [hres] at hdone
        | stuck => simp [hres] at hdone
        | done ev' final' =>
          have hresD := unwind_done_drain (pending := pending) (w' := w') hres
          rw [hres] at hdone
          rw [show { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending } =
            drainProc proc pending w' from rfl]
          dsimp only [drainState]
          rw [hresD]
          exact hdone

/-- `FullMachine.invokeResolved` returning `.stuck` is preserved identically under `drainState`
whenever any `.builtin` `callBif` commutes with `drainProc`. -/
theorem invokeResolved_stuck_drain_of_bif
    {runtime : Runtime World} {exports : FullMachine.Exports}
    {s : FullMachine.State World} {modAtom funAtom : Nat}
    {args : List FullVal} {mode : FullMachine.CallMode}
    {pending : List (Bool × FullVal)} {w' : World}
    (hbif : ∀ (out : Spec.BifOutcome) (proc : Process World) (tr : Trace),
      exports modAtom funAtom args.length = .builtin →
      runtime.callBif s.process s.currentModule modAtom funAtom args = (out, proc, tr) →
      runtime.callBif (drainState s pending w').process s.currentModule modAtom funAtom args =
        (out, { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending }, tr))
    (hstuck : FullMachine.invokeResolved runtime exports s modAtom funAtom args mode = .stuck) :
    FullMachine.invokeResolved runtime exports (drainState s pending w')
      modAtom funAtom args mode = .stuck := by
  unfold FullMachine.invokeResolved at hstuck ⊢
  cases hexp : exports modAtom funAtom args.length with
  | function pc =>
    simp only [hexp, FullMachine.enterCall, drainState] at hstuck ⊢
    cases mode <;> simp at hstuck ⊢ <;>
      (cases hst : s.stack <;> simp [hst] at hstuck ⊢)
  | undefined =>
    simp only [hexp, FullMachine.State.raise] at hstuck ⊢
    exact unwind_stuck_drain hstuck
  | builtin =>
    simp only [hexp, show (drainState s pending w').currentModule = s.currentModule from rfl] at hstuck ⊢
    cases hc : runtime.callBif s.process s.currentModule modAtom funAtom args with
    | mk out rest =>
      rcases rest with ⟨proc, tr⟩
      have hcD := hbif out proc tr hexp hc
      rw [hc] at hstuck
      rw [hcD]
      dsimp only at hstuck ⊢
      cases out with
      | returned val =>
        cases mode with
        | tail =>
          simp only [FullMachine.returnCall, FullMachine.returnValue] at hstuck ⊢
          exact by
            cases hst : s.stack with
            | nil => simp [FullMachine.returnValues, hst, TracedStep.prepend] at hstuck
            | cons cont rest =>
              simp only [FullMachine.returnValues, hst, TracedStep.prepend, drainState] at hstuck ⊢
              cases hw : cont.frame.regs.writeMany (cont.workerDsts.getD [cont.dst]) [val] <;>
                simp [hw] at hstuck ⊢
        | keep dst =>
          simp only [FullMachine.returnCall, TracedStep.prepend] at hstuck ⊢
          cases hstuck
        | keepMany dsts =>
          cases dsts with
          | nil => simp [FullMachine.returnCall, TracedStep.prepend]
          | cons d ds =>
            cases ds <;> simp [FullMachine.returnCall, TracedStep.prepend] at hstuck ⊢
      | raised exc =>
        simp only [FullMachine.State.raise, TracedStep.prepend] at hstuck ⊢
        cases hres : FullMachine.unwind proc exc s.frame s.stack with
        | next ev' s' => simp [hres] at hstuck
        | blocked ev' s' => simp [hres] at hstuck
        | done ev' final' => simp [hres] at hstuck
        | stuck =>
          have hresD := unwind_stuck_drain (pending := pending) (w' := w') hres
          rw [hres] at hstuck
          rw [show { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending } =
            drainProc proc pending w' from rfl]
          dsimp only [drainState]
          rw [hresD]

/-- **`.stop` closure for `.stuck` and `.done` endpoints** (no `WaitPair` / `.blocked` branch),
combining `stopMatch_drain_of_commute` with `relR_stop_drain_of_commute`. -/
theorem relR_stop_drain_of_no_blocked
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {start booted landed s t atEnd : FullMachine.State World}
    {prefixEvents setup : Trace} {r : Nat}
    {pending : List (Bool × FullVal)} {w' : World}
    (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted)
      booted prefixEvents landed)
    (quiet : eraseInternalEvents prefixEvents = [])
    (covered : JoinedCoveredSync runtime commutes drainPrefix core folded lifted start landed
      (fun a b => LiftMixed.StatesAgree core lifted a b ∨
        LiftReceiveWait.WaitPair runtime folded lifted core a b))
    (prelude : Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted) t r setup atEnd)
    (hq : eraseInternalEvents setup = [])
    (noNext : ∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s')
    (noNextD : ∀ events s',
      LiftGuard.sourceStep runtime folded (drainState s pending w') ≠ .next events s')
    (htgtComm : ∀ x y ev, LiftSsaExt.step runtime lifted x = .next ev y →
      LiftSsaExt.step runtime lifted (drainState x pending w') =
        .next ev (drainState y pending w') ∧
      y.process.pid = x.process.pid ∧
      y.process.world = x.process.world)
    (hmatch : LiftResumable.StopMatch (resumableSyncOf prefixSteps quiet covered)
      (LiftGuard.sourceStep runtime folded s)
      (LiftSsaExt.step runtime lifted atEnd))
    (hnotBlock : ∀ ev sw, LiftGuard.sourceStep runtime folded s ≠ .blocked ev sw)
    (hstuckS : LiftGuard.sourceStep runtime folded s = .stuck →
      LiftGuard.sourceStep runtime folded (drainState s pending w') = .stuck)
    (hstuckT : LiftSsaExt.step runtime lifted atEnd = .stuck →
      LiftSsaExt.step runtime lifted (drainState atEnd pending w') = .stuck)
    (hdoneS : ∀ ev f, LiftGuard.sourceStep runtime folded s = .done ev f →
      LiftGuard.sourceStep runtime folded (drainState s pending w') = .done ev f)
    (hdoneT : ∀ ev f, LiftSsaExt.step runtime lifted atEnd = .done ev f →
      LiftSsaExt.step runtime lifted (drainState atEnd pending w') = .done ev f)
    (hpidEnd : atEnd.process.pid = s.process.pid)
    (hworldEnd : atEnd.process.world = s.process.world)
    (hsync : SyncStep runtime s.process.pid commutes drainPrefix s.process.world pending w') :
    t.process.pid = s.process.pid ∧
    t.process.world = s.process.world ∧
    LiftResumable.RelR (resumableSyncOf prefixSteps quiet covered)
      r (drainState t pending w') (drainState s pending w') := by
  have hmatchD : LiftResumable.StopMatch (resumableSyncOf prefixSteps quiet covered)
      (LiftGuard.sourceStep runtime folded (drainState s pending w'))
      (LiftSsaExt.step runtime lifted (drainState atEnd pending w')) := by
    unfold LiftResumable.StopMatch at hmatch ⊢
    cases hs : LiftGuard.sourceStep runtime folded s <;>
      cases ht : LiftSsaExt.step runtime lifted atEnd <;>
      rw [hs, ht] at hmatch
    all_goals
      first
      | exact hmatch.elim
      | (rw [hstuckS hs, hstuckT ht]; trivial)
      | (rw [hdoneS _ _ hs, hdoneT _ _ ht]; exact hmatch)
      | exact absurd hs (hnotBlock _ _)
  exact relR_stop_drain_of_commute prelude hq noNextD htgtComm hmatchD hpidEnd hworldEnd

/-- **Minimal `canSyncOfSyncWeak` builder for `hcsMid`** with `.blocked` ruled out by
`not_waitPair_of_atSyncChain_project` and `RelR.pre` split into `k = 0` (`relR_pre_zero_drain`)
and `k > 0` (`relR_pre_resumableSyncOf_of_nonquiet_next`, zero BIF commutation needed). -/
theorem canSyncOfSyncWeak_of_drain_cases_no_blocked
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {start booted landed t : FullMachine.State World}
    {prefixEvents : Trace}
    (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted)
      booted prefixEvents landed)
    (quiet : eraseInternalEvents prefixEvents = [])
    (covered : JoinedCoveredSync runtime commutes drainPrefix core folded lifted start landed
      (fun a b => LiftMixed.StatesAgree core lifted a b ∨
        LiftReceiveWait.WaitPair runtime folded lifted core a b))
    (hagree : ∀ {s}, (resumableSyncOf prefixSteps quiet covered).simulation.related t s →
      t.process.pid = s.process.pid ∧ t.process.world = s.process.world)
    (hcases : ∀ {s r pending w'},
      LiftResumable.RelR (resumableSyncOf prefixSteps quiet covered) r t s →
      SyncStep runtime s.process.pid commutes drainPrefix s.process.world pending w' →
      (∀ {s0 t0 s' t' events raw n j},
        LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered) s0 t0 →
        LiftResumable.Span (runtime := runtime) (source := folded) (target := lifted)
          s0 t0 s' t' events raw n j →
        t = t0 → s = s0 →
        ¬ LiftReceiveWait.WaitPair runtime folded lifted core s0 t0 ∧
        ¬ (s0 = start ∧ t0 = booted)) ∧
      (∀ {s0 t0 s' t' events raw pre n j k},
        LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered) s0 t0 →
        LiftResumable.Span (runtime := runtime) (source := folded) (target := lifted)
          s0 t0 s' t' events raw n j →
        0 < k → k ≤ j →
        Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted) t0 k pre t →
        ¬ LiftReceiveWait.WaitPair runtime folded lifted core s0 t0 ∧
        ¬ (s0 = start ∧ t0 = booted) ∧
        ∃ eventsD s'D,
          LiftGuard.sourceStep runtime folded (drainState s0 pending w') = .next eventsD s'D ∧
          eraseInternalEvents eventsD ≠ [] ∧
          (t.process.pid = t0.process.pid ∧ t.process.world = t0.process.world) ∧
          Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted)
            (drainState t0 pending w') k pre (drainState t pending w') ∧
          (∀ {nD rawD t'D},
            Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted)
              (drainState t0 pending w') nD rawD t'D →
            eraseInternalEvents rawD = eraseInternalEvents eventsD →
            k ≤ nD)) ∧
      ((∀ x y ev, LiftSsaExt.step runtime lifted x = .next ev y →
          LiftSsaExt.step runtime lifted (drainState x pending w') =
            .next ev (drainState y pending w') ∧
          y.process.pid = x.process.pid ∧
          y.process.world = x.process.world) ∧
        (∀ x y ev, LiftGuard.sourceStep runtime folded x = .next ev y →
          LiftGuard.sourceStep runtime folded (drainState x pending w') =
            .next ev (drainState y pending w') ∧
          y.process.pid = x.process.pid ∧
          y.process.world = x.process.world) ∧
        (∀ {a b}, LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered) a b →
          LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered)
            (drainState a pending w') (drainState b pending w') ∧
          b.process.pid = a.process.pid ∧
          b.process.world = a.process.world) ∧
        (∀ {s0 atEnd},
          (∀ events s', LiftGuard.sourceStep runtime folded s0 ≠ .next events s') →
          (∀ events s',
            LiftGuard.sourceStep runtime folded (drainState s0 pending w') ≠ .next events s') ∧
          (∀ ev sw, LiftGuard.sourceStep runtime folded s0 ≠ .blocked ev sw) ∧
          (LiftGuard.sourceStep runtime folded s0 = .stuck →
            LiftGuard.sourceStep runtime folded (drainState s0 pending w') = .stuck) ∧
          (LiftSsaExt.step runtime lifted atEnd = .stuck →
            LiftSsaExt.step runtime lifted (drainState atEnd pending w') = .stuck) ∧
          (∀ ev f, LiftGuard.sourceStep runtime folded s0 = .done ev f →
            LiftGuard.sourceStep runtime folded (drainState s0 pending w') = .done ev f) ∧
          (∀ ev f, LiftSsaExt.step runtime lifted atEnd = .done ev f →
            LiftSsaExt.step runtime lifted (drainState atEnd pending w') = .done ev f) ∧
          atEnd.process.pid = s0.process.pid ∧
          atEnd.process.world = s0.process.world))) :
    canSyncOfSyncWeak prefixSteps quiet covered t := by
  intro s hrel
  obtain ⟨hp, hw⟩ := hagree hrel
  obtain ⟨r, hr⟩ := hrel
  refine ⟨hp, hw, fun pending w' hsync => ?_⟩
  obtain ⟨hpre0, hpreP, htgt, hsrc, hpair, hstop⟩ := hcases hr hsync
  cases hr with
  | @pre s0 t0 s' t' _ events raw pre n j k pair0 _ span hk pref =>
    rcases Nat.eq_zero_or_pos k with hk0 | hpos
    · subst hk0
      cases pref
      obtain ⟨hnw, hnb⟩ := hpre0 pair0 span rfl rfl
      exact (relR_pre_zero_drain prefixSteps quiet covered pair0 (.nil _) hnw hnb).2.2
        pending w' hsync
    · obtain ⟨hnw, hnb, eventsD, s'D, hsrcD, hneD, hpw, hpreD, hkn⟩ :=
        hpreP pair0 span hpos hk pref
      exact (relR_pre_resumableSyncOf_of_nonquiet_next prefixSteps quiet covered
        pair0 hnw hnb hsync hsrcD hneD hpw hpreD (span.before hk pref) hkn).2.2
  | @post s0 t0 s' t' _ events raw pre n j k r0 span hjk hk pref tail =>
    have hstop' : ∀ {s0 t0 atEnd setup r0},
        (∀ events s', LiftGuard.sourceStep runtime folded s0 ≠ .next events s') →
        Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted)
          (drainState t0 pending w') r0 setup (drainState atEnd pending w') →
        eraseInternalEvents setup = [] →
        LiftResumable.StopMatch (resumableSyncOf prefixSteps quiet covered)
          (LiftGuard.sourceStep runtime folded s0)
          (LiftSsaExt.step runtime lifted atEnd) →
        (∀ events s',
          LiftGuard.sourceStep runtime folded (drainState s0 pending w') ≠ .next events s') ∧
        LiftResumable.StopMatch (resumableSyncOf prefixSteps quiet covered)
          (LiftGuard.sourceStep runtime folded (drainState s0 pending w'))
          (LiftSsaExt.step runtime lifted (drainState atEnd pending w')) ∧
        atEnd.process.pid = s0.process.pid ∧
        atEnd.process.world = s0.process.world := by
      intro s0' t0' atEnd' setup' r0' noNext' _ _ hmatch'
      obtain ⟨noNextD', hnb', hss', hst', hds', hdt', hpe', hwe'⟩ := hstop noNext'
      refine ⟨noNextD', ?_, hpe', hwe'⟩
      unfold LiftResumable.StopMatch at hmatch' ⊢
      cases hs0 : LiftGuard.sourceStep runtime folded s0' <;>
        cases ht0 : LiftSsaExt.step runtime lifted atEnd' <;>
        rw [hs0, ht0] at hmatch'
      all_goals
        first
        | exact hmatch'.elim
        | (rw [hss' hs0, hst' ht0]; trivial)
        | (rw [hds' _ _ hs0, hdt' _ _ ht0]; exact hmatch')
        | exact absurd hs0 (hnb' _ _)
    exact (relR_drain_of_commute_closed htgt hsrc hpair hstop'
      (.post span hjk hk pref tail)).2.2
  | @stop _ _ atEnd setup r0 noNext prelude hq hmatch =>
    obtain ⟨noNextD, hnb, hss, hst, hds, hdt, hpe, hwe⟩ := hstop noNext
    exact ⟨_, (relR_stop_drain_of_no_blocked prefixSteps quiet covered prelude hq noNext noNextD
      htgt hmatch hnb hss hst hds hdt hpe hwe hsync).2.2⟩
  | @erased _ s' _ events pair hsrc0 hq pair' hrank =>
    obtain ⟨pD, _, _⟩ := hpair pair
    obtain ⟨p'D, _, _⟩ := hpair pair'
    obtain ⟨hsrcD, _, _⟩ := hsrc _ _ _ hsrc0
    exact ⟨0, .erased pD hsrcD hq p'D (by simpa only [sourceRank_drainState] using hrank)⟩

/-- Any `Segment step a k tr b` whose steps preserve `process.pid` and `process.world` yields
`b.process.pid = a.process.pid` and `b.process.world = a.process.world`. -/
theorem pid_world_of_segment
    {step : FullMachine.State World → TracedStep (FullMachine.State World)}
    {a b : FullMachine.State World} {k : Nat} {tr : Trace}
    (seg : Opt.FullPassSound.Segment step a k tr b)
    (hstep : ∀ x y ev, step x = .next ev y →
      y.process.pid = x.process.pid ∧ y.process.world = x.process.world) :
    b.process.pid = a.process.pid ∧ b.process.world = a.process.world := by
  induction seg with
  | nil _ => exact ⟨rfl, rfl⟩
  | @cons x ev y z m tl h1 _ ih =>
    have ⟨hp1, hw1⟩ := hstep x y ev h1
    exact ⟨ih.1.trans hp1, ih.2.trans hw1⟩

/-- **`hagree` helper for `canSyncOfSyncWeak_of_drain_cases_no_blocked`**: derives
`t.process.pid = s.process.pid ∧ t.process.world = s.process.world` for any `RelR` pair from
boundary `Pair` agreement and `pid`/`world` preservation along the quiet `Segment`. -/
theorem pid_world_of_relR_of_quiet
    {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {rc : LiftResumable.ResumableCoverage core runtime folded lifted}
    {r : Nat} {t s : FullMachine.State World}
    (hrel : LiftResumable.RelR rc r t s)
    (hpairPW : ∀ {a b}, LiftResumable.Pair rc a b →
      b.process.pid = a.process.pid ∧ b.process.world = a.process.world)
    (htgtPW : ∀ x y ev, LiftSsaExt.step runtime lifted x = .next ev y →
      y.process.pid = x.process.pid ∧ y.process.world = x.process.world)
    (hsrcPW : ∀ x y ev, LiftGuard.sourceStep runtime folded x = .next ev y →
      y.process.pid = x.process.pid ∧ y.process.world = x.process.world)
    (hstopPW : ∀ {s0 atEnd},
      (∀ events s', LiftGuard.sourceStep runtime folded s0 ≠ .next events s') →
      LiftResumable.StopMatch rc
        (LiftGuard.sourceStep runtime folded s0)
        (LiftSsaExt.step runtime lifted atEnd) →
      atEnd.process.pid = s0.process.pid ∧ atEnd.process.world = s0.process.world) :
    t.process.pid = s.process.pid ∧ t.process.world = s.process.world := by
  induction hrel with
  | @pre s0 t0 s' t' _ events raw pre n j k pair0 _ span hk pref =>
    have ⟨hp0, hw0⟩ := hpairPW pair0
    have ⟨hpt, hwt⟩ := pid_world_of_segment pref htgtPW
    exact ⟨hpt.trans hp0, hwt.trans hw0⟩
  | @post s0 t0 s' t' _ events raw pre n j k r0 span hjk hk pref _ ih =>
    have ⟨hpt, hwt⟩ := pid_world_of_segment pref htgtPW
    have ⟨hsegP, hsegW⟩ := pid_world_of_segment span.segment htgtPW
    have ⟨hsrcP, hsrcW⟩ := hsrcPW s0 s' events span.sourceStep
    exact ⟨by rw [hpt, ← hsegP, ih.1, hsrcP], by rw [hwt, ← hsegW, ih.2, hsrcW]⟩
  | @stop s0 _ atEnd setup r0 noNext prelude _ hmatch =>
    have ⟨hpt, hwt⟩ := pid_world_of_segment prelude htgtPW
    have ⟨hpEnd, hwEnd⟩ := hstopPW noNext hmatch
    exact ⟨by rw [← hpt, hpEnd], by rw [← hwt, hwEnd]⟩
  | @erased _ _ _ _ pair _ _ _ _ =>
    exact hpairPW pair

/-- `PairsSync` pairs outside `WaitPair` share `process.pid` and `process.world`, **including**
the boot pair `(start, booted)` (via `pid_world_of_segment` along the quiet entry `prefixSteps`). -/
theorem pid_world_of_pairsSync_no_wait
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {start booted landed s t : FullMachine.State World}
    {prefixEvents : Trace}
    (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted)
      booted prefixEvents landed)
    (quiet : eraseInternalEvents prefixEvents = [])
    (covered : JoinedCoveredSync runtime commutes drainPrefix core folded lifted start landed
      (fun a b => LiftMixed.StatesAgree core lifted a b ∨
        LiftReceiveWait.WaitPair runtime folded lifted core a b))
    (hp : PairsSync runtime commutes drainPrefix lifted start booted landed
      (fun a b => LiftMixed.StatesAgree core lifted a b ∨
        LiftReceiveWait.WaitPair runtime folded lifted core a b) s t)
    (hnotWait : ¬ LiftReceiveWait.WaitPair runtime folded lifted core s t)
    (hinitAgree : LiftMixed.StatesAgree core lifted start landed)
    (htgtPW : ∀ x y ev, LiftSsaExt.step runtime lifted x = .next ev y →
      y.process.pid = x.process.pid ∧ y.process.world = x.process.world) :
    t.process.pid = s.process.pid ∧ t.process.world = s.process.world := by
  rcases hp with ⟨hagree | hwait, _⟩ | ⟨rfl, rfl⟩
  · exact ⟨(statesAgree_pid_eq hagree).symm, (statesAgree_world_eq hagree).symm⟩
  · exact absurd hwait hnotWait
  · have hstepsPW : ∀ {a b : FullMachine.State World} {tr : Trace},
        Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted) a tr b →
        b.process.pid = a.process.pid ∧ b.process.world = a.process.world := by
      intro a b tr hs
      induction hs with
      | refl => exact ⟨rfl, rfl⟩
      | @next x y z head _ h1 _ ih =>
        have ⟨hp1, hw1⟩ := htgtPW x y head h1
        exact ⟨ih.1.trans hp1, ih.2.trans hw1⟩
    have _ := quiet
    have _ := covered
    have ⟨hpl, hwl⟩ := hstepsPW prefixSteps
    exact ⟨by rw [← hpl, statesAgree_pid_eq hinitAgree],
           by rw [← hwl, statesAgree_world_eq hinitAgree]⟩

/-- Direct `LiftResumable.Pair` wrapper around `pid_world_of_pairsSync_no_wait`, discharging
`hpairPW` in `pid_world_of_relR_of_quiet` (including at the boot pair `(start, booted)`). -/
theorem pid_world_of_pair_resumableSyncOf_no_wait
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {start booted landed s t : FullMachine.State World}
    {prefixEvents : Trace}
    (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted)
      booted prefixEvents landed)
    (quiet : eraseInternalEvents prefixEvents = [])
    (covered : JoinedCoveredSync runtime commutes drainPrefix core folded lifted start landed
      (fun a b => LiftMixed.StatesAgree core lifted a b ∨
        LiftReceiveWait.WaitPair runtime folded lifted core a b))
    (hp : LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered) s t)
    (hnotWait : ¬ LiftReceiveWait.WaitPair runtime folded lifted core s t)
    (hinitAgree : LiftMixed.StatesAgree core lifted start landed)
    (htgtPW : ∀ x y ev, LiftSsaExt.step runtime lifted x = .next ev y →
      y.process.pid = x.process.pid ∧ y.process.world = x.process.world) :
    t.process.pid = s.process.pid ∧ t.process.world = s.process.world := by
  obtain ⟨_, _, _, _, _, hrel⟩ := hp
  exact pid_world_of_pairsSync_no_wait prefixSteps quiet covered hrel hnotWait hinitAgree htgtPW

/-- **`canSyncOfSyncWeak` builder with `hagree` completely discharged** via
`pid_world_of_relR_of_quiet` + `pid_world_of_pair_resumableSyncOf_no_wait`. -/
theorem canSyncOfSyncWeak_of_drain_cases_closed
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {start booted landed t : FullMachine.State World}
    {prefixEvents : Trace}
    (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted)
      booted prefixEvents landed)
    (quiet : eraseInternalEvents prefixEvents = [])
    (covered : JoinedCoveredSync runtime commutes drainPrefix core folded lifted start landed
      (fun a b => LiftMixed.StatesAgree core lifted a b ∨
        LiftReceiveWait.WaitPair runtime folded lifted core a b))
    (hinitAgree : LiftMixed.StatesAgree core lifted start landed)
    (hpairNoWait : ∀ {a b}, LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered) a b →
      ¬ LiftReceiveWait.WaitPair runtime folded lifted core a b)
    (htgtPW : ∀ x y ev, LiftSsaExt.step runtime lifted x = .next ev y →
      y.process.pid = x.process.pid ∧ y.process.world = x.process.world)
    (hsrcPW : ∀ x y ev, LiftGuard.sourceStep runtime folded x = .next ev y →
      y.process.pid = x.process.pid ∧ y.process.world = x.process.world)
    (hstopPW : ∀ {s0 atEnd},
      (∀ events s', LiftGuard.sourceStep runtime folded s0 ≠ .next events s') →
      LiftResumable.StopMatch (resumableSyncOf prefixSteps quiet covered)
        (LiftGuard.sourceStep runtime folded s0)
        (LiftSsaExt.step runtime lifted atEnd) →
      atEnd.process.pid = s0.process.pid ∧ atEnd.process.world = s0.process.world)
    (hcases : ∀ {s r pending w'},
      LiftResumable.RelR (resumableSyncOf prefixSteps quiet covered) r t s →
      SyncStep runtime s.process.pid commutes drainPrefix s.process.world pending w' →
      (∀ {s0 t0 s' t' events raw n j},
        LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered) s0 t0 →
        LiftResumable.Span (runtime := runtime) (source := folded) (target := lifted)
          s0 t0 s' t' events raw n j →
        t = t0 → s = s0 →
        ¬ LiftReceiveWait.WaitPair runtime folded lifted core s0 t0 ∧
        ¬ (s0 = start ∧ t0 = booted)) ∧
      (∀ {s0 t0 s' t' events raw pre n j k},
        LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered) s0 t0 →
        LiftResumable.Span (runtime := runtime) (source := folded) (target := lifted)
          s0 t0 s' t' events raw n j →
        0 < k → k ≤ j →
        Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted) t0 k pre t →
        ¬ LiftReceiveWait.WaitPair runtime folded lifted core s0 t0 ∧
        ¬ (s0 = start ∧ t0 = booted) ∧
        ∃ eventsD s'D,
          LiftGuard.sourceStep runtime folded (drainState s0 pending w') = .next eventsD s'D ∧
          eraseInternalEvents eventsD ≠ [] ∧
          (t.process.pid = t0.process.pid ∧ t.process.world = t0.process.world) ∧
          Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted)
            (drainState t0 pending w') k pre (drainState t pending w') ∧
          (∀ {nD rawD t'D},
            Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted)
              (drainState t0 pending w') nD rawD t'D →
            eraseInternalEvents rawD = eraseInternalEvents eventsD →
            k ≤ nD)) ∧
      ((∀ x y ev, LiftSsaExt.step runtime lifted x = .next ev y →
          LiftSsaExt.step runtime lifted (drainState x pending w') =
            .next ev (drainState y pending w') ∧
          y.process.pid = x.process.pid ∧
          y.process.world = x.process.world) ∧
        (∀ x y ev, LiftGuard.sourceStep runtime folded x = .next ev y →
          LiftGuard.sourceStep runtime folded (drainState x pending w') =
            .next ev (drainState y pending w') ∧
          y.process.pid = x.process.pid ∧
          y.process.world = x.process.world) ∧
        (∀ {a b}, LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered) a b →
          LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered)
            (drainState a pending w') (drainState b pending w') ∧
          b.process.pid = a.process.pid ∧
          b.process.world = a.process.world) ∧
        (∀ {s0 atEnd},
          (∀ events s', LiftGuard.sourceStep runtime folded s0 ≠ .next events s') →
          (∀ events s',
            LiftGuard.sourceStep runtime folded (drainState s0 pending w') ≠ .next events s') ∧
          (∀ ev sw, LiftGuard.sourceStep runtime folded s0 ≠ .blocked ev sw) ∧
          (LiftGuard.sourceStep runtime folded s0 = .stuck →
            LiftGuard.sourceStep runtime folded (drainState s0 pending w') = .stuck) ∧
          (LiftSsaExt.step runtime lifted atEnd = .stuck →
            LiftSsaExt.step runtime lifted (drainState atEnd pending w') = .stuck) ∧
          (∀ ev f, LiftGuard.sourceStep runtime folded s0 = .done ev f →
            LiftGuard.sourceStep runtime folded (drainState s0 pending w') = .done ev f) ∧
          (∀ ev f, LiftSsaExt.step runtime lifted atEnd = .done ev f →
            LiftSsaExt.step runtime lifted (drainState atEnd pending w') = .done ev f) ∧
          atEnd.process.pid = s0.process.pid ∧
          atEnd.process.world = s0.process.world))) :
    canSyncOfSyncWeak prefixSteps quiet covered t := by
  refine canSyncOfSyncWeak_of_drain_cases_no_blocked prefixSteps quiet covered ?_ hcases
  intro s ⟨r, hr⟩
  exact pid_world_of_relR_of_quiet hr
    (fun hp => pid_world_of_pair_resumableSyncOf_no_wait prefixSteps quiet covered hp
      (hpairNoWait hp) hinitAgree htgtPW)
    htgtPW hsrcPW hstopPW

/-- **Direct `resumableSyncOf` closure of `canSyncOfSyncWeak_of_drain_cases_closed`**:
wires `pair_resumableSyncOf_drain` internally so callers never construct `Pair` drain proofs
by hand. -/
theorem canSyncOfSyncWeak_of_drain_cases_resumable
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {start booted landed t : FullMachine.State World}
    {prefixEvents : Trace}
    (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted)
      booted prefixEvents landed)
    (quiet : eraseInternalEvents prefixEvents = [])
    (covered : JoinedCoveredSync runtime commutes drainPrefix core folded lifted start landed
      (fun a b => LiftMixed.StatesAgree core lifted a b ∨
        LiftReceiveWait.WaitPair runtime folded lifted core a b))
    (hinitAgree : LiftMixed.StatesAgree core lifted start landed)
    (hpairNoWait : ∀ {a b}, LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered) a b →
      ¬ LiftReceiveWait.WaitPair runtime folded lifted core a b)
    (hpairNoBoot : ∀ {a b}, LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered) a b →
      ¬ (a = start ∧ b = booted))
    (htgtPW : ∀ x y ev, LiftSsaExt.step runtime lifted x = .next ev y →
      y.process.pid = x.process.pid ∧ y.process.world = x.process.world)
    (hsrcPW : ∀ x y ev, LiftGuard.sourceStep runtime folded x = .next ev y →
      y.process.pid = x.process.pid ∧ y.process.world = x.process.world)
    (hstopPW : ∀ {s0 atEnd},
      (∀ events s', LiftGuard.sourceStep runtime folded s0 ≠ .next events s') →
      LiftResumable.StopMatch (resumableSyncOf prefixSteps quiet covered)
        (LiftGuard.sourceStep runtime folded s0)
        (LiftSsaExt.step runtime lifted atEnd) →
      atEnd.process.pid = s0.process.pid ∧ atEnd.process.world = s0.process.world)
    (hcases : ∀ {s r pending w'},
      LiftResumable.RelR (resumableSyncOf prefixSteps quiet covered) r t s →
      SyncStep runtime s.process.pid commutes drainPrefix s.process.world pending w' →
      (∀ {s0 t0 s' t' events raw pre n j k},
        LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered) s0 t0 →
        LiftResumable.Span (runtime := runtime) (source := folded) (target := lifted)
          s0 t0 s' t' events raw n j →
        0 < k → k ≤ j →
        Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted) t0 k pre t →
        ∃ eventsD s'D,
          LiftGuard.sourceStep runtime folded (drainState s0 pending w') = .next eventsD s'D ∧
          eraseInternalEvents eventsD ≠ [] ∧
          (t.process.pid = t0.process.pid ∧ t.process.world = t0.process.world) ∧
          Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted)
            (drainState t0 pending w') k pre (drainState t pending w') ∧
          (∀ {nD rawD t'D},
            Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted)
              (drainState t0 pending w') nD rawD t'D →
            eraseInternalEvents rawD = eraseInternalEvents eventsD →
            k ≤ nD)) ∧
      ((∀ x y ev, LiftSsaExt.step runtime lifted x = .next ev y →
          LiftSsaExt.step runtime lifted (drainState x pending w') =
            .next ev (drainState y pending w') ∧
          y.process.pid = x.process.pid ∧
          y.process.world = x.process.world) ∧
        (∀ x y ev, LiftGuard.sourceStep runtime folded x = .next ev y →
          LiftGuard.sourceStep runtime folded (drainState x pending w') =
            .next ev (drainState y pending w') ∧
          y.process.pid = x.process.pid ∧
          y.process.world = x.process.world) ∧
        (∀ {a b}, LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered) a b →
          a.process.pid = s.process.pid ∧ a.process.world = s.process.world) ∧
        (∀ {s0 atEnd},
          (∀ events s', LiftGuard.sourceStep runtime folded s0 ≠ .next events s') →
          (∀ events s',
            LiftGuard.sourceStep runtime folded (drainState s0 pending w') ≠ .next events s') ∧
          (∀ ev sw, LiftGuard.sourceStep runtime folded s0 ≠ .blocked ev sw) ∧
          (LiftGuard.sourceStep runtime folded s0 = .stuck →
            LiftGuard.sourceStep runtime folded (drainState s0 pending w') = .stuck) ∧
          (LiftSsaExt.step runtime lifted atEnd = .stuck →
            LiftSsaExt.step runtime lifted (drainState atEnd pending w') = .stuck) ∧
          (∀ ev f, LiftGuard.sourceStep runtime folded s0 = .done ev f →
            LiftGuard.sourceStep runtime folded (drainState s0 pending w') = .done ev f) ∧
          (∀ ev f, LiftSsaExt.step runtime lifted atEnd = .done ev f →
            LiftSsaExt.step runtime lifted (drainState atEnd pending w') = .done ev f) ∧
          atEnd.process.pid = s0.process.pid ∧
          atEnd.process.world = s0.process.world))) :
    canSyncOfSyncWeak prefixSteps quiet covered t := by
  refine canSyncOfSyncWeak_of_drain_cases_closed prefixSteps quiet covered hinitAgree
    hpairNoWait htgtPW hsrcPW hstopPW ?_
  intro s r pending w' hr hsync
  obtain ⟨hpreP, htgt, hsrc, hpaw, hstop⟩ := hcases hr hsync
  refine ⟨fun hp _ _ _ => ⟨hpairNoWait hp, hpairNoBoot hp⟩, ?_, htgt, hsrc, ?_, hstop⟩
  · intro s0 t0 s' t' events raw pre n j k hp hspan hpos hk hpref
    exact ⟨hpairNoWait hp, hpairNoBoot hp, hpreP hp hspan hpos hk hpref⟩
  · intro a b hp
    obtain ⟨hap, haw⟩ := hpaw hp
    obtain ⟨hbp, hbw, hpd⟩ :=
      pair_resumableSyncOf_drain prefixSteps quiet covered hp (hpairNoWait hp) (hpairNoBoot hp)
    exact ⟨hpd pending w' (by rwa [hap, haw]), hbp, hbw⟩

/-- Any quiet `k`-step prefix `pre` from `a` cannot be strictly longer than a non-quiet `n`-step
segment `raw` from the same deterministic state `a`, discharging `hkn` in
`relR_pre_resumableSyncOf_of_nonquiet_next` and `canSyncOfSyncWeak_of_drain_cases_resumable`. -/
theorem le_of_quiet_prefix_nonquiet_segment
    {step : FullMachine.State World → TracedStep (FullMachine.State World)}
    {a b c : FullMachine.State World} {k n : Nat} {pre raw : Trace}
    (hpre : Opt.FullPassSound.Segment step a k pre b)
    (hq : eraseInternalEvents pre = [])
    (hseg : Opt.FullPassSound.Segment step a n raw c)
    (hne : eraseInternalEvents raw ≠ []) :
    k ≤ n := by
  by_contra hlt
  have hnk : n ≤ k := Nat.le_of_not_ge hlt
  obtain ⟨pre', _, post', hbef, _, heq⟩ := segment_split' hpre hnk
  obtain ⟨hr, _⟩ := segment_unique' hseg hbef
  subst hr
  rw [heq, eraseInternalEvents_append] at hq
  exact hne (List.append_eq_nil_iff.mp hq).1

/-- **`canSyncOfSyncWeak_of_drain_cases_resumable` with `hkn` discharged internally** via
`le_of_quiet_prefix_nonquiet_segment`. -/
theorem canSyncOfSyncWeak_of_drain_cases_no_hkn
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {start booted landed t : FullMachine.State World}
    {prefixEvents : Trace}
    (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted)
      booted prefixEvents landed)
    (quiet : eraseInternalEvents prefixEvents = [])
    (covered : JoinedCoveredSync runtime commutes drainPrefix core folded lifted start landed
      (fun a b => LiftMixed.StatesAgree core lifted a b ∨
        LiftReceiveWait.WaitPair runtime folded lifted core a b))
    (hinitAgree : LiftMixed.StatesAgree core lifted start landed)
    (hpairNoWait : ∀ {a b}, LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered) a b →
      ¬ LiftReceiveWait.WaitPair runtime folded lifted core a b)
    (hpairNoBoot : ∀ {a b}, LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered) a b →
      ¬ (a = start ∧ b = booted))
    (htgtPW : ∀ x y ev, LiftSsaExt.step runtime lifted x = .next ev y →
      y.process.pid = x.process.pid ∧ y.process.world = x.process.world)
    (hsrcPW : ∀ x y ev, LiftGuard.sourceStep runtime folded x = .next ev y →
      y.process.pid = x.process.pid ∧ y.process.world = x.process.world)
    (hstopPW : ∀ {s0 atEnd},
      (∀ events s', LiftGuard.sourceStep runtime folded s0 ≠ .next events s') →
      LiftResumable.StopMatch (resumableSyncOf prefixSteps quiet covered)
        (LiftGuard.sourceStep runtime folded s0)
        (LiftSsaExt.step runtime lifted atEnd) →
      atEnd.process.pid = s0.process.pid ∧ atEnd.process.world = s0.process.world)
    (hcases : ∀ {s r pending w'},
      LiftResumable.RelR (resumableSyncOf prefixSteps quiet covered) r t s →
      SyncStep runtime s.process.pid commutes drainPrefix s.process.world pending w' →
      (∀ {s0 t0 s' t' events raw pre n j k},
        LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered) s0 t0 →
        LiftResumable.Span (runtime := runtime) (source := folded) (target := lifted)
          s0 t0 s' t' events raw n j →
        0 < k → k ≤ j →
        Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted) t0 k pre t →
        ∃ eventsD s'D,
          LiftGuard.sourceStep runtime folded (drainState s0 pending w') = .next eventsD s'D ∧
          eraseInternalEvents eventsD ≠ [] ∧
          (t.process.pid = t0.process.pid ∧ t.process.world = t0.process.world) ∧
          Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted)
            (drainState t0 pending w') k pre (drainState t pending w')) ∧
      ((∀ x y ev, LiftSsaExt.step runtime lifted x = .next ev y →
          LiftSsaExt.step runtime lifted (drainState x pending w') =
            .next ev (drainState y pending w') ∧
          y.process.pid = x.process.pid ∧
          y.process.world = x.process.world) ∧
        (∀ x y ev, LiftGuard.sourceStep runtime folded x = .next ev y →
          LiftGuard.sourceStep runtime folded (drainState x pending w') =
            .next ev (drainState y pending w') ∧
          y.process.pid = x.process.pid ∧
          y.process.world = x.process.world) ∧
        (∀ {a b}, LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered) a b →
          a.process.pid = s.process.pid ∧ a.process.world = s.process.world) ∧
        (∀ {s0 atEnd},
          (∀ events s', LiftGuard.sourceStep runtime folded s0 ≠ .next events s') →
          (∀ events s',
            LiftGuard.sourceStep runtime folded (drainState s0 pending w') ≠ .next events s') ∧
          (∀ ev sw, LiftGuard.sourceStep runtime folded s0 ≠ .blocked ev sw) ∧
          (LiftGuard.sourceStep runtime folded s0 = .stuck →
            LiftGuard.sourceStep runtime folded (drainState s0 pending w') = .stuck) ∧
          (LiftSsaExt.step runtime lifted atEnd = .stuck →
            LiftSsaExt.step runtime lifted (drainState atEnd pending w') = .stuck) ∧
          (∀ ev f, LiftGuard.sourceStep runtime folded s0 = .done ev f →
            LiftGuard.sourceStep runtime folded (drainState s0 pending w') = .done ev f) ∧
          (∀ ev f, LiftSsaExt.step runtime lifted atEnd = .done ev f →
            LiftSsaExt.step runtime lifted (drainState atEnd pending w') = .done ev f) ∧
          atEnd.process.pid = s0.process.pid ∧
          atEnd.process.world = s0.process.world))) :
    canSyncOfSyncWeak prefixSteps quiet covered t := by
  refine canSyncOfSyncWeak_of_drain_cases_resumable prefixSteps quiet covered hinitAgree
    hpairNoWait hpairNoBoot htgtPW hsrcPW hstopPW ?_
  intro s r pending w' hr hsync
  obtain ⟨hpreP, htgt, hsrc, hpaw, hstop⟩ := hcases hr hsync
  refine ⟨?_, htgt, hsrc, hpaw, hstop⟩
  intro s0 t0 s' t' events raw pre n j k hp hspan hpos hk hpref
  obtain ⟨eventsD, s'D, hsrcD, hneD, hpw, hpreD⟩ := hpreP hp hspan hpos hk hpref
  refine ⟨eventsD, s'D, hsrcD, hneD, hpw, hpreD, ?_⟩
  intro nD rawD t'D hsegD heqRaw
  exact le_of_quiet_prefix_nonquiet_segment hpreD (hspan.before hk hpref) hsegD
    (by rwa [heqRaw])

/-- `FullSsa.execTerm` returning `.done` is preserved identically under `drainState` on all
non-receive terminators (delegating the 3 external call forms cleanly). -/
theorem fullSsa_execTerm_done_drain
    {runtime : Runtime World} {p : FullSsa.Program}
    {s : FullMachine.State World} {term : FullSsa.Term} {ev : Trace} {final : Final}
    {pending : List (Bool × FullVal)} {w' : World}
    (hnw : match term with
      | .recvWait _ _ | .recvWaitForever _ => False
      | _ => True)
    (hcallDone : ∀ m f xs mode,
      FullMachine.callExt runtime p.exports p.funs s m f xs mode = .done ev final →
      FullMachine.callExt runtime p.exports p.funs (drainState s pending w') m f xs mode =
        .done ev final)
    (hfunDone : ∀ fn xs mode,
      FullMachine.callFun runtime p.exports p.funs s fn xs mode = .done ev final →
      FullMachine.callFun runtime p.exports p.funs (drainState s pending w') fn xs mode =
        .done ev final)
    (happlyDone : ∀ m f xs mode,
      FullMachine.apply runtime p.exports p.funs s m f xs mode = .done ev final →
      FullMachine.apply runtime p.exports p.funs (drainState s pending w') m f xs mode =
        .done ev final)
    (hdone : FullSsa.execTerm runtime p s term = .done ev final) :
    FullSsa.execTerm runtime p (drainState s pending w') term = .done ev final := by
  have hprocEq : (drainState s pending w').frame.regs = s.frame.regs := rfl
  have hhandEq : (drainState s pending w').frame.handlers = s.frame.handlers := rfl
  have hcaughtEq : (drainState s pending w').frame.caught = s.frame.caught := rfl
  cases term with
  | recvWait _ _ | recvWaitForever _ => exact hnw.elim
  | branch target =>
    simp only [FullSsa.execTerm, FullMachine.jump, FullMachine.State.charge,
      FullMachine.State.atPc, drainState] at hdone ⊢
    by_cases hle : target ≤ s.frame.point.pc <;> simp [hle] at hdone
  | condBr condition yes no =>
    simp only [FullSsa.execTerm] at hdone ⊢
    cases hc : condition.read s.frame.regs with
    | none => simp [hc] at hdone
    | some v =>
      rw [hprocEq, hc]; rw [hc] at hdone
      cases v with
      | bool b =>
        simp only [FullSsa.execEdge] at hdone ⊢
        cases hargs : (if b then yes else no).arguments.mapM
            (fun (slot, op) => (op.read s.frame.regs).map (slot, ·)) with
        | none => simp [hargs] at hdone
        | some ws =>
          simp only [hargs, FullMachine.jump, FullMachine.State.charge,
            FullMachine.State.atPc, drainState] at hdone
          cases b <;> simp [FullMachine.jump, FullMachine.State.charge, drainState] at hdone <;>
            (split at hdone <;> simp at hdone)
      | _ => simp at hdone
  | installHandler slot target kind =>
    simp [FullSsa.execTerm, FullMachine.pushHandler, drainState] at hdone
  | removeTry slot =>
    simp only [FullSsa.execTerm, FullMachine.tryEnd, FullMachine.popHandler] at hdone ⊢
    cases hh : s.frame.handlers with
    | nil => simp [hh] at hdone
    | cons h rest =>
      simp only [hh] at hdone
      by_cases hc : (h.slot == slot && h.kind == FullMachine.HandlerKind.tryHandler) = true <;>
        simp [hc] at hdone
  | landingPad slot =>
    simp only [FullSsa.execTerm, FullMachine.tryCase] at hdone ⊢
    cases hh : s.frame.caught with
    | none => simp [hh] at hdone
    | some p =>
      rw [hh] at hdone
      by_cases hc : (p.1.slot == slot && p.1.kind == FullMachine.HandlerKind.tryHandler) = true <;>
        simp [hc] at hdone
  | raiseTryClause operand =>
    simp only [FullSsa.execTerm] at hdone ⊢
    cases ho : operand.read s.frame.regs with
    | none => simp [ho] at hdone
    | some val =>
      rw [hprocEq, ho]; rw [ho] at hdone
      dsimp only [FullMachine.tryCaseEnd, FullMachine.State.raise] at hdone ⊢
      exact unwind_done_drain hdone
  | finishCatch slot =>
    simp only [FullSsa.execTerm, FullMachine.catchEnd] at hdone ⊢
    cases hc : s.frame.caught with
    | none =>
      rw [hcaughtEq, hc]; rw [hc] at hdone
      simp only [FullMachine.popHandler] at hdone ⊢
      cases hh : s.frame.handlers with
      | nil => simp [hh] at hdone
      | cons h rest =>
        simp only [hh] at hdone
        by_cases hcond : (h.slot == slot && h.kind == FullMachine.HandlerKind.catchHandler) = true <;>
          simp [hcond] at hdone
    | some exc =>
      rw [hcaughtEq, hc]; rw [hc] at hdone
      by_cases hcond : (exc.1.slot == slot && exc.1.kind == FullMachine.HandlerKind.catchHandler) = true <;>
        simp [hcond] at hdone
  | throwException cls reason stacktrace =>
    simp only [FullSsa.execTerm] at hdone ⊢
    cases h1 : reason.read s.frame.regs with
    | none => simp [h1] at hdone
    | some r =>
      cases h2 : stacktrace.read s.frame.regs with
      | none => simp [h1, h2] at hdone
      | some tr =>
        simp only [hprocEq, h1, h2, FullMachine.State.raise] at hdone ⊢
        exact unwind_done_drain hdone
  | callDirect target args mode =>
    simp only [FullSsa.execTerm] at hdone ⊢
    cases hargs : args.mapM (FullSsa.Operand.read s.frame.regs) with
    | none => simp [hargs] at hdone
    | some vals =>
      rw [hprocEq, hargs]; rw [hargs] at hdone
      simp only [FullMachine.callLocal, FullMachine.enterCall, drainState, TracedStep.prepend] at hdone ⊢
      cases mode <;> simp [FullMachine.State.charge, FullMachine.State.atPc] at hdone <;>
        (try (split at hdone <;> simp at hdone))
  | reenterLocal target args =>
    simp only [FullSsa.execTerm] at hdone ⊢
    cases hargs : args.mapM (FullSsa.Operand.read s.frame.regs) with
    | none => simp [hargs] at hdone
    | some vals =>
      rw [hprocEq, hargs]; rw [hargs] at hdone
      simp [FullMachine.State.charge, drainState] at hdone
  | callWorker target params args mode =>
    simp only [FullSsa.execTerm] at hdone ⊢
    cases hargs : args.mapM (FullSsa.Operand.read s.frame.regs) with
    | none => simp [hargs] at hdone
    | some vals =>
      rw [hprocEq, hargs]; rw [hargs] at hdone
      by_cases hacc : CallRep.acceptsAll params vals = true
      · simp only [hacc, ↓reduceIte, FullMachine.callLocal, FullMachine.enterCall, drainState, TracedStep.prepend] at hdone ⊢
        cases mode <;> simp [FullMachine.State.charge, FullMachine.State.atPc] at hdone <;>
          (try (split at hdone <;> simp at hdone))
      · simp [hacc] at hdone
  | checkReductions cost =>
    simp [FullSsa.execTerm, FullMachine.State.charge, drainState] at hdone
  | ret operand =>
    simp only [FullSsa.execTerm] at hdone ⊢
    cases hv : operand.read s.frame.regs <;> rw [hprocEq, hv] <;> rw [hv] at hdone
    · cases hdone
    · exact returnValues_done_drain hdone
  | retMany operands =>
    simp only [FullSsa.execTerm] at hdone ⊢
    cases hv : operands.mapM (FullSsa.Operand.read s.frame.regs) <;> rw [hprocEq, hv] <;> rw [hv] at hdone
    · cases hdone
    · exact returnValues_done_drain hdone
  | callImport modAtom funAtom args mode =>
    simp only [FullSsa.execTerm] at hdone ⊢
    cases hargs : args.mapM (FullSsa.Operand.read s.frame.regs) with
    | none => simp [hargs] at hdone
    | some vals =>
      rw [hprocEq, hargs]; rw [hargs] at hdone
      exact hcallDone modAtom funAtom vals mode hdone
  | callClosure funOperand args mode =>
    simp only [FullSsa.execTerm] at hdone ⊢
    cases hf : funOperand.read s.frame.regs with
    | none => simp [hf] at hdone
    | some fval =>
      cases hargs : args.mapM (FullSsa.Operand.read s.frame.regs) with
      | none => simp [hf, hargs] at hdone
      | some vals =>
        rw [hprocEq, hf, hargs]; rw [hf, hargs] at hdone
        exact hfunDone fval vals mode hdone
  | callApply modOperand funOperand args mode =>
    simp only [FullSsa.execTerm] at hdone ⊢
    cases hm : modOperand.read s.frame.regs with
    | none => simp [hm] at hdone
    | some mval =>
      cases hf : funOperand.read s.frame.regs with
      | none => simp [hm, hf] at hdone
      | some fval =>
        cases hargs : args.mapM (FullSsa.Operand.read s.frame.regs) with
        | none => simp [hm, hf, hargs] at hdone
        | some vals =>
          rw [hprocEq, hm, hf, hargs]; rw [hm, hf, hargs] at hdone
          exact happlyDone mval fval vals mode hdone

/-- `FullSsa.execTerm` returning `.stuck` is preserved identically under `drainState` on all
non-receive terminators (delegating the 3 external call forms cleanly). -/
theorem fullSsa_execTerm_stuck_drain
    {runtime : Runtime World} {p : FullSsa.Program}
    {s : FullMachine.State World} {term : FullSsa.Term}
    {pending : List (Bool × FullVal)} {w' : World}
    (hnw : match term with
      | .recvWait _ _ | .recvWaitForever _ => False
      | _ => True)
    (hcallStuck : ∀ m f xs mode,
      FullMachine.callExt runtime p.exports p.funs s m f xs mode = .stuck →
      FullMachine.callExt runtime p.exports p.funs (drainState s pending w') m f xs mode = .stuck)
    (hfunStuck : ∀ fn xs mode,
      FullMachine.callFun runtime p.exports p.funs s fn xs mode = .stuck →
      FullMachine.callFun runtime p.exports p.funs (drainState s pending w') fn xs mode = .stuck)
    (happlyStuck : ∀ m f xs mode,
      FullMachine.apply runtime p.exports p.funs s m f xs mode = .stuck →
      FullMachine.apply runtime p.exports p.funs (drainState s pending w') m f xs mode = .stuck)
    (hstuck : FullSsa.execTerm runtime p s term = .stuck) :
    FullSsa.execTerm runtime p (drainState s pending w') term = .stuck := by
  have hprocEq : (drainState s pending w').frame.regs = s.frame.regs := rfl
  have hhandEq : (drainState s pending w').frame.handlers = s.frame.handlers := rfl
  have hcaughtEq : (drainState s pending w').frame.caught = s.frame.caught := rfl
  cases term with
  | recvWait _ _ | recvWaitForever _ => exact hnw.elim
  | branch target =>
    simp only [FullSsa.execTerm, FullMachine.jump, FullMachine.State.charge,
      FullMachine.State.atPc, drainState] at hstuck ⊢
    by_cases hle : target ≤ s.frame.point.pc <;> simp [hle] at hstuck
  | condBr condition yes no =>
    simp only [FullSsa.execTerm] at hstuck ⊢
    cases hc : condition.read s.frame.regs with
    | none => rw [hprocEq, hc]
    | some v =>
      rw [hprocEq, hc]; rw [hc] at hstuck
      cases v with
      | bool b =>
        simp only [FullSsa.execEdge] at hstuck ⊢
        cases hargs : (if b then yes else no).arguments.mapM
            (fun (slot, op) => (op.read s.frame.regs).map (slot, ·)) with
        | none => rw [hprocEq, hargs]
        | some ws =>
          simp only [hargs, FullMachine.jump, FullMachine.State.charge,
            FullMachine.State.atPc, drainState] at hstuck ⊢
          cases b <;> simp [FullMachine.jump, FullMachine.State.charge, drainState] at hstuck <;>
            (split at hstuck <;> simp at hstuck)
      | _ => simp
  | installHandler slot target kind =>
    simp [FullSsa.execTerm, FullMachine.pushHandler, drainState] at hstuck
  | removeTry slot =>
    simp only [FullSsa.execTerm, FullMachine.tryEnd, FullMachine.popHandler] at hstuck ⊢
    cases hh : s.frame.handlers with
    | nil => simp [hhandEq, hh]
    | cons h rest =>
      rw [hhandEq, hh]; rw [hh] at hstuck
      by_cases hc : (h.slot == slot && h.kind == FullMachine.HandlerKind.tryHandler) = true <;>
        simp [hc] at hstuck ⊢
  | landingPad slot =>
    simp only [FullSsa.execTerm, FullMachine.tryCase] at hstuck ⊢
    cases hh : s.frame.caught with
    | none => simp [hcaughtEq, hh]
    | some p =>
      rw [hcaughtEq, hh]; rw [hh] at hstuck
      by_cases hc : (p.1.slot == slot && p.1.kind == FullMachine.HandlerKind.tryHandler) = true <;>
        simp [hc] at hstuck ⊢
  | raiseTryClause operand =>
    simp only [FullSsa.execTerm] at hstuck ⊢
    cases ho : operand.read s.frame.regs with
    | none => rw [hprocEq, ho]
    | some val =>
      rw [hprocEq, ho]; rw [ho] at hstuck
      dsimp only [FullMachine.tryCaseEnd, FullMachine.State.raise] at hstuck ⊢
      exact unwind_stuck_drain hstuck
  | finishCatch slot =>
    simp only [FullSsa.execTerm, FullMachine.catchEnd] at hstuck ⊢
    cases hc : s.frame.caught with
    | none =>
      rw [hcaughtEq, hc]; rw [hc] at hstuck
      simp only [FullMachine.popHandler] at hstuck ⊢
      cases hh : s.frame.handlers with
      | nil => simp [hhandEq, hh]
      | cons h rest =>
        rw [hhandEq, hh]; rw [hh] at hstuck
        by_cases hcond : (h.slot == slot && h.kind == FullMachine.HandlerKind.catchHandler) = true <;>
          simp [hcond] at hstuck ⊢
    | some exc =>
      rw [hcaughtEq, hc]; rw [hc] at hstuck
      by_cases hcond : (exc.1.slot == slot && exc.1.kind == FullMachine.HandlerKind.catchHandler) = true <;>
        simp [hcond] at hstuck ⊢
  | throwException cls reason stacktrace =>
    simp only [FullSsa.execTerm] at hstuck ⊢
    cases h1 : reason.read s.frame.regs with
    | none => rw [hprocEq, h1]
    | some r =>
      cases h2 : stacktrace.read s.frame.regs with
      | none => rw [hprocEq, h1, h2]
      | some tr =>
        simp only [hprocEq, h1, h2, FullMachine.State.raise] at hstuck ⊢
        exact unwind_stuck_drain hstuck
  | callDirect target args mode =>
    simp only [FullSsa.execTerm] at hstuck ⊢
    cases hargs : args.mapM (FullSsa.Operand.read s.frame.regs) with
    | none => rw [hprocEq, hargs]
    | some vals =>
      rw [hprocEq, hargs]; rw [hargs] at hstuck
      simp only [FullMachine.callLocal, FullMachine.enterCall, drainState, TracedStep.prepend] at hstuck ⊢
      cases mode <;> simp [FullMachine.State.charge, FullMachine.State.atPc] at hstuck ⊢ <;>
        (try (split at hstuck <;> simp at hstuck))
  | reenterLocal target args =>
    simp only [FullSsa.execTerm] at hstuck ⊢
    cases hargs : args.mapM (FullSsa.Operand.read s.frame.regs) with
    | none => rw [hprocEq, hargs]
    | some vals =>
      rw [hprocEq, hargs]; rw [hargs] at hstuck
      simp [FullMachine.State.charge, drainState] at hstuck
  | callWorker target params args mode =>
    simp only [FullSsa.execTerm] at hstuck ⊢
    cases hargs : args.mapM (FullSsa.Operand.read s.frame.regs) with
    | none => rw [hprocEq, hargs]
    | some vals =>
      rw [hprocEq, hargs]; rw [hargs] at hstuck
      by_cases hacc : CallRep.acceptsAll params vals = true
      · simp only [hacc, ↓reduceIte, FullMachine.callLocal, FullMachine.enterCall, drainState, TracedStep.prepend] at hstuck ⊢
        cases mode <;> simp [FullMachine.State.charge, FullMachine.State.atPc] at hstuck ⊢ <;>
          (try (split at hstuck <;> simp at hstuck))
      · simp [hacc]
  | checkReductions cost =>
    simp [FullSsa.execTerm, FullMachine.State.charge, drainState] at hstuck
  | ret operand =>
    simp only [FullSsa.execTerm] at hstuck ⊢
    cases hv : operand.read s.frame.regs with
    | none => rw [hprocEq, hv]
    | some val =>
      rw [hprocEq, hv]; rw [hv] at hstuck
      exact returnValues_stuck_drain hstuck
  | retMany operands =>
    simp only [FullSsa.execTerm] at hstuck ⊢
    cases hv : operands.mapM (FullSsa.Operand.read s.frame.regs) with
    | none => rw [hprocEq, hv]
    | some vals =>
      rw [hprocEq, hv]; rw [hv] at hstuck
      exact returnValues_stuck_drain hstuck
  | callImport modAtom funAtom args mode =>
    simp only [FullSsa.execTerm] at hstuck ⊢
    cases hargs : args.mapM (FullSsa.Operand.read s.frame.regs) with
    | none => rw [hprocEq, hargs]
    | some vals =>
      rw [hprocEq, hargs]; rw [hargs] at hstuck
      exact hcallStuck modAtom funAtom vals mode hstuck
  | callClosure funOperand args mode =>
    simp only [FullSsa.execTerm] at hstuck ⊢
    cases hf : funOperand.read s.frame.regs with
    | none => rw [hprocEq, hf]
    | some fval =>
      cases hargs : args.mapM (FullSsa.Operand.read s.frame.regs) with
      | none => rw [hprocEq, hf, hargs]
      | some vals =>
        rw [hprocEq, hf, hargs]; rw [hf, hargs] at hstuck
        exact hfunStuck fval vals mode hstuck
  | callApply modOperand funOperand args mode =>
    simp only [FullSsa.execTerm] at hstuck ⊢
    cases hm : modOperand.read s.frame.regs with
    | none => rw [hprocEq, hm]
    | some mval =>
      cases hf : funOperand.read s.frame.regs with
      | none => rw [hprocEq, hm, hf]
      | some fval =>
        cases hargs : args.mapM (FullSsa.Operand.read s.frame.regs) with
        | none => rw [hprocEq, hm, hf, hargs]
        | some vals =>
          rw [hprocEq, hm, hf, hargs]; rw [hm, hf, hargs] at hstuck
          exact happlyStuck mval fval vals mode hstuck

/-- `FullSsa.execPrim` returning `.done` is preserved identically under `drainState` whenever
`block.op.eval` commutes with `drainProc` (only `.failed` via `unwind_done_drain` can exit). -/
theorem fullSsa_execPrim_done_drain_of_eval
    {runtime : Runtime World} {s : FullMachine.State World}
    {block : FullSsa.PrimBlock} {ev : Trace} {final : Final}
    {pending : List (Bool × FullVal)} {w' : World}
    (heval : ∀ args,
      match block.op.eval runtime s.currentModule s.process args with
      | .values defs proc tr =>
        block.op.eval runtime s.currentModule (drainState s pending w').process args =
        .values defs (drainProc proc pending w') tr
      | .failed exc proc tr =>
        block.op.eval runtime s.currentModule (drainState s pending w').process args =
        .failed exc (drainProc proc pending w') tr
      | .malformed =>
        block.op.eval runtime s.currentModule (drainState s pending w').process args = .malformed)
    (hdone : FullSsa.execPrim runtime s block = .done ev final) :
    FullSsa.execPrim runtime (drainState s pending w') block = .done ev final := by
  unfold FullSsa.execPrim at hdone ⊢
  cases hargs : block.args.mapM (FullSsa.Operand.read s.frame.regs) with
  | none =>
    simp only [show (drainState s pending w').frame.regs = s.frame.regs from rfl, hargs] at hdone ⊢
    exact hdone
  | some args =>
    have hsp := heval args
    simp only [show (drainState s pending w').frame.regs = s.frame.regs from rfl, hargs] at hdone ⊢
    cases he : block.op.eval runtime s.currentModule s.process args with
    | malformed =>
      rw [he] at hsp hdone
      rw [show (drainState s pending w').currentModule = s.currentModule from rfl, hsp]
      exact hdone
    | values defs proc tr =>
      rw [he] at hsp hdone
      rw [show (drainState s pending w').currentModule = s.currentModule from rfl, hsp]
      dsimp only at hdone
      split at hdone <;> simp [FullMachine.State.advance, TracedStep.prepend] at hdone
    | failed exc proc tr =>
      rw [he] at hsp hdone
      rw [show (drainState s pending w').currentModule = s.currentModule from rfl, hsp]
      cases hfb : block.failBlock with
      | some fb =>
        simp only [hfb, FullMachine.jump, FullMachine.State.charge,
          FullMachine.State.atPc, TracedStep.prepend] at hdone
        by_cases hle : fb ≤ s.frame.point.pc <;>
          simp [hle, TracedStep.prepend] at hdone
      | none =>
        simp only [hfb, FullMachine.State.raise, TracedStep.prepend] at hdone ⊢
        cases hres : FullMachine.unwind proc exc s.frame s.stack with
        | next _ _ => simp [hres] at hdone
        | blocked _ _ => simp [hres] at hdone
        | stuck => simp [hres] at hdone
        | done ev' final' =>
          have hresD := unwind_done_drain (pending := pending) (w' := w') hres
          rw [hres] at hdone
          dsimp only [drainState]
          rw [hresD]
          exact hdone

/-- `FullSsa.execPrim` returning `.stuck` is preserved identically under `drainState` whenever
`block.op.eval` commutes with `drainProc`. -/
theorem fullSsa_execPrim_stuck_drain_of_eval
    {runtime : Runtime World} {s : FullMachine.State World}
    {block : FullSsa.PrimBlock}
    {pending : List (Bool × FullVal)} {w' : World}
    (heval : ∀ args,
      match block.op.eval runtime s.currentModule s.process args with
      | .values defs proc tr =>
        block.op.eval runtime s.currentModule (drainState s pending w').process args =
        .values defs (drainProc proc pending w') tr
      | .failed exc proc tr =>
        block.op.eval runtime s.currentModule (drainState s pending w').process args =
        .failed exc (drainProc proc pending w') tr
      | .malformed =>
        block.op.eval runtime s.currentModule (drainState s pending w').process args = .malformed)
    (hstuck : FullSsa.execPrim runtime s block = .stuck) :
    FullSsa.execPrim runtime (drainState s pending w') block = .stuck := by
  unfold FullSsa.execPrim at hstuck ⊢
  cases hargs : block.args.mapM (FullSsa.Operand.read s.frame.regs) with
  | none =>
    simp only [show (drainState s pending w').frame.regs = s.frame.regs from rfl, hargs]
  | some args =>
    have hsp := heval args
    simp only [show (drainState s pending w').frame.regs = s.frame.regs from rfl, hargs] at hstuck ⊢
    cases he : block.op.eval runtime s.currentModule s.process args with
    | malformed =>
      rw [he] at hsp hstuck
      rw [show (drainState s pending w').currentModule = s.currentModule from rfl, hsp]
    | values defs proc tr =>
      rw [he] at hsp hstuck
      rw [show (drainState s pending w').currentModule = s.currentModule from rfl, hsp]
      dsimp only at hstuck ⊢
      cases hbr : FullSsa.bindResults s.frame.regs block.replacements defs with
      | none => rfl
      | some params =>
        rw [hbr] at hstuck
        simp [FullMachine.State.advance, TracedStep.prepend] at hstuck
    | failed exc proc tr =>
      rw [he] at hsp hstuck
      rw [show (drainState s pending w').currentModule = s.currentModule from rfl, hsp]
      cases hfb : block.failBlock with
      | some fb =>
        simp only [hfb, FullMachine.jump, FullMachine.State.charge,
          FullMachine.State.atPc, TracedStep.prepend] at hstuck
        by_cases hle : fb ≤ s.frame.point.pc <;>
          simp [hle, TracedStep.prepend] at hstuck
      | none =>
        simp only [hfb, FullMachine.State.raise, TracedStep.prepend] at hstuck ⊢
        cases hres : FullMachine.unwind proc exc s.frame s.stack with
        | next _ _ => simp [hres] at hstuck
        | blocked _ _ => simp [hres] at hstuck
        | done _ _ => simp [hres] at hstuck
        | stuck =>
          have hresD := unwind_stuck_drain (pending := pending) (w' := w') hres
          rw [hres] at hstuck
          dsimp only [drainState]
          rw [hresD]

/-- `FullSsa.step` returning `.done` is preserved identically under `drainState` on any `.prim`
or non-`receive` `.control` block (combining `fullSsa_execPrim_done_drain_of_eval` and
`fullSsa_execTerm_done_drain`). -/
theorem fullSsa_step_done_drain
    {runtime : Runtime World} {p : FullSsa.Program}
    {s : FullMachine.State World} {blk : FullSsa.Block} {ev : Trace} {final : Final}
    {pending : List (Bool × FullVal)} {w' : World}
    (hblk : (p.blocks s.currentModule)[s.frame.point.pc]? = some blk)
    (heval : match blk with
      | .prim pb =>
        ∀ args,
          match pb.op.eval runtime s.currentModule s.process args with
          | .values defs proc tr =>
            pb.op.eval runtime s.currentModule (drainState s pending w').process args =
            .values defs (drainProc proc pending w') tr
          | .failed exc proc tr =>
            pb.op.eval runtime s.currentModule (drainState s pending w').process args =
            .failed exc (drainProc proc pending w') tr
          | .malformed =>
            pb.op.eval runtime s.currentModule (drainState s pending w').process args = .malformed
      | .control (.recvWait _ _) | .control (.recvWaitForever _) => False
      | .control _ => True
      | .ext _ => False)
    (hcallDone : ∀ m f xs mode,
      FullMachine.callExt runtime p.exports p.funs s m f xs mode = .done ev final →
      FullMachine.callExt runtime p.exports p.funs (drainState s pending w') m f xs mode =
        .done ev final)
    (hfunDone : ∀ fn xs mode,
      FullMachine.callFun runtime p.exports p.funs s fn xs mode = .done ev final →
      FullMachine.callFun runtime p.exports p.funs (drainState s pending w') fn xs mode =
        .done ev final)
    (happlyDone : ∀ m f xs mode,
      FullMachine.apply runtime p.exports p.funs s m f xs mode = .done ev final →
      FullMachine.apply runtime p.exports p.funs (drainState s pending w') m f xs mode =
        .done ev final)
    (hdone : FullSsa.step runtime p s = .done ev final) :
    FullSsa.step runtime p (drainState s pending w') = .done ev final := by
  have hblkD : (p.blocks (drainState s pending w').currentModule)[
      (drainState s pending w').frame.point.pc]? = some blk := hblk
  simp only [FullSsa.step, hblk, hblkD, FullSsa.exec] at hdone ⊢
  cases blk with
  | prim pb => exact fullSsa_execPrim_done_drain_of_eval heval hdone
  | control term =>
    exact fullSsa_execTerm_done_drain
      (by cases term <;> first | exact heval | trivial)
      hcallDone hfunDone happlyDone hdone
  | ext _ => exact heval.elim

/-- `FullSsa.step` returning `.stuck` is preserved identically under `drainState` on any `.prim`
or non-`receive` `.control` block (combining `fullSsa_execPrim_stuck_drain_of_eval` and
`fullSsa_execTerm_stuck_drain`). -/
theorem fullSsa_step_stuck_drain
    {runtime : Runtime World} {p : FullSsa.Program}
    {s : FullMachine.State World} {blk : FullSsa.Block}
    {pending : List (Bool × FullVal)} {w' : World}
    (hblk : (p.blocks s.currentModule)[s.frame.point.pc]? = some blk)
    (heval : match blk with
      | .prim pb =>
        ∀ args,
          match pb.op.eval runtime s.currentModule s.process args with
          | .values defs proc tr =>
            pb.op.eval runtime s.currentModule (drainState s pending w').process args =
            .values defs (drainProc proc pending w') tr
          | .failed exc proc tr =>
            pb.op.eval runtime s.currentModule (drainState s pending w').process args =
            .failed exc (drainProc proc pending w') tr
          | .malformed =>
            pb.op.eval runtime s.currentModule (drainState s pending w').process args = .malformed
      | .control (.recvWait _ _) | .control (.recvWaitForever _) => False
      | .control _ => True
      | .ext _ => False)
    (hcallStuck : ∀ m f xs mode,
      FullMachine.callExt runtime p.exports p.funs s m f xs mode = .stuck →
      FullMachine.callExt runtime p.exports p.funs (drainState s pending w') m f xs mode = .stuck)
    (hfunStuck : ∀ fn xs mode,
      FullMachine.callFun runtime p.exports p.funs s fn xs mode = .stuck →
      FullMachine.callFun runtime p.exports p.funs (drainState s pending w') fn xs mode = .stuck)
    (happlyStuck : ∀ m f xs mode,
      FullMachine.apply runtime p.exports p.funs s m f xs mode = .stuck →
      FullMachine.apply runtime p.exports p.funs (drainState s pending w') m f xs mode = .stuck)
    (hstuck : FullSsa.step runtime p s = .stuck) :
    FullSsa.step runtime p (drainState s pending w') = .stuck := by
  have hblkD : (p.blocks (drainState s pending w').currentModule)[
      (drainState s pending w').frame.point.pc]? = some blk := hblk
  simp only [FullSsa.step, hblk, hblkD, FullSsa.exec] at hstuck ⊢
  cases blk with
  | prim pb => exact fullSsa_execPrim_stuck_drain_of_eval heval hstuck
  | control term =>
    exact fullSsa_execTerm_stuck_drain
      (by cases term <;> first | exact heval | trivial)
      hcallStuck hfunStuck happlyStuck hstuck
  | ext _ => exact heval.elim

/-- `FullMachine.invokeExport` returning `.done` is preserved identically under `drainState`
whenever any resolved `.builtin` `callBif` commutes with `drainProc`. -/
theorem invokeExport_done_drain_of_bif
    {runtime : Runtime World} {exports : FullMachine.Exports} {funs : FullMachine.FunEntries}
    {s : FullMachine.State World} {modAtom funAtom : Nat}
    {args : List FullVal} {mode : FullMachine.CallMode} {ev : Trace} {final : Final}
    {pending : List (Bool × FullVal)} {w' : World}
    (hbif : ∀ (s1 : FullMachine.State World) (m f : Nat) (xs : List FullVal)
      (out : Spec.BifOutcome) (proc : Process World) (tr : Trace),
      s1.currentModule = s.currentModule →
      s1.process.pid = s.process.pid →
      s1.process.world = s.process.world →
      s1.process.mailbox = s.process.mailbox →
      exports m f xs.length = .builtin →
      runtime.callBif s1.process s1.currentModule m f xs = (out, proc, tr) →
      runtime.callBif (drainState s1 pending w').process s1.currentModule m f xs =
        (out, { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending }, tr))
    (hdone : FullMachine.invokeExport runtime exports funs s modAtom funAtom args mode = .done ev final) :
    FullMachine.invokeExport runtime exports funs (drainState s pending w')
      modAtom funAtom args mode = .done ev final := by
  have hcharge : ∀ cost,
      ((drainState s pending w').charge runtime cost).1 = (s.charge runtime cost).1 ∧
      ((drainState s pending w').charge runtime cost).2 =
        drainState (s.charge runtime cost).2 pending w' := by
    intro cost
    exact ⟨rfl, by simp [FullMachine.State.charge, drainState, drainProc]⟩
  unfold FullMachine.invokeExport at hdone ⊢
  by_cases ha : runtime.isApply modAtom funAtom args.length = true
  · simp only [ha, ↓reduceIte] at hdone ⊢
    cases hu : FullMachine.unwrapApply runtime modAtom funAtom args with
    | call m f xs evs cost =>
      rw [hu] at hdone
      dsimp only at hdone ⊢
      obtain ⟨h1, h2⟩ := hcharge cost
      rw [h1, h2]
      have hcp : (s.charge runtime cost).2.process.pid = s.process.pid := by
        simp [FullMachine.State.charge]
      have hcw : (s.charge runtime cost).2.process.world = s.process.world := by
        simp [FullMachine.State.charge]
      have hcm : (s.charge runtime cost).2.process.mailbox = s.process.mailbox := by
        simp [FullMachine.State.charge]
      have hcmod : (s.charge runtime cost).2.currentModule = s.currentModule := by
        simp [FullMachine.State.charge]
      cases hi : FullMachine.invokeResolved runtime exports (s.charge runtime cost).2 m f xs mode with
      | next _ _ => simp [hi, TracedStep.prepend] at hdone
      | blocked _ _ => simp [hi, TracedStep.prepend] at hdone
      | stuck => simp [hi, TracedStep.prepend] at hdone
      | done ev' fin' =>
        rw [hi] at hdone
        have hiD := invokeResolved_done_drain_of_bif
          (fun out proc tr hexp hc => hbif _ m f xs out proc tr hcmod hcp hcw hcm hexp hc) hi
        rw [hiD]
        exact hdone
    | localFun funVal m index arity captures xs evs cost =>
      rw [hu] at hdone
      dsimp only at hdone ⊢
      obtain ⟨h1, h2⟩ := hcharge cost
      rw [h1, h2]
      cases he : FullMachine.enterLocalFun runtime funs (s.charge runtime cost).2
          funVal m index arity captures xs mode with
      | next _ _ => simp [he, TracedStep.prepend] at hdone
      | blocked _ _ => simp [he, TracedStep.prepend] at hdone
      | stuck => simp [he, TracedStep.prepend] at hdone
      | done ev' fin' =>
        rw [he] at hdone
        have heD : FullMachine.enterLocalFun runtime funs
            (drainState (s.charge runtime cost).2 pending w')
            funVal m index arity captures xs mode = .done ev' fin' := by
          unfold FullMachine.enterLocalFun at he ⊢
          by_cases hlen : xs.length ≠ arity
          · simp only [hlen, ne_eq, not_false_eq_true, ↓reduceIte, FullMachine.State.raise] at he ⊢
            exact unwind_done_drain he
          · simp only [hlen, ne_eq, not_not, ↓reduceIte] at he ⊢
            cases hf : funs m index with
            | none =>
              simp only [hf, FullMachine.State.raise] at he ⊢
              exact unwind_done_drain he
            | some entry =>
              simp only [hf] at he ⊢
              by_cases hsig : entry.signature = ⟨arity, captures.length⟩
              · simp only [hsig, ↓reduceIte, FullMachine.enterCall] at he ⊢
                cases mode <;> simp at he <;> (cases hst : (s.charge runtime cost).2.stack <;> simp [hst] at he)
              · simp only [hsig, ↓reduceIte, FullMachine.State.raise] at he ⊢
                exact unwind_done_drain he
        rw [heD]
        exact hdone
    | raise exc evs cost =>
      rw [hu] at hdone
      dsimp only at hdone ⊢
      obtain ⟨h1, h2⟩ := hcharge cost
      rw [h1, h2]
      cases hres : (s.charge runtime cost).2.raise exc with
      | next _ _ => simp [hres, TracedStep.prepend] at hdone
      | blocked _ _ => simp [hres, TracedStep.prepend] at hdone
      | stuck => simp [hres, TracedStep.prepend] at hdone
      | done ev' fin' =>
        rw [hres] at hdone
        have hresD := unwind_done_drain (pending := pending) (w' := w') hres
        dsimp only [FullMachine.State.raise, drainState] at hresD ⊢
        rw [hresD]
        exact hdone
  · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hdone ⊢
    exact invokeResolved_done_drain_of_bif
      (fun out proc tr hexp hc => hbif s modAtom funAtom args out proc tr rfl rfl rfl rfl hexp hc) hdone

/-- `FullMachine.callExt` returning `.done` is preserved identically under `drainState`. -/
theorem callExt_done_drain_of_bif
    {runtime : Runtime World} {exports : FullMachine.Exports} {funs : FullMachine.FunEntries}
    {s : FullMachine.State World} {modAtom funAtom : Nat}
    {args : List FullVal} {mode : FullMachine.CallMode} {ev : Trace} {final : Final}
    {pending : List (Bool × FullVal)} {w' : World}
    (hbif : ∀ (s1 : FullMachine.State World) (m f : Nat) (xs : List FullVal)
      (out : Spec.BifOutcome) (proc : Process World) (tr : Trace),
      s1.currentModule = s.currentModule →
      s1.process.pid = s.process.pid →
      s1.process.world = s.process.world →
      s1.process.mailbox = s.process.mailbox →
      exports m f xs.length = .builtin →
      runtime.callBif s1.process s1.currentModule m f xs = (out, proc, tr) →
      runtime.callBif (drainState s1 pending w').process s1.currentModule m f xs =
        (out, { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending }, tr))
    (hdone : FullMachine.callExt runtime exports funs s modAtom funAtom args mode = .done ev final) :
    FullMachine.callExt runtime exports funs (drainState s pending w')
      modAtom funAtom args mode = .done ev final := by
  have hcd1 : ((drainState s pending w').charge runtime 1).1 = (s.charge runtime 1).1 := rfl
  have hcd2 : ((drainState s pending w').charge runtime 1).2 =
      drainState (s.charge runtime 1).2 pending w' := by
    simp [FullMachine.State.charge, drainState, drainProc]
  unfold FullMachine.callExt at hdone ⊢
  dsimp only at hdone ⊢
  rw [hcd1, hcd2]
  cases hi : FullMachine.invokeExport runtime exports funs (s.charge runtime 1).2
      modAtom funAtom args mode with
  | next _ _ => simp [hi, TracedStep.prepend] at hdone
  | blocked _ _ => simp [hi, TracedStep.prepend] at hdone
  | stuck => simp [hi, TracedStep.prepend] at hdone
  | done ev' fin' =>
    rw [hi] at hdone
    have hiD := invokeExport_done_drain_of_bif
      (fun s1 m f xs out proc tr hmod hpid hworld hmb hexp hc =>
        hbif s1 m f xs out proc tr
          (hmod.trans (by simp [FullMachine.State.charge]))
          (hpid.trans (by simp [FullMachine.State.charge]))
          (hworld.trans (by simp [FullMachine.State.charge]))
          (hmb.trans (by simp [FullMachine.State.charge]))
          hexp hc) hi
    rw [hiD]
    exact hdone

/-- `FullMachine.invokeExport` returning `.stuck` is preserved identically under `drainState`
whenever any resolved `.builtin` `callBif` commutes with `drainProc`. -/
theorem invokeExport_stuck_drain_of_bif
    {runtime : Runtime World} {exports : FullMachine.Exports} {funs : FullMachine.FunEntries}
    {s : FullMachine.State World} {modAtom funAtom : Nat}
    {args : List FullVal} {mode : FullMachine.CallMode}
    {pending : List (Bool × FullVal)} {w' : World}
    (hbif : ∀ (s1 : FullMachine.State World) (m f : Nat) (xs : List FullVal)
      (out : Spec.BifOutcome) (proc : Process World) (tr : Trace),
      s1.currentModule = s.currentModule →
      s1.process.pid = s.process.pid →
      s1.process.world = s.process.world →
      s1.process.mailbox = s.process.mailbox →
      exports m f xs.length = .builtin →
      runtime.callBif s1.process s1.currentModule m f xs = (out, proc, tr) →
      runtime.callBif (drainState s1 pending w').process s1.currentModule m f xs =
        (out, { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending }, tr))
    (hstuck : FullMachine.invokeExport runtime exports funs s modAtom funAtom args mode = .stuck) :
    FullMachine.invokeExport runtime exports funs (drainState s pending w')
      modAtom funAtom args mode = .stuck := by
  have hcharge : ∀ cost,
      ((drainState s pending w').charge runtime cost).1 = (s.charge runtime cost).1 ∧
      ((drainState s pending w').charge runtime cost).2 =
        drainState (s.charge runtime cost).2 pending w' := by
    intro cost
    exact ⟨rfl, by simp [FullMachine.State.charge, drainState, drainProc]⟩
  unfold FullMachine.invokeExport at hstuck ⊢
  by_cases ha : runtime.isApply modAtom funAtom args.length = true
  · simp only [ha, ↓reduceIte] at hstuck ⊢
    cases hu : FullMachine.unwrapApply runtime modAtom funAtom args with
    | call m f xs evs cost =>
      rw [hu] at hstuck
      dsimp only at hstuck ⊢
      obtain ⟨h1, h2⟩ := hcharge cost
      rw [h1, h2]
      have hcp : (s.charge runtime cost).2.process.pid = s.process.pid := by
        simp [FullMachine.State.charge]
      have hcw : (s.charge runtime cost).2.process.world = s.process.world := by
        simp [FullMachine.State.charge]
      have hcm : (s.charge runtime cost).2.process.mailbox = s.process.mailbox := by
        simp [FullMachine.State.charge]
      have hcmod : (s.charge runtime cost).2.currentModule = s.currentModule := by
        simp [FullMachine.State.charge]
      cases hi : FullMachine.invokeResolved runtime exports (s.charge runtime cost).2 m f xs mode with
      | next _ _ => simp [hi, TracedStep.prepend] at hstuck
      | blocked _ _ => simp [hi, TracedStep.prepend] at hstuck
      | done _ _ => simp [hi, TracedStep.prepend] at hstuck
      | stuck =>
        rw [hi] at hstuck
        have hiD := invokeResolved_stuck_drain_of_bif
          (fun out proc tr hexp hc => hbif _ m f xs out proc tr hcmod hcp hcw hcm hexp hc) hi
        rw [hiD]
        exact hstuck
    | localFun funVal m index arity captures xs evs cost =>
      rw [hu] at hstuck
      dsimp only at hstuck ⊢
      obtain ⟨h1, h2⟩ := hcharge cost
      rw [h1, h2]
      cases he : FullMachine.enterLocalFun runtime funs (s.charge runtime cost).2
          funVal m index arity captures xs mode with
      | next _ _ => simp [he, TracedStep.prepend] at hstuck
      | blocked _ _ => simp [he, TracedStep.prepend] at hstuck
      | done _ _ => simp [he, TracedStep.prepend] at hstuck
      | stuck =>
        rw [he] at hstuck
        have heD : FullMachine.enterLocalFun runtime funs
            (drainState (s.charge runtime cost).2 pending w')
            funVal m index arity captures xs mode = .stuck := by
          unfold FullMachine.enterLocalFun at he ⊢
          by_cases hlen : xs.length ≠ arity
          · simp only [hlen, ne_eq, not_false_eq_true, ↓reduceIte, FullMachine.State.raise] at he ⊢
            exact unwind_stuck_drain he
          · simp only [hlen, ne_eq, not_not, ↓reduceIte] at he ⊢
            cases hf : funs m index with
            | none =>
              simp only [hf, FullMachine.State.raise] at he ⊢
              exact unwind_stuck_drain he
            | some entry =>
              simp only [hf] at he ⊢
              by_cases hsig : entry.signature = ⟨arity, captures.length⟩
              · simp only [hsig, ↓reduceIte, FullMachine.enterCall] at he ⊢
                cases mode <;> simp at he <;> (cases hst : (s.charge runtime cost).2.stack <;> simp [hst] at he)
              · simp only [hsig, ↓reduceIte, FullMachine.State.raise] at he ⊢
                exact unwind_stuck_drain he
        rw [heD]
        exact hstuck
    | raise exc evs cost =>
      rw [hu] at hstuck
      dsimp only at hstuck ⊢
      obtain ⟨h1, h2⟩ := hcharge cost
      rw [h1, h2]
      cases hres : (s.charge runtime cost).2.raise exc with
      | next _ _ => simp [hres, TracedStep.prepend] at hstuck
      | blocked _ _ => simp [hres, TracedStep.prepend] at hstuck
      | done _ _ => simp [hres, TracedStep.prepend] at hstuck
      | stuck =>
        rw [hres] at hstuck
        have hresD := unwind_stuck_drain (pending := pending) (w' := w') hres
        dsimp only [FullMachine.State.raise, drainState] at hresD ⊢
        rw [hresD]
        exact hstuck
  · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hstuck ⊢
    exact invokeResolved_stuck_drain_of_bif
      (fun out proc tr hexp hc => hbif s modAtom funAtom args out proc tr rfl rfl rfl rfl hexp hc) hstuck

/-- `FullMachine.callExt` returning `.stuck` is preserved identically under `drainState`. -/
theorem callExt_stuck_drain_of_bif
    {runtime : Runtime World} {exports : FullMachine.Exports} {funs : FullMachine.FunEntries}
    {s : FullMachine.State World} {modAtom funAtom : Nat}
    {args : List FullVal} {mode : FullMachine.CallMode}
    {pending : List (Bool × FullVal)} {w' : World}
    (hbif : ∀ (s1 : FullMachine.State World) (m f : Nat) (xs : List FullVal)
      (out : Spec.BifOutcome) (proc : Process World) (tr : Trace),
      s1.currentModule = s.currentModule →
      s1.process.pid = s.process.pid →
      s1.process.world = s.process.world →
      s1.process.mailbox = s.process.mailbox →
      exports m f xs.length = .builtin →
      runtime.callBif s1.process s1.currentModule m f xs = (out, proc, tr) →
      runtime.callBif (drainState s1 pending w').process s1.currentModule m f xs =
        (out, { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending }, tr))
    (hstuck : FullMachine.callExt runtime exports funs s modAtom funAtom args mode = .stuck) :
    FullMachine.callExt runtime exports funs (drainState s pending w')
      modAtom funAtom args mode = .stuck := by
  have hcd1 : ((drainState s pending w').charge runtime 1).1 = (s.charge runtime 1).1 := rfl
  have hcd2 : ((drainState s pending w').charge runtime 1).2 =
      drainState (s.charge runtime 1).2 pending w' := by
    simp [FullMachine.State.charge, drainState, drainProc]
  unfold FullMachine.callExt at hstuck ⊢
  dsimp only at hstuck ⊢
  rw [hcd1, hcd2]
  cases hi : FullMachine.invokeExport runtime exports funs (s.charge runtime 1).2
      modAtom funAtom args mode with
  | next _ _ => simp [hi, TracedStep.prepend] at hstuck
  | blocked _ _ => simp [hi, TracedStep.prepend] at hstuck
  | done _ _ => simp [hi, TracedStep.prepend] at hstuck
  | stuck =>
    rw [hi] at hstuck
    have hiD := invokeExport_stuck_drain_of_bif
      (fun s1 m f xs out proc tr hmod hpid hworld hmb hexp hc =>
        hbif s1 m f xs out proc tr
          (hmod.trans (by simp [FullMachine.State.charge]))
          (hpid.trans (by simp [FullMachine.State.charge]))
          (hworld.trans (by simp [FullMachine.State.charge]))
          (hmb.trans (by simp [FullMachine.State.charge]))
          hexp hc) hi
    rw [hiD]
    exact hstuck

/-- **Any quiet `Runtime.callBif` call commutes unconditionally with `drainProc`**:
every non-pure BIF emits `.evBif`, which `eraseInternalEvents` preserves; every pure BIF only
reads `process.heap` (via `bitstringSizeArgs`), never `world` or `mailbox`, and leaves `process`
unchanged. -/
theorem callBif_drain_of_quiet
    {runtime : Runtime World} {proc proc' : Process World}
    {callerMod modAtom funAtom : Nat} {args : List FullVal}
    {out : Spec.BifOutcome} {tr : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hq : eraseInternalEvents tr = [])
    (hc : runtime.callBif proc callerMod modAtom funAtom args = (out, proc', tr)) :
    runtime.callBif (drainProc proc pending w') callerMod modAtom funAtom args =
      (out, drainProc proc' pending w', tr) ∧
    proc'.pid = proc.pid ∧ proc'.world = proc.world := by
  have hba : runtime.bifArgs (drainProc proc pending w') modAtom funAtom args =
      runtime.bifArgs proc modAtom funAtom args := by
    unfold Runtime.bifArgs bitstringSizeArgs
    cases args with
    | nil => rfl
    | cons a rest =>
      cases a <;> cases rest <;> simp [drainProc]
  unfold Runtime.callBif Runtime.bifCall Runtime.bifStep at hc ⊢
  rw [hba]
  cases hp : pureOutcome runtime.atomNames modAtom funAtom
      (runtime.bifArgs proc modAtom funAtom args) with
  | some outcome =>
    rw [hp] at hc
    simp only [Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    exact ⟨rfl, rfl, rfl⟩
  | none =>
    rw [hp] at hc
    dsimp only at hc
    simp only [Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    simp [eraseInternalEvents, BifRequest.event] at hq

/-- Even stronger: if a `Runtime.callBif` returns a trace `tr` with `eraseInternalEvents tr = []`,
it MUST be a pure BIF (`tr = []`, `proc' = proc`). -/
theorem callBif_eq_self_of_quiet
    {runtime : Runtime World} {proc proc' : Process World}
    {callerMod modAtom funAtom : Nat} {args : List FullVal}
    {out : Spec.BifOutcome} {tr : Trace}
    (hq : eraseInternalEvents tr = [])
    (hc : runtime.callBif proc callerMod modAtom funAtom args = (out, proc', tr)) :
    proc' = proc ∧ tr = [] := by
  unfold Runtime.callBif Runtime.bifCall Runtime.bifStep at hc
  cases hp : pureOutcome runtime.atomNames modAtom funAtom
      (runtime.bifArgs proc modAtom funAtom args) with
  | some outcome =>
    rw [hp] at hc
    simp only [Prod.mk.injEq] at hc
    obtain ⟨-, rfl, rfl⟩ := hc
    exact ⟨rfl, rfl⟩
  | none =>
    rw [hp] at hc
    dsimp only at hc
    simp only [Prod.mk.injEq] at hc
    obtain ⟨-, -, rfl⟩ := hc
    simp [eraseInternalEvents, BifRequest.event] at hq

private theorem eraseInternalEvents_prepend_left {a ev : Trace}
    {x : TracedStep (FullMachine.State World)} {s : FullMachine.State World}
    (h : TracedStep.prepend a x = .next ev s)
    (hq : eraseInternalEvents ev = []) :
    eraseInternalEvents a = [] ∧ ∃ b, x = .next b s ∧ eraseInternalEvents b = [] := by
  cases x with
  | next b s' =>
    simp only [TracedStep.prepend, TracedStep.next.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [eraseInternalEvents_append] at hq
    exact ⟨(List.append_eq_nil_iff.mp hq).1, b, rfl, (List.append_eq_nil_iff.mp hq).2⟩
  | done _ _ => simp [TracedStep.prepend] at h
  | blocked _ _ => simp [TracedStep.prepend] at h
  | stuck => simp [TracedStep.prepend] at h

/-- **Any quiet `FullMachine.invokeResolved` step commutes unconditionally with `drainState`.** -/
theorem invokeResolved_drain_of_quiet
    {runtime : Runtime World} {exports : FullMachine.Exports}
    {s s' : FullMachine.State World} {modAtom funAtom : Nat}
    {args : List FullVal} {mode : FullMachine.CallMode} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hq : eraseInternalEvents ev = [])
    (hnext : FullMachine.invokeResolved runtime exports s modAtom funAtom args mode = .next ev s') :
    FullMachine.invokeResolved runtime exports (drainState s pending w')
      modAtom funAtom args mode = .next ev (drainState s' pending w') ∧
    s'.process.pid = s.process.pid ∧
    s'.process.world = s.process.world := by
  refine invokeResolved_drain_of_bif (fun out proc tr hexp hc => ?_) hnext
  have hnext' := hnext
  unfold FullMachine.invokeResolved at hnext'
  rw [hexp, hc] at hnext'
  dsimp only at hnext'
  have ⟨htrQ, _⟩ := eraseInternalEvents_prepend_left hnext' hq
  exact callBif_drain_of_quiet htrQ hc

/-- **Any quiet `FullMachine.invokeExport` step commutes unconditionally with `drainState`.** -/
theorem invokeExport_drain_of_quiet
    {runtime : Runtime World} {exports : FullMachine.Exports} {funs : FullMachine.FunEntries}
    {s s' : FullMachine.State World} {modAtom funAtom : Nat}
    {args : List FullVal} {mode : FullMachine.CallMode} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hq : eraseInternalEvents ev = [])
    (hnext : FullMachine.invokeExport runtime exports funs s modAtom funAtom args mode = .next ev s') :
    FullMachine.invokeExport runtime exports funs (drainState s pending w')
      modAtom funAtom args mode = .next ev (drainState s' pending w') ∧
    s'.process.pid = s.process.pid ∧
    s'.process.world = s.process.world := by
  have hcharge : ∀ cost,
      ((drainState s pending w').charge runtime cost).1 = (s.charge runtime cost).1 ∧
      ((drainState s pending w').charge runtime cost).2 =
        drainState (s.charge runtime cost).2 pending w' := by
    intro cost
    exact ⟨rfl, by simp [FullMachine.State.charge, drainState, drainProc]⟩
  unfold FullMachine.invokeExport at hnext ⊢
  by_cases ha : runtime.isApply modAtom funAtom args.length = true
  · simp only [ha, ↓reduceIte] at hnext ⊢
    cases hu : FullMachine.unwrapApply runtime modAtom funAtom args with
    | call m f xs evs cost =>
      rw [hu] at hnext
      dsimp only at hnext ⊢
      obtain ⟨h1, h2⟩ := hcharge cost
      rw [h1, h2]
      obtain ⟨_, b1, hb1, hb1Q⟩ := eraseInternalEvents_prepend_left hnext hq
      obtain ⟨_, b2, hb2, hb2Q⟩ := eraseInternalEvents_prepend_left hb1 hb1Q
      have ⟨hiD, hpid, hworld⟩ := invokeResolved_drain_of_quiet (pending := pending) (w' := w') hb2Q hb2
      rw [hb1] at hnext
      rw [hb2] at hb1
      simp only [TracedStep.prepend, TracedStep.next.injEq] at hb1 hnext
      rw [hiD]
      simp only [TracedStep.prepend, TracedStep.next.injEq]
      exact ⟨⟨by rw [hb1.1, hnext.1], trivial⟩, hpid, hworld⟩
    | localFun funVal m index arity captures xs evs cost =>
      rw [hu] at hnext
      dsimp only at hnext ⊢
      obtain ⟨h1, h2⟩ := hcharge cost
      rw [h1, h2]
      obtain ⟨_, b1, hb1, hb1Q⟩ := eraseInternalEvents_prepend_left hnext hq
      obtain ⟨_, b2, hb2, _⟩ := eraseInternalEvents_prepend_left hb1 hb1Q
      have ⟨heD, hpid, hworld⟩ := enterLocalFun_drain (pending := pending) (w' := w') hb2
      rw [hb1] at hnext
      rw [hb2] at hb1
      simp only [TracedStep.prepend, TracedStep.next.injEq] at hb1 hnext
      rw [heD]
      simp only [TracedStep.prepend, TracedStep.next.injEq]
      exact ⟨⟨by rw [hb1.1, hnext.1], trivial⟩, hpid, hworld⟩
    | raise exc evs cost =>
      rw [hu] at hnext
      dsimp only at hnext ⊢
      obtain ⟨h1, h2⟩ := hcharge cost
      rw [h1, h2]
      obtain ⟨_, b1, hb1, hb1Q⟩ := eraseInternalEvents_prepend_left hnext hq
      obtain ⟨_, b2, hb2, _⟩ := eraseInternalEvents_prepend_left hb1 hb1Q
      have ⟨hrD, hpid, hworld⟩ := unwind_drain (pending := pending) (w' := w') hb2
      rw [hb1] at hnext
      rw [hb2] at hb1
      simp only [TracedStep.prepend, TracedStep.next.injEq] at hb1 hnext
      have hrD' : (drainState (s.charge runtime cost).2 pending w').raise exc =
          .next b2 (drainState s' pending w') := hrD
      rw [hrD']
      simp only [TracedStep.prepend, TracedStep.next.injEq]
      exact ⟨⟨by rw [hb1.1, hnext.1], trivial⟩, hpid, hworld⟩
  · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hnext ⊢
    exact invokeResolved_drain_of_quiet hq hnext

/-- **Any quiet `FullMachine.callExt` step commutes unconditionally with `drainState`.** -/
theorem callExt_drain_of_quiet
    {runtime : Runtime World} {exports : FullMachine.Exports} {funs : FullMachine.FunEntries}
    {s s' : FullMachine.State World} {modAtom funAtom : Nat}
    {args : List FullVal} {mode : FullMachine.CallMode} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hq : eraseInternalEvents ev = [])
    (hnext : FullMachine.callExt runtime exports funs s modAtom funAtom args mode = .next ev s') :
    FullMachine.callExt runtime exports funs (drainState s pending w')
      modAtom funAtom args mode = .next ev (drainState s' pending w') ∧
    s'.process.pid = s.process.pid ∧
    s'.process.world = s.process.world := by
  have hcd1 : ((drainState s pending w').charge runtime 1).1 = (s.charge runtime 1).1 := rfl
  have hcd2 : ((drainState s pending w').charge runtime 1).2 =
      drainState (s.charge runtime 1).2 pending w' := by
    simp [FullMachine.State.charge, drainState, drainProc]
  unfold FullMachine.callExt at hnext ⊢
  dsimp only at hnext ⊢
  rw [hcd1, hcd2]
  obtain ⟨_, b, hb, hbQ⟩ := eraseInternalEvents_prepend_left hnext hq
  have ⟨hiD, hpid, hworld⟩ := invokeExport_drain_of_quiet (pending := pending) (w' := w') hbQ hb
  rw [hiD]
  rw [hb] at hnext
  simp only [TracedStep.prepend, TracedStep.next.injEq] at hnext
  exact ⟨by simp [TracedStep.prepend, hnext.1], hpid, hworld⟩

/-- **Any quiet `FullMachine.apply` step commutes unconditionally with `drainState`.** -/
theorem apply_drain_of_quiet
    {runtime : Runtime World} {exports : FullMachine.Exports} {funs : FullMachine.FunEntries}
    {s s' : FullMachine.State World} {modVal funVal : FullVal}
    {args : List FullVal} {mode : FullMachine.CallMode} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hq : eraseInternalEvents ev = [])
    (hnext : FullMachine.apply runtime exports funs s modVal funVal args mode = .next ev s') :
    FullMachine.apply runtime exports funs (drainState s pending w')
      modVal funVal args mode = .next ev (drainState s' pending w') ∧
    s'.process.pid = s.process.pid ∧
    s'.process.world = s.process.world := by
  have hcd1 : ((drainState s pending w').charge runtime 1).1 = (s.charge runtime 1).1 := rfl
  have hcd2 : ((drainState s pending w').charge runtime 1).2 =
      drainState (s.charge runtime 1).2 pending w' := by
    simp [FullMachine.State.charge, drainState, drainProc]
  unfold FullMachine.apply at hnext ⊢
  dsimp only at hnext ⊢
  rw [hcd1, hcd2]
  cases modVal <;> cases funVal
  case atom.atom modAtom funAtom =>
    dsimp only at hnext ⊢
    obtain ⟨_, b1, hb1, hb1Q⟩ := eraseInternalEvents_prepend_left hnext hq
    obtain ⟨_, b2, hb2, hb2Q⟩ := eraseInternalEvents_prepend_left hb1 hb1Q
    have ⟨hiD, hpid, hworld⟩ := invokeExport_drain_of_quiet (pending := pending) (w' := w') hb2Q hb2
    rw [hiD]
    rw [hb1] at hnext
    rw [hb2] at hb1
    simp only [TracedStep.prepend, TracedStep.next.injEq] at hb1 hnext ⊢
    exact ⟨⟨by rw [hb1.1, hnext.1], trivial⟩, hpid, hworld⟩
  all_goals
    obtain ⟨_, b1, hb1, _⟩ := eraseInternalEvents_prepend_left hnext hq
    have ⟨hrD, hpid, hworld⟩ := unwind_drain (pending := pending) (w' := w') hb1
    have hrD' : (drainState (s.charge runtime 1).2 pending w').raise FullMachine.badarg =
        .next b1 (drainState s' pending w') := hrD
    rw [hrD']
    rw [hb1] at hnext
    simp only [TracedStep.prepend, TracedStep.next.injEq] at hnext
    exact ⟨by simp [TracedStep.prepend, hnext.1], hpid, hworld⟩

/-- **Any quiet `FullMachine.callFun` step commutes unconditionally with `drainState`.** -/
theorem callFun_drain_of_quiet
    {runtime : Runtime World} {exports : FullMachine.Exports} {funs : FullMachine.FunEntries}
    {s s' : FullMachine.State World} {funVal : FullVal}
    {args : List FullVal} {mode : FullMachine.CallMode} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hq : eraseInternalEvents ev = [])
    (hnext : FullMachine.callFun runtime exports funs s funVal args mode = .next ev s') :
    FullMachine.callFun runtime exports funs (drainState s pending w')
      funVal args mode = .next ev (drainState s' pending w') ∧
    s'.process.pid = s.process.pid ∧
    s'.process.world = s.process.world := by
  have hcd1 : ((drainState s pending w').charge runtime 1).1 = (s.charge runtime 1).1 := rfl
  have hcd2 : ((drainState s pending w').charge runtime 1).2 =
      drainState (s.charge runtime 1).2 pending w' := by
    simp [FullMachine.State.charge, drainState, drainProc]
  have hra : ∀ (exc : Exception) (evs : Trace),
      TracedStep.prepend (s.charge runtime 1).1
        (TracedStep.prepend evs ((s.charge runtime 1).2.raise exc)) = .next ev s' →
      TracedStep.prepend (s.charge runtime 1).1
        (TracedStep.prepend evs ((drainState (s.charge runtime 1).2 pending w').raise exc)) =
          .next ev (drainState s' pending w') ∧
      s'.process.pid = s.process.pid ∧ s'.process.world = s.process.world := by
    intro exc evs hr
    obtain ⟨_, b1, hb1, hb1Q⟩ := eraseInternalEvents_prepend_left hr hq
    obtain ⟨_, b2, hb2, _⟩ := eraseInternalEvents_prepend_left hb1 hb1Q
    have ⟨huD, hpid, hworld⟩ := unwind_drain (pending := pending) (w' := w') hb2
    have huD' : (drainState (s.charge runtime 1).2 pending w').raise exc =
        .next b2 (drainState s' pending w') := huD
    rw [huD']
    rw [hb1] at hr
    rw [hb2] at hb1
    simp only [TracedStep.prepend, TracedStep.next.injEq] at hb1 hr ⊢
    exact ⟨⟨by rw [hb1.1, hr.1], trivial⟩, hpid, hworld⟩
  unfold FullMachine.callFun at hnext ⊢
  dsimp only at hnext ⊢
  rw [hcd1, hcd2]
  cases funVal with
  | fn target captures =>
    dsimp only at hnext ⊢
    cases target with
    | «local» modAtom index arity =>
      dsimp only at hnext ⊢
      by_cases hlen : args.length ≠ arity
      · rw [if_pos hlen] at hnext ⊢; exact hra _ _ hnext
      · rw [if_neg hlen] at hnext ⊢
        cases hf : funs modAtom index with
        | none => simp only [hf] at hnext ⊢; exact hra _ _ hnext
        | some entry =>
          simp only [hf] at hnext ⊢
          by_cases hsig : entry.signature = ⟨arity, captures.length⟩
          · rw [if_pos hsig] at hnext ⊢
            simp only [FullMachine.enterCall, drainState, TracedStep.prepend] at hnext ⊢
            cases mode <;> simp only [TracedStep.next.injEq] at hnext ⊢ <;>
              obtain ⟨rfl, rfl⟩ := hnext <;> exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
          · rw [if_neg hsig] at hnext ⊢; exact hra _ _ hnext
    | exported modAtom funAtom arity =>
      dsimp only at hnext ⊢
      by_cases hlen : args.length = arity
      · rw [if_pos hlen] at hnext ⊢
        obtain ⟨_, b1, hb1, hb1Q⟩ := eraseInternalEvents_prepend_left hnext hq
        obtain ⟨_, b2, hb2, hb2Q⟩ := eraseInternalEvents_prepend_left hb1 hb1Q
        have ⟨hiD, hpid, hworld⟩ := invokeExport_drain_of_quiet (pending := pending) (w' := w') hb2Q hb2
        rw [hiD]
        rw [hb1] at hnext
        rw [hb2] at hb1
        simp only [TracedStep.prepend, TracedStep.next.injEq] at hb1 hnext ⊢
        exact ⟨⟨by rw [hb1.1, hnext.1], trivial⟩, hpid, hworld⟩
      · rw [if_neg hlen] at hnext ⊢; exact hra _ _ hnext
    | legacy _ =>
      dsimp only at hnext ⊢; exact hra _ _ hnext
  | _ =>
    dsimp only at hnext ⊢
    obtain ⟨_, b1, hb1, _⟩ := eraseInternalEvents_prepend_left hnext hq
    have ⟨hrD, hpid, hworld⟩ := unwind_drain (pending := pending) (w' := w') hb1
    have hrD' : (drainState (s.charge runtime 1).2 pending w').raise _ =
        .next b1 (drainState s' pending w') := hrD
    rw [hrD']
    rw [hb1] at hnext
    simp only [TracedStep.prepend, TracedStep.next.injEq] at hnext
    exact ⟨by simp [TracedStep.prepend, hnext.1], hpid, hworld⟩

/-- **Any quiet `FullSsa.execTerm` step on a non-receive terminator commutes unconditionally with
`drainState`** (zero `hbif` premise). -/
theorem fullSsa_execTerm_drain_of_quiet
    {runtime : Runtime World} {p : FullSsa.Program}
    {s s' : FullMachine.State World} {term : FullSsa.Term} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hnw : match term with
      | .recvWait _ _ | .recvWaitForever _ => False
      | _ => True)
    (hq : eraseInternalEvents ev = [])
    (hnext : FullSsa.execTerm runtime p s term = .next ev s') :
    FullSsa.execTerm runtime p (drainState s pending w') term =
      .next ev (drainState s' pending w') ∧
    s'.process.pid = s.process.pid ∧
    s'.process.world = s.process.world := by
  cases term with
  | recvWait _ _ | recvWaitForever _ => exact hnw.elim
  | callImport modAtom funAtom args mode =>
    simp only [FullSsa.execTerm] at hnext ⊢
    cases hargs : args.mapM (FullSsa.Operand.read s.frame.regs) with
    | none => simp [hargs] at hnext
    | some vals =>
      simp only [show (drainState s pending w').frame.regs = s.frame.regs from rfl, hargs] at hnext ⊢
      exact callExt_drain_of_quiet hq hnext
  | callClosure fn args mode =>
    simp only [FullSsa.execTerm] at hnext ⊢
    cases hf : fn.read s.frame.regs with
    | none => simp [hf] at hnext
    | some fval =>
      cases hargs : args.mapM (FullSsa.Operand.read s.frame.regs) with
      | none => simp [hf, hargs] at hnext
      | some vals =>
        simp only [show (drainState s pending w').frame.regs = s.frame.regs from rfl,
          hf, hargs] at hnext ⊢
        exact callFun_drain_of_quiet hq hnext
  | callApply m f args mode =>
    simp only [FullSsa.execTerm] at hnext ⊢
    cases hm : m.read s.frame.regs with
    | none => simp [hm] at hnext
    | some mval =>
      cases hf : f.read s.frame.regs with
      | none => simp [hm, hf] at hnext
      | some fval =>
        cases hargs : args.mapM (FullSsa.Operand.read s.frame.regs) with
        | none => simp [hm, hf, hargs] at hnext
        | some vals =>
          simp only [show (drainState s pending w').frame.regs = s.frame.regs from rfl,
            hm, hf, hargs] at hnext ⊢
          exact apply_drain_of_quiet hq hnext
  | _ => exact fullSsa_execTerm_nonext_drain trivial hnext

/-- **Any quiet `FullSsa.execExt` `.caughtCall` step on a non-receive call term commutes
unconditionally with `drainState`** (zero `hbif` premise). -/
theorem fullSsa_caughtCall_drain_of_quiet
    {runtime : Runtime World} {p : FullSsa.Program}
    {s s' : FullMachine.State World} {call : FullSsa.Term} {handler : FullSsa.ExceptionTarget}
    {ev : Trace} {pending : List (Bool × FullVal)} {w' : World}
    (hnw : match call with
      | .recvWait _ _ | .recvWaitForever _ => False
      | _ => True)
    (hq : eraseInternalEvents ev = [])
    (hnext : FullSsa.execExt runtime p s (.caughtCall call handler) = .next ev s') :
    FullSsa.execExt runtime p (drainState s pending w') (.caughtCall call handler) =
      .next ev (drainState s' pending w') ∧
    s'.process.pid = s.process.pid ∧
    s'.process.world = s.process.world := by
  unfold FullSsa.execExt at hnext ⊢
  by_cases hcond : (!s.frame.handlers.isEmpty || !call.protectable) = true
  · simp [hcond] at hnext
  · simp only [show (drainState s pending w').frame.handlers = s.frame.handlers from rfl,
      hcond, Bool.false_eq_true, ↓reduceIte] at hnext ⊢
    let sInst : FullMachine.State World :=
      { s with frame := { s.frame with handlers := [handler.handler] }, stack := [] }
    have hinstD :
        { drainState s pending w' with
          frame := { (drainState s pending w').frame with handlers := [handler.handler] },
          stack := [] } = drainState sInst pending w' := rfl
    rw [hinstD]
    cases ht : FullSsa.execTerm runtime p sInst call with
    | next tev ts =>
      rw [ht] at hnext
      simp only [FullSsa.finishCaughtCall, TracedStep.next.injEq] at hnext
      obtain ⟨rfl, rfl⟩ := hnext
      have ⟨htD, hpid, hworld⟩ := fullSsa_execTerm_drain_of_quiet (s := sInst)
        (pending := pending) (w' := w') hnw hq ht
      rw [htD]
      exact ⟨rfl, hpid, hworld⟩
    | done _ _ => rw [ht] at hnext; simp [FullSsa.finishCaughtCall] at hnext
    | blocked _ _ => rw [ht] at hnext; simp [FullSsa.finishCaughtCall] at hnext
    | stuck => rw [ht] at hnext; simp [FullSsa.finishCaughtCall] at hnext

private theorem bitstringSizeArgs_drainProc (proc : Process World)
    (pending : List (Bool × FullVal)) (w' : World) (args : List FullVal) :
    bitstringSizeArgs (drainProc proc pending w') args = bitstringSizeArgs proc args := by
  unfold bitstringSizeArgs
  cases args with
  | nil => rfl
  | cons a rest =>
    cases a <;> cases rest <;> simp [drainProc]

private theorem oversized_drainProc (proc : Process World)
    (pending : List (Bool × FullVal)) (w' : World) (args : List FullVal) :
    oversized (drainProc proc pending w') args = oversized proc args := by
  unfold oversized
  rw [bitstringSizeArgs_drainProc]

/-- `Prim` operations that never inspect or mutate `process.mailbox` or `process.world`
directly (everything except `send` and the `recv*` mailbox-protocol primitives; `.callBif`,
`.callSizeBif`, and `.callTotalBif` are allowed and handled unconditionally by
`callBif_drain_of_quiet` on quiet steps). -/
def isNonMailboxPrim : Prim → Prop
  | .send | .recvMarkerReserve | .recvMarkerBind | .recvMarkerUse | .recvMarkerClear
  | .loopRec | .recvNext | .removeMessage | .recvTimeout => False
  | _ => True

/-- **Any quiet `Prim.eval` call on `.callBif`, `.callSizeBif`, or `.callTotalBif` commutes
unconditionally with `drainProc`** (via `callBif_drain_of_quiet` and `oversized_drainProc`). -/
theorem prim_eval_bif_drain_of_quiet
    {runtime : Runtime World} {caller : Nat} {proc proc' : Process World}
    {op : Prim} {args : List FullVal}
    {defs : List FullVal} {exc : Exception} {tr : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hbifOp : match op with
      | .callBif _ _ | .callSizeBif _ _ | .callTotalBif _ _ => True
      | _ => False)
    (hq : eraseInternalEvents tr = []) :
    (Prim.eval runtime caller proc op args = .values defs proc' tr →
      Prim.eval runtime caller (drainProc proc pending w') op args =
        .values defs (drainProc proc' pending w') tr ∧
      proc'.pid = proc.pid ∧ proc'.world = proc.world) ∧
    (Prim.eval runtime caller proc op args = .failed exc proc' tr →
      Prim.eval runtime caller (drainProc proc pending w') op args =
        .failed exc (drainProc proc' pending w') tr ∧
      proc'.pid = proc.pid ∧ proc'.world = proc.world) := by
  cases op with
  | callBif modAtom funAtom =>
    constructor
    · intro h
      simp only [Prim.eval] at h ⊢
      cases hc : runtime.callBif proc caller modAtom funAtom args with
      | mk out rest =>
        rcases rest with ⟨p1, t1⟩
        rw [hc] at h; dsimp only at h
        cases out with
        | returned val =>
          simp only [PrimOutcome.values.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have ⟨hcD, hp, hw⟩ := callBif_drain_of_quiet (pending := pending) (w' := w') hq hc
          exact ⟨by simp [hcD], hp, hw⟩
        | raised _ => simp at h
    · intro h
      simp only [Prim.eval] at h ⊢
      cases hc : runtime.callBif proc caller modAtom funAtom args with
      | mk out rest =>
        rcases rest with ⟨p1, t1⟩
        rw [hc] at h; dsimp only at h
        cases out with
        | returned _ => simp at h
        | raised e =>
          simp only [PrimOutcome.failed.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have ⟨hcD, hp, hw⟩ := callBif_drain_of_quiet (pending := pending) (w' := w') hq hc
          exact ⟨by simp [hcD], hp, hw⟩
  | callSizeBif modAtom funAtom =>
    constructor
    · intro h
      simp only [Prim.eval] at h ⊢
      rw [oversized_drainProc]
      by_cases hov : oversized proc args = true
      · simp [hov] at h
      · simp only [hov, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hc : runtime.callBif proc caller modAtom funAtom args with
        | mk out rest =>
          rcases rest with ⟨p1, t1⟩
          rw [hc] at h; dsimp only at h
          cases out with
          | returned val =>
            simp only [PrimOutcome.values.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            have ⟨hcD, hp, hw⟩ := callBif_drain_of_quiet (pending := pending) (w' := w') hq hc
            exact ⟨by simp [hcD], hp, hw⟩
          | raised _ => simp at h
    · intro h
      simp only [Prim.eval] at h ⊢
      rw [oversized_drainProc]
      by_cases hov : oversized proc args = true
      · simp [hov] at h
      · simp only [hov, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hc : runtime.callBif proc caller modAtom funAtom args with
        | mk out rest =>
          rcases rest with ⟨p1, t1⟩
          rw [hc] at h; dsimp only at h
          cases out with
          | returned _ => simp at h
          | raised e =>
            simp only [PrimOutcome.failed.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            have ⟨hcD, hp, hw⟩ := callBif_drain_of_quiet (pending := pending) (w' := w') hq hc
            exact ⟨by simp [hcD], hp, hw⟩
  | callTotalBif modAtom funAtom =>
    constructor
    · intro h
      simp only [Prim.eval] at h ⊢
      cases hc : runtime.callBif proc caller modAtom funAtom args with
      | mk out rest =>
        rcases rest with ⟨p1, t1⟩
        rw [hc] at h; dsimp only at h
        cases out with
        | returned val =>
          simp only [PrimOutcome.values.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have ⟨hcD, hp, hw⟩ := callBif_drain_of_quiet (pending := pending) (w' := w') hq hc
          exact ⟨by simp [hcD], hp, hw⟩
        | raised _ => simp at h
    · intro h
      simp only [Prim.eval] at h
      cases hc : runtime.callBif proc caller modAtom funAtom args with
      | mk out rest =>
        rcases rest with ⟨p1, t1⟩
        rw [hc] at h; dsimp only at h
        cases out <;> simp at h
  | _ => exact hbifOp.elim

/-- **Any quiet `Prim.eval` call on ANY non-mailbox, non-`send` primitive commutes unconditionally
with `drainProc`** (unifying `prim_eval_bif_drain_of_quiet` and
`Spec.Prim.eval_with_mailbox_world`). -/
theorem prim_eval_drain_of_quiet
    {runtime : Runtime World} {caller : Nat} {proc proc' : Process World}
    {op : Prim} {args : List FullVal}
    {defs : List FullVal} {exc : Exception} {tr : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hnm : isNonMailboxPrim op)
    (hq : eraseInternalEvents tr = []) :
    (Prim.eval runtime caller proc op args = .values defs proc' tr →
      Prim.eval runtime caller (drainProc proc pending w') op args =
        .values defs { proc' with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending } tr ∧
      proc'.pid = proc.pid ∧ proc'.world = proc.world) ∧
    (Prim.eval runtime caller proc op args = .failed exc proc' tr →
      Prim.eval runtime caller (drainProc proc pending w') op args =
        .failed exc { proc' with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending } tr ∧
      proc'.pid = proc.pid ∧ proc'.world = proc.world) := by
  by_cases hbif : match op with
    | .callBif _ _ | .callSizeBif _ _ | .callTotalBif _ _ => True
    | _ => False
  · have ⟨hv, hf⟩ := prim_eval_bif_drain_of_quiet (runtime := runtime) (caller := caller)
      (proc := proc) (proc' := proc') (op := op) (args := args)
      (defs := defs) (exc := exc) (tr := tr) (pending := pending) (w' := w') hbif hq
    cases op with
    | callBif m f | callSizeBif m f | callTotalBif m f =>
      constructor
      · intro h
        have h' := hv h
        have hmb : proc'.mailbox = proc.mailbox := by
          simp only [Prim.eval] at h
          split at h <;> (try simp at h)
          all_goals
            cases hc : runtime.callBif proc caller m f args with
            | mk out rest =>
              rcases rest with ⟨p1, t1⟩
              rw [hc] at h; dsimp only at h
              have ⟨hp1, _⟩ := callBif_eq_self_of_quiet (by cases out <;> simp_all) hc
              cases out <;> simp_all
        simpa only [drainProc, hmb] using h'
      · intro h
        have h' := hf h
        have hmb : proc'.mailbox = proc.mailbox := by
          simp only [Prim.eval] at h
          split at h <;> (try simp at h)
          all_goals
            cases hc : runtime.callBif proc caller m f args with
            | mk out rest =>
              rcases rest with ⟨p1, t1⟩
              rw [hc] at h; dsimp only at h
              have ⟨hp1, _⟩ := callBif_eq_self_of_quiet (by cases out <;> simp_all) hc
              cases out <;> simp_all
        simpa only [drainProc, hmb] using h'
    | _ => exact hbif.elim
  · have hw := Spec.Prim.eval_with_mailbox_world (runtime := runtime) (caller := caller)
      (proc := proc) (op := op) (args := args)
      (CertCheck.WorldAhead.enqueueAll proc.mailbox pending) w'
      (by cases op <;> first | exact hnm | exact hbif trivial | trivial)
    constructor <;> (intro h; rw [h] at hw; exact hw)

/-- **Any quiet `FullSsa.ExtPrim.eval` call on a non-`checkTimeout`, non-`test`, non-`boxBool`,
non-mailbox, non-`send` primitive commutes unconditionally with `drainProc`.** -/
theorem extPrim_eval_drain_of_quiet
    {runtime : Runtime World} {caller : Nat} {proc proc' : Process World}
    {op : FullSsa.ExtPrim} {args : List FullVal}
    {defs : List FullVal} {exc : Exception} {tr : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hnm : match op with
      | .reference p => isNonMailboxPrim p
      | .checkTimeout | .test _ _ | .boxBool _ => False
      | _ => True)
    (hq : eraseInternalEvents tr = []) :
    (op.eval runtime caller proc args = .values defs proc' tr →
      op.eval runtime caller (drainProc proc pending w') args =
        .values defs { proc' with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending } tr ∧
      proc'.pid = proc.pid ∧ proc'.world = proc.world) ∧
    (op.eval runtime caller proc args = .failed exc proc' tr →
      op.eval runtime caller (drainProc proc pending w') args =
        .failed exc { proc' with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending } tr ∧
      proc'.pid = proc.pid ∧ proc'.world = proc.world) := by
  cases op with
  | checkTimeout | test _ _ | boxBool _ => exact hnm.elim
  | reference p =>
    exact prim_eval_drain_of_quiet hnm hq
  | bsSkipInteger unit =>
    constructor
    · intro h
      cases args with
      | nil => simp [FullSsa.ExtPrim.eval] at h
      | cons ctx rest =>
        cases rest with
        | nil => simp [FullSsa.ExtPrim.eval] at h
        | cons sz rest2 =>
          cases sz <;> cases rest2 <;> try (simp [FullSsa.ExtPrim.eval] at h; done)
          exact (prim_eval_drain_of_quiet (op := .bsSkip unit) (exc := exc)
            (pending := pending) (w' := w') trivial hq).1 h
    · intro h
      cases args with
      | nil => simp [FullSsa.ExtPrim.eval] at h
      | cons ctx rest =>
        cases rest with
        | nil => simp [FullSsa.ExtPrim.eval] at h
        | cons sz rest2 =>
          cases sz <;> cases rest2 <;>
            try (simp only [FullSsa.ExtPrim.eval, PrimOutcome.failed.injEq] at h ⊢;
                 obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩)
          · exact (prim_eval_drain_of_quiet (op := .bsSkip unit) (defs := defs)
              (pending := pending) (w' := w') trivial hq).2 h
          all_goals simp_all [FullSsa.ExtPrim.eval]
  | bsTestTail width =>
    exact prim_eval_drain_of_quiet (op := .bsTestTail width) (pending := pending) (w' := w') trivial hq
  | comparison names kind =>
    constructor <;> intro h <;>
      (rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rs⟩⟩⟩ <;> simp only [FullSsa.ExtPrim.eval] at h ⊢) <;>
      (try simp at h) <;>
      (cases hk : kind.result names a b <;> simp_all [drainProc])
  | isAtom | isTuple | isMap | isCons | isNil =>
    constructor <;> intro h <;>
      (rcases args with _ | ⟨a, _ | ⟨b, rs⟩⟩ <;> simp only [FullSsa.ExtPrim.eval] at h ⊢) <;>
      (try simp at h) <;>
      (try (cases a <;> simp_all [drainProc]))
  | tupleArity n =>
    constructor <;> intro h <;>
      (rcases args with _ | ⟨a, _ | ⟨b, rs⟩⟩ <;> try simp [FullSsa.ExtPrim.eval] at h ⊢) <;>
      (cases a <;> simp_all [FullSsa.ExtPrim.eval, drainProc])
  | makeCons =>
    constructor <;> intro h <;>
      (rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rs⟩⟩⟩ <;> simp only [FullSsa.ExtPrim.eval] at h ⊢) <;>
      (try simp at h) <;>
      simp_all [drainProc]
  | raise kind =>
    constructor <;> intro h <;>
      (rcases args with _ | ⟨a, _ | ⟨b, rs⟩⟩ <;> simp only [FullSsa.ExtPrim.eval] at h ⊢) <;>
      (try simp at h) <;>
      simp_all [drainProc]

/-- **Any quiet `FullSsa.execPrim` step on a non-mailbox, non-`send` primitive commutes
unconditionally with `drainState`** (leaving `process.mailbox` at `enqueueAll s.process.mailbox
pending` and `process.world` at `w'`). -/
theorem fullSsa_execPrim_drain_of_quiet
    {runtime : Runtime World} {s s' : FullMachine.State World}
    {block : FullSsa.PrimBlock} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hnm : isNonMailboxPrim block.op)
    (hq : eraseInternalEvents ev = [])
    (hnext : FullSsa.execPrim runtime s block = .next ev s') :
    FullSsa.execPrim runtime (drainState s pending w') block =
      .next ev { s' with process := { pid := s'.process.pid, reds := s'.process.reds, heap := s'.process.heap, mailbox := CertCheck.WorldAhead.enqueueAll s.process.mailbox pending, world := w' } } ∧
    s'.process.pid = s.process.pid ∧
    s'.process.world = s.process.world := by
  unfold FullSsa.execPrim at hnext ⊢
  cases hargs : block.args.mapM (FullSsa.Operand.read s.frame.regs) with
  | none => simp [hargs] at hnext
  | some args =>
    simp only [show (drainState s pending w').frame.regs = s.frame.regs from rfl, hargs] at hnext ⊢
    cases he : block.op.eval runtime s.currentModule s.process args with
    | malformed => simp [he] at hnext
    | values defs proc tr =>
      rw [he] at hnext
      cases hb : FullSsa.bindResults s.frame.regs block.replacements defs with
      | none => simp [hb] at hnext
      | some params =>
        simp only [hb, FullMachine.State.advance, FullMachine.State.withRegs,
          TracedStep.next.injEq] at hnext
        obtain ⟨rfl, rfl⟩ := hnext
        have ⟨hdev, hpid, hworld⟩ := (prim_eval_drain_of_quiet (exc := ⟨.error, .nil, .nil⟩)
          (pending := pending) (w' := w') hnm hq).1 he
        simp only [show (drainState s pending w').currentModule = s.currentModule from rfl,
          show (drainState s pending w').process = drainProc s.process pending w' from rfl, hdev,
          hb, FullMachine.State.advance, FullMachine.State.withRegs]
        exact ⟨rfl, hpid, hworld⟩
    | failed exc proc tr =>
      rw [he] at hnext
      cases hf : block.failBlock with
      | some target =>
        simp only [hf, FullMachine.jump, FullMachine.State.charge,
          FullMachine.State.atPc] at hnext
        by_cases hle : target ≤ s.frame.point.pc
        · simp only [hle, ↓reduceIte, TracedStep.prepend, TracedStep.next.injEq] at hnext
          obtain ⟨rfl, rfl⟩ := hnext
          rw [eraseInternalEvents_append] at hq
          have ⟨hdev, hpid, hworld⟩ := (prim_eval_drain_of_quiet (defs := []) (pending := pending) (w' := w')
            hnm (List.append_eq_nil_iff.mp hq).1).2 he
          refine ⟨?_, hpid, hworld⟩
          rw [show (drainState s pending w').currentModule = s.currentModule from rfl,
            show (drainState s pending w').process = drainProc s.process pending w' from rfl, hdev]
          simp only [hf, FullMachine.jump, FullMachine.State.charge, FullMachine.State.atPc,
            drainState, drainProc, hle, ↓reduceIte, TracedStep.prepend]
        · simp only [hle, ↓reduceIte, TracedStep.prepend, TracedStep.next.injEq] at hnext
          obtain ⟨rfl, rfl⟩ := hnext
          rw [eraseInternalEvents_append] at hq
          have ⟨hdev, hpid, hworld⟩ := (prim_eval_drain_of_quiet (defs := []) (pending := pending) (w' := w')
            hnm (List.append_eq_nil_iff.mp hq).1).2 he
          refine ⟨?_, hpid, hworld⟩
          rw [show (drainState s pending w').currentModule = s.currentModule from rfl,
            show (drainState s pending w').process = drainProc s.process pending w' from rfl, hdev]
          simp only [hf, FullMachine.jump, FullMachine.State.charge, FullMachine.State.atPc,
            drainState, drainProc, hle, ↓reduceIte, TracedStep.prepend]
      | none =>
        simp only [hf, FullMachine.State.raise] at hnext
        obtain ⟨_, b, hb, hbQ⟩ := eraseInternalEvents_prepend_left hnext hq
        have ⟨huD, hpid, hworld⟩ := unwind_drain (pending := pending) (w' := w') hb
        have htrQ : eraseInternalEvents tr = [] := by
          rw [hb] at hnext
          simp only [TracedStep.prepend, TracedStep.next.injEq] at hnext
          rw [← hnext.1, eraseInternalEvents_append] at hq
          exact (List.append_eq_nil_iff.mp hq).1
        have ⟨hdev, hpid0, hworld0⟩ := (prim_eval_drain_of_quiet (defs := []) (pending := pending) (w' := w')
          hnm htrQ).2 he
        simp only [show (drainState s pending w').currentModule = s.currentModule from rfl, hdev,
          hf, FullMachine.State.raise, drainState, drainProc]
        have huD' : FullMachine.unwind
            { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll s.process.mailbox pending }
            exc s.frame s.stack = .next b { s' with process := { pid := s'.process.pid, reds := s'.process.reds, heap := s'.process.heap, mailbox := CertCheck.WorldAhead.enqueueAll s.process.mailbox pending, world := w' } } := by
          have hgen : ∀ (stk : List FullMachine.Continuation) (fr : FullMachine.Frame)
              (mb : Mailbox),
              FullMachine.unwind proc exc fr stk = .next b s' →
              FullMachine.unwind { proc with world := w', mailbox := mb } exc fr stk =
                .next b { s' with process := { pid := s'.process.pid, reds := s'.process.reds, heap := s'.process.heap, mailbox := mb, world := w' } } := by
            intro stk
            induction stk with
            | nil =>
              intro fr mb hu
              cases hh : fr.handlers with
              | nil => simp [FullMachine.unwind, hh] at hu
              | cons h hs =>
                simp only [FullMachine.unwind, hh, TracedStep.next.injEq] at hu ⊢
                obtain ⟨rfl, rfl⟩ := hu
                exact ⟨rfl, rfl⟩
            | cons cont rest ih =>
              intro fr mb hu
              cases hh : fr.handlers with
              | cons h hs =>
                simp only [FullMachine.unwind, hh, TracedStep.next.injEq] at hu ⊢
                obtain ⟨rfl, rfl⟩ := hu
                exact ⟨rfl, rfl⟩
              | nil =>
                cases hc : cont.callHandler with
                | some h =>
                  simp only [FullMachine.unwind, hh, hc, TracedStep.next.injEq] at hu ⊢
                  obtain ⟨rfl, rfl⟩ := hu
                  exact ⟨rfl, rfl⟩
                | none =>
                  simp only [FullMachine.unwind, hh, hc] at hu ⊢
                  exact ih cont.frame mb hu
          exact hgen s.stack s.frame (CertCheck.WorldAhead.enqueueAll s.process.mailbox pending) hb
        have htr : tr ++ b = ev := by
          rw [hb] at hnext
          simp only [TracedStep.prepend, TracedStep.next.injEq] at hnext
          exact hnext.1
        have hfinal : TracedStep.prepend tr
            (FullMachine.unwind { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll s.process.mailbox pending } exc s.frame s.stack) =
            .next ev { s' with process := { pid := s'.process.pid, reds := s'.process.reds, heap := s'.process.heap, mailbox := CertCheck.WorldAhead.enqueueAll s.process.mailbox pending, world := w' } } := by
          rw [huD']
          simp only [TracedStep.prepend, htr]
        refine ⟨?_, hpid.trans hpid0, hworld.trans hworld0⟩
        have hstep : Prim.eval runtime
            (FullMachine.State.currentModule { frame := s.frame, stack := s.stack, process := drainProc s.process pending w' })
            (drainProc s.process pending w') block.op args =
            .failed exc { pid := proc.pid, reds := proc.reds, heap := proc.heap, mailbox := CertCheck.WorldAhead.enqueueAll s.process.mailbox pending, world := w' } tr := hdev
        dsimp only [drainProc] at hstep
        rw [hstep]
        exact hfinal

private theorem unwind_mailbox_eq {proc : Process World} {exc : Exception}
    {fr : FullMachine.Frame} {stk : List FullMachine.Continuation}
    {ev : Trace} {s' : FullMachine.State World}
    (hu : FullMachine.unwind proc exc fr stk = .next ev s') :
    s'.process.mailbox = proc.mailbox := by
  induction stk generalizing fr with
  | nil =>
    cases hh : fr.handlers with
    | nil => simp [FullMachine.unwind, hh] at hu
    | cons h hs =>
      simp only [FullMachine.unwind, hh, TracedStep.next.injEq] at hu
      exact congrArg (fun x => x.process.mailbox) hu.2.symm
  | cons cont rest ih =>
    cases hh : fr.handlers with
    | cons h hs =>
      simp only [FullMachine.unwind, hh, TracedStep.next.injEq] at hu
      exact congrArg (fun x => x.process.mailbox) hu.2.symm
    | nil =>
      cases hc : cont.callHandler with
      | some h =>
        simp only [FullMachine.unwind, hh, hc, TracedStep.next.injEq] at hu
        exact congrArg (fun x => x.process.mailbox) hu.2.symm
      | none =>
        simp only [FullMachine.unwind, hh, hc] at hu
        exact ih hu

private theorem invokeResolved_mailbox_eq_of_quiet
    {runtime : Runtime World} {exports : FullMachine.Exports}
    {s s' : FullMachine.State World} {modAtom funAtom : Nat}
    {args : List FullVal} {mode : FullMachine.CallMode} {ev : Trace}
    (hq : eraseInternalEvents ev = [])
    (hnext : FullMachine.invokeResolved runtime exports s modAtom funAtom args mode = .next ev s') :
    s'.process.mailbox = s.process.mailbox := by
  unfold FullMachine.invokeResolved at hnext
  cases hexp : exports modAtom funAtom args.length with
  | function pc =>
    rw [hexp] at hnext
    simp only [FullMachine.enterCall] at hnext
    cases mode <;> simp only [TracedStep.next.injEq] at hnext <;>
      first | (obtain ⟨-, rfl⟩ := hnext; rfl) | (cases hs : s.stack <;> simp [hs] at hnext; obtain ⟨-, rfl⟩ := hnext; rfl)
  | undefined =>
    rw [hexp] at hnext
    exact unwind_mailbox_eq hnext
  | builtin =>
    rw [hexp] at hnext
    cases hc : runtime.callBif s.process s.currentModule modAtom funAtom args with
    | mk out rest =>
      rcases rest with ⟨proc, tr⟩
      rw [hc] at hnext; dsimp only at hnext
      obtain ⟨htrQ, b, hb, _⟩ := eraseInternalEvents_prepend_left hnext hq
      have ⟨hpEq, _⟩ := callBif_eq_self_of_quiet htrQ hc
      subst hpEq
      cases out with
      | raised exc => exact unwind_mailbox_eq hb
      | returned val =>
        cases mode with
        | tail =>
          simp only [FullMachine.returnCall, FullMachine.returnValue, FullMachine.returnValues] at hb
          cases hs : s.stack with
          | nil => simp [hs] at hb
          | cons cont rest =>
            simp only [hs] at hb
            cases hw : cont.frame.regs.writeMany (cont.workerDsts.getD [cont.dst]) [val] with
            | none => simp [hw] at hb
            | some regs =>
              simp only [hw, TracedStep.next.injEq] at hb
              exact congrArg (fun x => x.process.mailbox) hb.2.symm
        | keep dst =>
          simp only [FullMachine.returnCall, TracedStep.next.injEq] at hb
          obtain ⟨-, rfl⟩ := hb; rfl
        | keepMany dsts =>
          cases dsts with
          | nil => simp [FullMachine.returnCall] at hb
          | cons d ds =>
            cases ds with
            | nil => simp only [FullMachine.returnCall, TracedStep.next.injEq] at hb; obtain ⟨-, rfl⟩ := hb; rfl
            | cons d2 ds2 =>
              simp only [FullMachine.returnCall] at hb
              cases hw : s.frame.regs.writeMany (d :: d2 :: ds2) [val] with
              | none => simp at hb
              | some regs =>
                cases hb
                all_goals rfl

private theorem invokeExport_mailbox_eq_of_quiet
    {runtime : Runtime World} {exports : FullMachine.Exports} {funs : FullMachine.FunEntries}
    {s s' : FullMachine.State World} {modAtom funAtom : Nat}
    {args : List FullVal} {mode : FullMachine.CallMode} {ev : Trace}
    (hq : eraseInternalEvents ev = [])
    (hnext : FullMachine.invokeExport runtime exports funs s modAtom funAtom args mode = .next ev s') :
    s'.process.mailbox = s.process.mailbox := by
  unfold FullMachine.invokeExport at hnext
  by_cases ha : runtime.isApply modAtom funAtom args.length = true
  · simp only [ha, ↓reduceIte] at hnext
    cases hu : FullMachine.unwrapApply runtime modAtom funAtom args with
    | call m f xs evs cost =>
      rw [hu] at hnext; dsimp only at hnext
      obtain ⟨_, b1, hb1, hb1Q⟩ := eraseInternalEvents_prepend_left hnext hq
      obtain ⟨_, b2, hb2, hb2Q⟩ := eraseInternalEvents_prepend_left hb1 hb1Q
      simpa [FullMachine.State.charge] using invokeResolved_mailbox_eq_of_quiet hb2Q hb2
    | localFun funVal m index arity captures xs evs cost =>
      rw [hu] at hnext; dsimp only at hnext
      obtain ⟨_, b1, hb1, hb1Q⟩ := eraseInternalEvents_prepend_left hnext hq
      obtain ⟨_, b2, hb2, _⟩ := eraseInternalEvents_prepend_left hb1 hb1Q
      unfold FullMachine.enterLocalFun at hb2
      by_cases hlen : xs.length ≠ arity
      · simp only [hlen, ne_eq, not_false_eq_true, ↓reduceIte] at hb2
        simpa [FullMachine.State.charge] using unwind_mailbox_eq hb2
      · simp only [hlen, ne_eq, not_not, ↓reduceIte] at hb2
        cases hf : funs m index with
        | none =>
          simp only [hf] at hb2
          simpa [FullMachine.State.charge] using unwind_mailbox_eq hb2
        | some entry =>
          simp only [hf] at hb2
          by_cases hsig : entry.signature = ⟨arity, captures.length⟩
          · simp only [hsig, ↓reduceIte, FullMachine.enterCall] at hb2
            cases mode <;> simp only [TracedStep.next.injEq] at hb2 <;>
              first | (obtain ⟨-, rfl⟩ := hb2; rfl) | (cases hs : _ <;> simp [hs] at hb2; obtain ⟨-, rfl⟩ := hb2; rfl)
          · simp only [hsig, ↓reduceIte] at hb2
            simpa [FullMachine.State.charge] using unwind_mailbox_eq hb2
    | raise exc evs cost =>
      rw [hu] at hnext; dsimp only at hnext
      obtain ⟨_, b1, hb1, hb1Q⟩ := eraseInternalEvents_prepend_left hnext hq
      obtain ⟨_, b2, hb2, _⟩ := eraseInternalEvents_prepend_left hb1 hb1Q
      simpa [FullMachine.State.charge] using unwind_mailbox_eq hb2
  · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hnext
    exact invokeResolved_mailbox_eq_of_quiet hq hnext

/-- **Any quiet `FullSsa.step` on a non-receive, non-`ext`, non-mailbox, non-`send` block commutes
unconditionally with `drainState`** (unifying `fullSsa_execPrim_drain_of_quiet` and
`fullSsa_execTerm_drain_of_quiet`). -/
theorem fullSsa_step_drain_of_quiet
    {runtime : Runtime World} {p : FullSsa.Program}
    {s s' : FullMachine.State World} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hblock : match (p.blocks s.currentModule)[s.frame.point.pc]? with
      | some (.prim pb) => isNonMailboxPrim pb.op
      | some (.control term) =>
        match term with
        | .recvWait _ _ | .recvWaitForever _ => False
        | _ => True
      | _ => False)
    (hq : eraseInternalEvents ev = [])
    (hnext : FullSsa.step runtime p s = .next ev s') :
    FullSsa.step runtime p (drainState s pending w') =
      .next ev { s' with process := { pid := s'.process.pid, reds := s'.process.reds, heap := s'.process.heap, mailbox := CertCheck.WorldAhead.enqueueAll s.process.mailbox pending, world := w' } } ∧
    s'.process.pid = s.process.pid ∧
    s'.process.world = s.process.world := by
  unfold FullSsa.step at hnext ⊢
  cases hf : (p.blocks s.currentModule)[s.frame.point.pc]? with
  | none => rw [hf] at hblock; exact hblock.elim
  | some blk =>
    rw [hf] at hblock hnext
    simp only [show (drainState s pending w').currentModule = s.currentModule from rfl,
      show (drainState s pending w').frame.point.pc = s.frame.point.pc from rfl, hf]
    cases blk with
    | prim pb => exact fullSsa_execPrim_drain_of_quiet hblock hq hnext
    | control term =>
      have ⟨ht, hp, hw⟩ := fullSsa_execTerm_drain_of_quiet (pending := pending) (w' := w') hblock hq hnext
      have hmb : s'.process.mailbox = s.process.mailbox := by
        simp only [FullSsa.exec] at hnext
        cases term with
        | recvWait _ _ | recvWaitForever _ => exact hblock.elim
        | callImport m f args mode =>
          simp only [FullSsa.execTerm] at hnext
          cases hargs : args.mapM (FullSsa.Operand.read s.frame.regs) with
          | none => simp [hargs] at hnext
          | some vals =>
            rw [hargs] at hnext
            simp only [FullMachine.callExt] at hnext
            obtain ⟨_, b, hb, hbQ⟩ := eraseInternalEvents_prepend_left hnext hq
            simpa [FullMachine.State.charge] using invokeExport_mailbox_eq_of_quiet hbQ hb
        | callApply m f args mode =>
          simp only [FullSsa.execTerm, Option.bind_eq_bind] at hnext
          cases hm : m.read s.frame.regs with
          | none => simp [hm] at hnext
          | some mval =>
            simp only [hm] at hnext
            cases hfn : f.read s.frame.regs with
            | none => simp [hfn] at hnext
            | some fval =>
              simp only [hfn] at hnext
              cases hargs : args.mapM (FullSsa.Operand.read s.frame.regs) with
              | none => simp [hargs] at hnext
              | some vals =>
                simp only [hargs] at hnext
                unfold FullMachine.apply at hnext
                cases mval <;> cases fval <;> try (
                  obtain ⟨_, b1, hb1, _⟩ := eraseInternalEvents_prepend_left hnext hq;
                  simpa [FullMachine.State.charge] using unwind_mailbox_eq hb1)
                obtain ⟨_, b1, hb1, hb1Q⟩ := eraseInternalEvents_prepend_left hnext hq
                obtain ⟨_, b2, hb2, hb2Q⟩ := eraseInternalEvents_prepend_left hb1 hb1Q
                simpa [FullMachine.State.charge] using invokeExport_mailbox_eq_of_quiet hb2Q hb2
        | callClosure fn args mode =>
          simp only [FullSsa.execTerm, Option.bind_eq_bind] at hnext
          cases hfn : fn.read s.frame.regs with
          | none => simp [hfn] at hnext
          | some fval =>
            simp only [hfn] at hnext
            cases hargs : args.mapM (FullSsa.Operand.read s.frame.regs) with
            | none => simp [hargs] at hnext
            | some vals =>
              simp only [hargs] at hnext
              unfold FullMachine.callFun at hnext
              cases fval with
              | fn target caps =>
                cases target with
                | «local» m idx arity =>
                  dsimp only at hnext
                  by_cases hlen : vals.length ≠ arity
                  · rw [if_pos hlen] at hnext
                    obtain ⟨_, b1, hb1, hb1Q⟩ := eraseInternalEvents_prepend_left hnext hq
                    obtain ⟨_, b2, hb2, _⟩ := eraseInternalEvents_prepend_left hb1 hb1Q
                    simpa [FullMachine.State.charge] using unwind_mailbox_eq hb2
                  · rw [if_neg hlen] at hnext
                    cases hfun : p.funs m idx with
                    | none =>
                      simp [hfun] at hnext
                      obtain ⟨_, b1, hb1, hb1Q⟩ := eraseInternalEvents_prepend_left hnext hq
                      obtain ⟨_, b2, hb2, _⟩ := eraseInternalEvents_prepend_left hb1 hb1Q
                      simpa [FullMachine.State.charge] using unwind_mailbox_eq hb2
                    | some entry =>
                      simp only [hfun] at hnext
                      by_cases hsig : entry.signature = ⟨arity, caps.length⟩
                      · simp only [hsig, ↓reduceIte, FullMachine.enterCall, TracedStep.prepend] at hnext
                        cases mode <;> simp only [TracedStep.next.injEq] at hnext <;>
                          first | (obtain ⟨-, rfl⟩ := hnext; rfl) | (cases hs : _ <;> simp [hs] at hnext; obtain ⟨-, rfl⟩ := hnext; rfl)
                      · simp only [hsig, ↓reduceIte] at hnext
                        obtain ⟨_, b1, hb1, hb1Q⟩ := eraseInternalEvents_prepend_left hnext hq
                        obtain ⟨_, b2, hb2, _⟩ := eraseInternalEvents_prepend_left hb1 hb1Q
                        simpa [FullMachine.State.charge] using unwind_mailbox_eq hb2
                | exported m f arity =>
                  dsimp only at hnext
                  by_cases hlen : vals.length = arity
                  · rw [if_pos hlen] at hnext
                    obtain ⟨_, b1, hb1, hb1Q⟩ := eraseInternalEvents_prepend_left hnext hq
                    obtain ⟨_, b2, hb2, hb2Q⟩ := eraseInternalEvents_prepend_left hb1 hb1Q
                    simpa [FullMachine.State.charge] using invokeExport_mailbox_eq_of_quiet hb2Q hb2
                  · rw [if_neg hlen] at hnext
                    obtain ⟨_, b1, hb1, hb1Q⟩ := eraseInternalEvents_prepend_left hnext hq
                    obtain ⟨_, b2, hb2, _⟩ := eraseInternalEvents_prepend_left hb1 hb1Q
                    simpa [FullMachine.State.charge] using unwind_mailbox_eq hb2
                | legacy _ =>
                  dsimp only at hnext
                  obtain ⟨_, b1, hb1, hb1Q⟩ := eraseInternalEvents_prepend_left hnext hq
                  obtain ⟨_, b2, hb2, _⟩ := eraseInternalEvents_prepend_left hb1 hb1Q
                  simpa [FullMachine.State.charge] using unwind_mailbox_eq hb2
              | _ =>
                obtain ⟨_, b1, hb1, _⟩ := eraseInternalEvents_prepend_left hnext hq
                simpa [FullMachine.State.charge] using unwind_mailbox_eq hb1
        | removeTry slot =>
          simp only [FullSsa.execTerm, FullMachine.tryEnd, FullMachine.popHandler] at hnext
          cases hh : s.frame.handlers with
          | nil => simp [hh] at hnext
          | cons h hs =>
            simp only [hh] at hnext
            split at hnext <;> simp at hnext
            obtain ⟨-, rfl⟩ := hnext; rfl
        | landingPad slot =>
          simp only [FullSsa.execTerm, FullMachine.tryCase] at hnext
          cases hc : s.frame.caught with
          | none => simp [hc] at hnext
          | some p =>
            simp only [hc] at hnext
            split at hnext <;> simp at hnext
            obtain ⟨-, rfl⟩ := hnext; rfl
        | finishCatch slot =>
          simp only [FullSsa.execTerm, FullMachine.catchEnd] at hnext
          cases hc : s.frame.caught with
          | none =>
            simp only [hc, FullMachine.popHandler] at hnext
            cases hh : s.frame.handlers with
            | nil => simp [hh] at hnext
            | cons h hs =>
              simp only [hh] at hnext
              split at hnext <;> simp at hnext
              obtain ⟨-, rfl⟩ := hnext; rfl
          | some p =>
            simp only [hc] at hnext
            split at hnext <;> simp at hnext
            obtain ⟨-, rfl⟩ := hnext; rfl
        | checkReductions cost =>
          simp only [FullSsa.execTerm, FullMachine.State.charge, FullMachine.State.advance,
            TracedStep.next.injEq] at hnext
          obtain ⟨-, rfl⟩ := hnext; rfl
        | condBr condition yes no =>
          simp only [FullSsa.execTerm] at hnext
          cases hcond : condition.read s.frame.regs with
          | none => simp [hcond] at hnext
          | some v =>
            cases v <;> simp [hcond] at hnext
            rename_i b
            unfold FullSsa.execEdge at hnext
            cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnext
            · by_cases hle : no.target ≤ s.frame.point.pc <;>
                simp only [FullMachine.jump, FullMachine.State.charge, FullMachine.State.atPc,
                  FullMachine.State.withRegs, hle, ↓reduceIte, TracedStep.prepend] at hnext <;>
                (repeat split at hnext) <;> simp [hle] at hnext <;> (try obtain ⟨-, rfl⟩ := hnext) <;> rfl
            · by_cases hle : yes.target ≤ s.frame.point.pc <;>
                simp only [FullMachine.jump, FullMachine.State.charge, FullMachine.State.atPc,
                  FullMachine.State.withRegs, hle, ↓reduceIte, TracedStep.prepend] at hnext <;>
                (repeat split at hnext) <;> simp [hle] at hnext <;> (try obtain ⟨-, rfl⟩ := hnext) <;> rfl
        | _ =>
          simp only [FullSsa.execTerm] at hnext
          try simp only [FullMachine.State.charge, FullMachine.jump, FullMachine.State.atPc,
            FullMachine.enterCall, FullMachine.returnCall, FullMachine.returnValue,
            FullMachine.returnValues, FullMachine.State.advance, FullMachine.State.withRegs,
            FullMachine.State.raise] at hnext
          repeat (first
            | rfl
            | (exact unwind_mailbox_eq hnext)
            | (obtain ⟨-, rfl⟩ := hnext; rfl)
            | (cases hnext; rfl)
            | (simp only [TracedStep.prepend, TracedStep.next.injEq] at hnext)
            | (split at hnext <;> (try simp at hnext) <;> (try rfl)))
          all_goals first | rfl | exact unwind_mailbox_eq hnext | (simp_all [FullMachine.State.charge, FullMachine.jump, FullMachine.State.atPc, FullMachine.enterCall, FullMachine.returnCall, FullMachine.returnValue, FullMachine.returnValues, FullMachine.State.advance, FullMachine.State.withRegs, FullMachine.State.raise])
      have hst : drainState s' pending w' =
          { s' with process := { pid := s'.process.pid, reds := s'.process.reds, heap := s'.process.heap, mailbox := CertCheck.WorldAhead.enqueueAll s.process.mailbox pending, world := w' } } := by
        simp [drainState, drainProc, hmb]
      exact ⟨by rwa [hst] at ht, hp, hw⟩
    | ext _ => exact hblock.elim

/-- If `invokeResolved` returns a quiet `.next` step, `LiftSsaExt.resolvedReturns` gives the
exact same boolean on `drainState`. -/
private theorem resolvedReturns_drain_of_invokeResolved_quiet
    {runtime : Runtime World} {exports : FullMachine.Exports}
    {s s' : FullMachine.State World} {m f : Nat} {xs : List FullVal} {mode : FullMachine.CallMode}
    {ev : Trace} {pending : List (Bool × FullVal)} {w' : World}
    (hq : eraseInternalEvents ev = [])
    (hnext : FullMachine.invokeResolved runtime exports s m f xs mode = .next ev s') :
    LiftSsaExt.resolvedReturns runtime exports (drainState s pending w') m f xs =
      LiftSsaExt.resolvedReturns runtime exports s m f xs := by
  unfold LiftSsaExt.resolvedReturns
  unfold FullMachine.invokeResolved at hnext
  cases hexp : exports m f xs.length with
  | function _ => simp [hexp]
  | undefined => simp [hexp]
  | builtin =>
    simp only [hexp] at hnext ⊢
    cases hc : runtime.callBif s.process s.currentModule m f xs with
    | mk out rest =>
      cases rest with
      | mk proc tr =>
        rw [hc] at hnext
        dsimp only at hnext
        have htrQ : eraseInternalEvents tr = [] := by
          cases out <;> exact (eraseInternalEvents_prepend_left hnext hq).1
        obtain ⟨hcD, _, _⟩ := callBif_drain_of_quiet (pending := pending) (w' := w') htrQ hc
        change (match (runtime.callBif (drainProc s.process pending w') s.currentModule m f xs).1 with
          | .returned _ => true | .raised _ => false) = _
        rw [hcD]
        rfl

/-- If `invokeExport` returns a quiet `.next` step, `LiftSsaExt.builtinReturns` gives the
exact same boolean on `drainState`. -/
private theorem builtinReturns_drain_of_invokeExport_quiet
    {runtime : Runtime World} {exports : FullMachine.Exports} {funs : FullMachine.FunEntries}
    {s s' : FullMachine.State World} {m f : Nat} {xs : List FullVal} {mode : FullMachine.CallMode}
    {ev : Trace} {pending : List (Bool × FullVal)} {w' : World}
    (hq : eraseInternalEvents ev = [])
    (hnext : FullMachine.invokeExport runtime exports funs s m f xs mode = .next ev s') :
    LiftSsaExt.builtinReturns runtime exports (drainState s pending w') m f xs =
      LiftSsaExt.builtinReturns runtime exports s m f xs := by
  unfold LiftSsaExt.builtinReturns
  unfold FullMachine.invokeExport at hnext
  by_cases happ : runtime.isApply m f xs.length = true
  · simp only [happ, ↓reduceIte] at hnext ⊢
    cases hu : FullMachine.unwrapApply runtime m f xs with
    | call m' f' xs' _ cost =>
      rw [hu] at hnext
      dsimp only at hnext
      obtain ⟨_, b1, hb1, hb1Q⟩ := eraseInternalEvents_prepend_left hnext hq
      obtain ⟨_, b2, hb2, hb2Q⟩ := eraseInternalEvents_prepend_left hb1 hb1Q
      have hchargeD : (drainState s pending w').charge runtime cost =
          ((s.charge runtime cost).1, drainState (s.charge runtime cost).2 pending w') := rfl
      dsimp only
      rw [hchargeD]
      exact resolvedReturns_drain_of_invokeResolved_quiet hb2Q hb2
    | localFun _ => rfl
    | raise _ => rfl
  · simp only [happ, ↓reduceIte] at hnext ⊢
    exact resolvedReturns_drain_of_invokeResolved_quiet hq hnext

/-- If a tail-call `FullSsa.execTerm` returns a quiet `.next` step,
`LiftSsaExt.Program.tailBuiltinReturns` gives the exact same boolean on `drainState`. -/
private theorem tailBuiltinReturns_drain_of_quiet
    {runtime : Runtime World} {p : LiftSsaExt.Program}
    {s s' : FullMachine.State World} {term : FullSsa.Term} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hq : eraseInternalEvents ev = [])
    (hnext : FullSsa.execTerm runtime p.tables s term = .next ev s') :
    p.tailBuiltinReturns runtime (drainState s pending w') term =
      p.tailBuiltinReturns runtime s term := by
  cases term with
  | callImport m f args mode =>
    cases mode with
    | keep _ | keepMany _ => rfl
    | tail =>
      simp only [LiftSsaExt.Program.tailBuiltinReturns]
      simp only [FullSsa.execTerm] at hnext
      cases hargs : args.mapM (FullSsa.Operand.read s.frame.regs) with
      | none => rw [hargs] at hnext; cases hnext
      | some vals =>
        rw [hargs] at hnext
        change _ = _
        have hargsD : args.mapM (FullSsa.Operand.read (drainState s pending w').frame.regs) = some vals := hargs
        rw [hargsD]
        simp only [FullMachine.callExt] at hnext
        obtain ⟨_, b, hb, hbQ⟩ := eraseInternalEvents_prepend_left hnext hq
        exact builtinReturns_drain_of_invokeExport_quiet hbQ hb
  | callApply m f args mode =>
    cases mode with
    | keep _ | keepMany _ => rfl
    | tail =>
      simp only [LiftSsaExt.Program.tailBuiltinReturns]
      simp only [FullSsa.execTerm] at hnext
      cases hm : m.read s.frame.regs with
      | none => simp [hm] at hnext
      | some mv =>
        simp only [hm] at hnext
        cases hf : f.read s.frame.regs with
        | none => simp [hf] at hnext
        | some fv =>
          simp only [hf] at hnext
          cases hargs : args.mapM (FullSsa.Operand.read s.frame.regs) with
          | none => simp [hargs] at hnext
          | some vals =>
            simp only [hargs] at hnext
            have hmD : m.read (drainState s pending w').frame.regs = some mv := hm
            have hfD : f.read (drainState s pending w').frame.regs = some fv := hf
            have hargsD : args.mapM (FullSsa.Operand.read (drainState s pending w').frame.regs) = some vals := hargs
            rw [hmD, hfD, hargsD]
            cases mv <;> cases fv <;> try rfl
            simp only [FullMachine.apply] at hnext
            obtain ⟨_, b1, hb1, hb1Q⟩ := eraseInternalEvents_prepend_left hnext hq
            obtain ⟨_, b2, hb2, hb2Q⟩ := eraseInternalEvents_prepend_left hb1 hb1Q
            exact builtinReturns_drain_of_invokeExport_quiet hb2Q hb2
  | callClosure fn args mode =>
    cases mode with
    | keep _ | keepMany _ => rfl
    | tail =>
      simp only [LiftSsaExt.Program.tailBuiltinReturns]
      simp only [FullSsa.execTerm] at hnext
      cases hfn : fn.read s.frame.regs with
      | none => simp [hfn] at hnext
      | some fv =>
        simp only [hfn] at hnext
        cases hargs : args.mapM (FullSsa.Operand.read s.frame.regs) with
        | none => simp [hargs] at hnext
        | some vals =>
          simp only [hargs] at hnext
          have hfnD : fn.read (drainState s pending w').frame.regs = some fv := hfn
          have hargsD : args.mapM (FullSsa.Operand.read (drainState s pending w').frame.regs) = some vals := hargs
          rw [hfnD, hargsD]
          cases fv with
          | fn target caps =>
            cases target with
            | exported m f arity =>
              dsimp only
              by_cases hlen : vals.length = arity
              · simp only [hlen, beq_self_eq_true, Bool.true_and]
                simp only [FullMachine.callFun, hlen, ↓reduceIte] at hnext
                obtain ⟨_, b1, hb1, hb1Q⟩ := eraseInternalEvents_prepend_left hnext hq
                obtain ⟨_, b2, hb2, hb2Q⟩ := eraseInternalEvents_prepend_left hb1 hb1Q
                exact builtinReturns_drain_of_invokeExport_quiet hb2Q hb2
              · simp only [beq_iff_eq.not.mpr hlen, Bool.false_and]
            | _ => simp only
          | _ => simp only
  | _ => simp only [LiftSsaExt.Program.tailBuiltinReturns]

/-- Non-mailbox, non-`send`, non-`checkTimeout` `LiftSsaExt.Primitive` predicate. -/
private def isNonMailboxLiftPrim : LiftSsaExt.Primitive → Prop
  | .reference op => isNonMailboxPrim op
  | .checkTimeout => False
  | .test op _ =>
    match op with
    | .callBif _ _ | .callSizeBif _ _ | .callTotalBif _ _ => False
    | _ => isNonMailboxPrim op
  | .boxBool inner => isNonMailboxLiftPrim inner
  | _ => True

/-- Any quiet `Prim.eval` `.values` call on a non-mailbox, non-`send` primitive leaves
`proc.mailbox` unchanged. -/
private theorem prim_eval_values_mailbox_eq_of_quiet
    {runtime : Runtime World} {caller : Nat} {proc proc' : Process World}
    {op : Prim} {args : List FullVal} {defs : List FullVal} {tr : Trace}
    (hnm : isNonMailboxPrim op)
    (hq : eraseInternalEvents tr = [])
    (h : Prim.eval runtime caller proc op args = .values defs proc' tr) :
    proc'.mailbox = proc.mailbox := by
  by_cases hbif : match op with
    | .callBif _ _ | .callSizeBif _ _ | .callTotalBif _ _ => True
    | _ => False
  · cases op with
    | callBif m f | callSizeBif m f | callTotalBif m f =>
      simp only [Prim.eval] at h
      split at h <;> (try simp at h)
      all_goals
        cases hc : runtime.callBif proc caller m f args with
        | mk out rest =>
          rcases rest with ⟨p1, t1⟩
          rw [hc] at h; dsimp only at h
          have ⟨hp1, _⟩ := callBif_eq_self_of_quiet (by cases out <;> simp_all) hc
          cases out <;> simp_all
    | _ => exact hbif.elim
  · have hw0 := Spec.Prim.eval_with_mailbox_world (runtime := runtime) (caller := caller)
      (proc := proc) (op := op) (args := args) proc.mailbox proc.world
      (by cases op <;> first | exact hnm | exact hbif trivial | trivial)
    rw [h] at hw0
    have hEq := (PrimOutcome.values.inj hw0.1).2.1
    exact congrArg (fun p => p.mailbox) hEq

/-- Any quiet `Prim.eval` `.failed` call on a non-mailbox, non-`send` primitive leaves
`proc.mailbox` unchanged. -/
private theorem prim_eval_failed_mailbox_eq_of_quiet
    {runtime : Runtime World} {caller : Nat} {proc proc' : Process World}
    {op : Prim} {args : List FullVal} {exc : Exception} {tr : Trace}
    (hnm : isNonMailboxPrim op)
    (hq : eraseInternalEvents tr = [])
    (h : Prim.eval runtime caller proc op args = .failed exc proc' tr) :
    proc'.mailbox = proc.mailbox := by
  by_cases hbif : match op with
    | .callBif _ _ | .callSizeBif _ _ | .callTotalBif _ _ => True
    | _ => False
  · cases op with
    | callBif m f | callSizeBif m f | callTotalBif m f =>
      simp only [Prim.eval] at h
      split at h <;> (try simp at h)
      all_goals
        cases hc : runtime.callBif proc caller m f args with
        | mk out rest =>
          rcases rest with ⟨p1, t1⟩
          rw [hc] at h; dsimp only at h
          have ⟨hp1, _⟩ := callBif_eq_self_of_quiet (by cases out <;> simp_all) hc
          cases out <;> simp_all
    | _ => exact hbif.elim
  · have hw0 := Spec.Prim.eval_with_mailbox_world (runtime := runtime) (caller := caller)
      (proc := proc) (op := op) (args := args) proc.mailbox proc.world
      (by cases op <;> first | exact hnm | exact hbif trivial | trivial)
    rw [h] at hw0
    have hEq := (PrimOutcome.failed.inj hw0.1).2.1
    exact congrArg (fun p => p.mailbox) hEq

/-- Quiet `drainState` commutation + mailbox preservation for `LiftSsaExt.Primitive.eval`
on all `isNonMailboxLiftPrim` primitives. -/
private theorem liftPrim_eval_drain_of_quiet
    {runtime : Runtime World} {caller : Nat} {proc proc' : Process World}
    {op : LiftSsaExt.Primitive} {args : List FullVal}
    {defs : List FullVal} {exc : Exception} {tr : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hnm : isNonMailboxLiftPrim op)
    (hq : eraseInternalEvents tr = []) :
    (op.eval runtime caller proc args = .values defs proc' tr →
      op.eval runtime caller (drainProc proc pending w') args =
        .values defs (drainProc proc' pending w') tr ∧
      proc'.pid = proc.pid ∧ proc'.world = proc.world ∧ proc'.mailbox = proc.mailbox) ∧
    (op.eval runtime caller proc args = .failed exc proc' tr →
      op.eval runtime caller (drainProc proc pending w') args =
        .failed exc (drainProc proc' pending w') tr ∧
      proc'.pid = proc.pid ∧ proc'.world = proc.world ∧ proc'.mailbox = proc.mailbox) := by
  induction op generalizing defs exc tr with
  | reference p =>
    constructor
    · intro h
      obtain ⟨hD, hp, hw⟩ := (prim_eval_drain_of_quiet (op := p) (exc := ⟨.error, .atom 0, .nil⟩) (pending := pending) (w' := w') hnm hq).1 h
      have hmb := prim_eval_values_mailbox_eq_of_quiet hnm hq h
      exact ⟨by simpa [LiftSsaExt.Primitive.eval, drainProc, hmb] using hD, hp, hw, hmb⟩
    · intro h
      obtain ⟨hD, hp, hw⟩ := (prim_eval_drain_of_quiet (op := p) (defs := []) (pending := pending) (w' := w') hnm hq).2 h
      have hmb := prim_eval_failed_mailbox_eq_of_quiet hnm hq h
      exact ⟨by simpa [LiftSsaExt.Primitive.eval, drainProc, hmb] using hD, hp, hw, hmb⟩
  | checkTimeout => exact hnm.elim
  | bsSkipInteger unit =>
    cases args with
    | nil => constructor <;> (intro h; simp [LiftSsaExt.Primitive.eval] at h)
    | cons ctx rest =>
      cases rest with
      | nil => constructor <;> (intro h; simp [LiftSsaExt.Primitive.eval] at h)
      | cons arg rest2 =>
        cases rest2 with
        | cons _ _ => constructor <;> (intro h; simp [LiftSsaExt.Primitive.eval] at h)
        | nil =>
          cases arg with
          | int size =>
            constructor
            · intro h
              obtain ⟨hD, hp, hw⟩ := (prim_eval_drain_of_quiet (op := .bsSkip unit) (exc := ⟨.error, .atom 0, .nil⟩) (pending := pending) (w' := w') trivial hq).1 h
              have hmb := prim_eval_values_mailbox_eq_of_quiet (op := .bsSkip unit) trivial hq h
              exact ⟨by simpa [LiftSsaExt.Primitive.eval, drainProc, hmb] using hD, hp, hw, hmb⟩
            · intro h
              obtain ⟨hD, hp, hw⟩ := (prim_eval_drain_of_quiet (op := .bsSkip unit) (defs := []) (pending := pending) (w' := w') trivial hq).2 h
              have hmb := prim_eval_failed_mailbox_eq_of_quiet (op := .bsSkip unit) trivial hq h
              exact ⟨by simpa [LiftSsaExt.Primitive.eval, drainProc, hmb] using hD, hp, hw, hmb⟩
          | _ =>
            constructor <;> (intro h; simp [LiftSsaExt.Primitive.eval] at h; try (obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩))
  | bsTestTail width =>
    constructor
    · intro h
      obtain ⟨hD, hp, hw⟩ := (prim_eval_drain_of_quiet (op := .bsTestTail width) (exc := ⟨.error, .atom 0, .nil⟩) (pending := pending) (w' := w') trivial hq).1 h
      have hmb := prim_eval_values_mailbox_eq_of_quiet (op := .bsTestTail width) trivial hq h
      exact ⟨by simpa [LiftSsaExt.Primitive.eval, drainProc, hmb] using hD, hp, hw, hmb⟩
    · intro h
      obtain ⟨hD, hp, hw⟩ := (prim_eval_drain_of_quiet (op := .bsTestTail width) (defs := []) (pending := pending) (w' := w') trivial hq).2 h
      have hmb := prim_eval_failed_mailbox_eq_of_quiet (op := .bsTestTail width) trivial hq h
      exact ⟨by simpa [LiftSsaExt.Primitive.eval, drainProc, hmb] using hD, hp, hw, hmb⟩
  | test p boxed =>
    have hw := Spec.Prim.eval_with_mailbox_world (runtime := runtime) (caller := caller)
      (proc := proc) (op := p) (args := args)
      (CertCheck.WorldAhead.enqueueAll proc.mailbox pending) w'
      (by cases p <;> first | exact hnm | exact hnm.elim | trivial)
    have hnm' : isNonMailboxPrim p := by
      cases p <;> first | exact hnm | exact hnm.elim | trivial
    constructor
    · intro h
      simp only [LiftSsaExt.Primitive.eval, FullSsa.ExtPrim.eval] at h ⊢
      cases hev : Prim.eval runtime caller proc p args with
      | malformed => simp [hev] at h
      | values ds p1 t1 =>
        simp only [hev, PrimOutcome.values.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [hev] at hw
        have hmb := prim_eval_values_mailbox_eq_of_quiet hnm' hq hev
        refine ⟨?_, hw.2.1, hw.2.2, hmb⟩
        change (match Prim.eval runtime caller (drainProc proc pending w') p args with
          | PrimOutcome.values _ next events => PrimOutcome.values [if boxed then .atom atomTrue else .bool true] next events
          | PrimOutcome.failed _ _ _ => PrimOutcome.values [if boxed then .atom atomFalse else .bool false] (drainProc proc pending w')
          | PrimOutcome.malformed => PrimOutcome.malformed) = _
        have hw' : Prim.eval runtime caller (drainProc proc pending w') p args =
            .values ds (drainProc p1 pending w') t1 := by
          simpa [drainProc, hmb] using hw.1
        rw [hw']
      | failed ex p1 t1 =>
        simp only [hev, PrimOutcome.values.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [hev] at hw
        exact ⟨by simp [drainProc, hw.1], rfl, rfl, rfl⟩
    · intro h
      simp only [LiftSsaExt.Primitive.eval, FullSsa.ExtPrim.eval] at h ⊢
      cases hev : Prim.eval runtime caller proc p args with
      | malformed => simp [hev] at h
      | values ds p1 t1 => simp [hev] at h
      | failed ex p1 t1 => simp [hev] at h
  | boxBool inner ih =>
    constructor
    · intro h
      simp only [LiftSsaExt.Primitive.eval] at h ⊢
      cases hev : inner.eval runtime caller proc args with
      | malformed => simp [hev] at h
      | failed ex p1 t1 => simp [hev] at h
      | values ds p1 t1 =>
        simp only [hev] at h
        cases ds with
        | cons v rest =>
          cases v <;> cases rest <;> simp only [PrimOutcome.values.injEq] at h <;>
            (obtain ⟨rfl, rfl, rfl⟩ := h;
             obtain ⟨hD, hp, hw, hmb⟩ := (ih (exc := ⟨.error, .atom 0, .nil⟩) hnm hq).1 hev;
             exact ⟨by simp [hD], hp, hw, hmb⟩)
        | nil =>
          simp only [PrimOutcome.values.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨hD, hp, hw, hmb⟩ := (ih (exc := ⟨.error, .atom 0, .nil⟩) hnm hq).1 hev
          exact ⟨by simp [hD], hp, hw, hmb⟩
    · intro h
      simp only [LiftSsaExt.Primitive.eval] at h ⊢
      cases hev : inner.eval runtime caller proc args with
      | malformed => simp [hev] at h
      | values ds p1 t1 =>
        simp only [hev] at h
        cases ds <;> (try cases ‹FullVal›) <;> (try split at h) <;> simp at h
      | failed ex p1 t1 =>
        simp only [hev, PrimOutcome.failed.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨hD, hp, hw, hmb⟩ := (ih (defs := []) hnm hq).2 hev
        exact ⟨by simp [hD], hp, hw, hmb⟩
  | comparison names kind =>
    constructor
    · intro h
      cases args with
      | cons a rest => cases rest with
        | cons b rest2 => cases rest2 with
          | nil =>
            simp only [LiftSsaExt.Primitive.eval] at h ⊢
            cases hc : LiftCompare.comparisonResult names a b kind with
            | none => simp [hc] at h
            | some ans =>
              simp only [hc, PrimOutcome.values.injEq] at h ⊢
              obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
          | cons _ _ => simp [LiftSsaExt.Primitive.eval] at h
        | nil => simp [LiftSsaExt.Primitive.eval] at h
      | nil => simp [LiftSsaExt.Primitive.eval] at h
    · intro h
      cases args with
      | cons a rest => cases rest with
        | cons b rest2 => cases rest2 with
          | nil => simp only [LiftSsaExt.Primitive.eval] at h; cases hc : LiftCompare.comparisonResult names a b kind <;> simp [hc] at h
          | cons _ _ => simp [LiftSsaExt.Primitive.eval] at h
        | nil => simp [LiftSsaExt.Primitive.eval] at h
      | nil => simp [LiftSsaExt.Primitive.eval] at h
  | isAtom | isTuple | isMap | isCons | isNil =>
    constructor
    · intro h
      cases args with
      | cons a rest => cases rest with
        | nil =>
          simp only [LiftSsaExt.Primitive.eval, PrimOutcome.values.injEq] at h ⊢
          obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
        | cons _ _ => simp [LiftSsaExt.Primitive.eval] at h
      | nil => simp [LiftSsaExt.Primitive.eval] at h
    · intro h
      cases args with
      | cons a rest => cases rest with
        | nil => simp [LiftSsaExt.Primitive.eval] at h
        | cons _ _ => simp [LiftSsaExt.Primitive.eval] at h
      | nil => simp [LiftSsaExt.Primitive.eval] at h
  | makeCons =>
    constructor
    · intro h
      cases args with
      | cons a rest => cases rest with
        | cons b rest2 => cases rest2 with
          | nil =>
            simp only [LiftSsaExt.Primitive.eval, PrimOutcome.values.injEq] at h ⊢
            obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
          | cons _ _ => simp [LiftSsaExt.Primitive.eval] at h
        | nil => simp [LiftSsaExt.Primitive.eval] at h
      | nil => simp [LiftSsaExt.Primitive.eval] at h
    · intro h
      cases args with
      | cons a rest => cases rest with
        | cons b rest2 => cases rest2 with
          | nil => simp [LiftSsaExt.Primitive.eval] at h
          | cons _ _ => simp [LiftSsaExt.Primitive.eval] at h
        | nil => simp [LiftSsaExt.Primitive.eval] at h
      | nil => simp [LiftSsaExt.Primitive.eval] at h
  | tupleArity n =>
    constructor
    · intro h
      cases args with
      | cons a rest => cases rest with
        | nil =>
          cases a <;> (try simp [LiftSsaExt.Primitive.eval] at h)
          simp only [LiftSsaExt.Primitive.eval, PrimOutcome.values.injEq] at h ⊢
          obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
        | cons _ _ => simp [LiftSsaExt.Primitive.eval] at h
      | nil => simp [LiftSsaExt.Primitive.eval] at h
    · intro h
      cases args with
      | cons a rest => cases rest with
        | nil => cases a <;> simp [LiftSsaExt.Primitive.eval] at h
        | cons _ _ => simp [LiftSsaExt.Primitive.eval] at h
      | nil => simp [LiftSsaExt.Primitive.eval] at h
  | raise kind =>
    constructor
    · intro h
      cases args with
      | cons a rest => cases rest with
        | nil => simp [LiftSsaExt.Primitive.eval] at h
        | cons _ _ => simp [LiftSsaExt.Primitive.eval] at h
      | nil => simp [LiftSsaExt.Primitive.eval] at h
    · intro h
      cases args with
      | cons a rest => cases rest with
        | nil =>
          simp only [LiftSsaExt.Primitive.eval, PrimOutcome.failed.injEq] at h ⊢
          obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
        | cons _ _ => simp [LiftSsaExt.Primitive.eval] at h
      | nil => simp [LiftSsaExt.Primitive.eval] at h

/-- **Any quiet `LiftSsaExt.exec` on a non-receive, non-`ext`, non-mailbox block commutes
unconditionally with `drainState`** (zero `hbif` premise!). -/
theorem liftSsaExt_exec_drain_of_quiet
    {runtime : Runtime World} {p : LiftSsaExt.Program}
    {s s' : FullMachine.State World} {blk : LiftSsaExt.Block}
    {ev : Trace} {pending : List (Bool × FullVal)} {w' : World}
    (hblock : match blk with
      | .reference (.prim pb) => isNonMailboxPrim pb.op
      | .reference (.control (.recvWait _ _)) | .reference (.control (.recvWaitForever _)) => False
      | .reference (.control _) => True
      | .reference (.ext _) => False
      | .primitive op _ _ _ => isNonMailboxLiftPrim op
      | .caughtPrimitive op _ _ _ => isNonMailboxLiftPrim op
      | .caughtCall (.recvWait _ _) _ | .caughtCall (.recvWaitForever _) _ => False
      | .caughtCall _ _ => True
      | .select _ _ _ _ => True
      | .landing _ _ => True
      | .recvPeek _ _ | .recvWait _ _ | .recvWaitForever => False)
    (hq : eraseInternalEvents ev = [])
    (hextra : match blk with
      | .primitive _ _ _ _ | .caughtPrimitive _ _ _ _ | .caughtCall _ _ =>
        LiftSsaExt.exec runtime p s blk = .next ev s' →
        LiftSsaExt.exec runtime p (drainState s pending w') blk =
          .next ev (drainState s' pending w') ∧
        s'.process.pid = s.process.pid ∧
        s'.process.world = s.process.world
      | _ => True)
    (hnext : LiftSsaExt.exec runtime p s blk = .next ev s') :
    LiftSsaExt.exec runtime p (drainState s pending w') blk =
      .next ev (drainState s' pending w') ∧
    s'.process.pid = s.process.pid ∧
    s'.process.world = s.process.world := by
  have hret_frame : (p.returnInput s).frame = s.frame := by
    unfold LiftSsaExt.Program.returnInput; cases s.stack <;> rfl
  have hret_proc : (p.returnInput s).process = s.process := by
    unfold LiftSsaExt.Program.returnInput; cases s.stack <;> rfl
  cases blk with
  | reference rb =>
    cases rb with
    | prim pb =>
      have ⟨hD, hp, hw⟩ := fullSsa_execPrim_drain_of_quiet (pending := pending) (w' := w') hblock hq hnext
      have hmb : s'.process.mailbox = s.process.mailbox := by
        simp only [LiftSsaExt.exec, FullSsa.exec, FullSsa.execPrim] at hnext
        cases hargs : pb.args.mapM (FullSsa.Operand.read s.frame.regs) with
        | none => simp [hargs] at hnext
        | some vals =>
          rw [hargs] at hnext
          dsimp only at hnext
          cases hev : pb.op.eval runtime s.currentModule s.process vals with
          | malformed => simp [hev] at hnext
          | values defs proc tr =>
            rw [hev] at hnext
            have htrQ : eraseInternalEvents tr = [] := by
              cases hwr : FullSsa.bindResults s.frame.regs pb.replacements defs with
              | none => simp [hwr] at hnext
              | some regs => simp [hwr] at hnext; obtain ⟨rfl, rfl⟩ := hnext; exact hq
            cases hwr : FullSsa.bindResults s.frame.regs pb.replacements defs with
            | none => simp [hwr] at hnext
            | some regs =>
              simp [hwr] at hnext; obtain ⟨rfl, rfl⟩ := hnext
              exact prim_eval_values_mailbox_eq_of_quiet hblock htrQ hev
          | failed exc proc tr =>
            rw [hev] at hnext
            obtain ⟨htrQ, b, hb, _⟩ := eraseInternalEvents_prepend_left hnext hq
            have hmb0 := prim_eval_failed_mailbox_eq_of_quiet hblock htrQ hev
            cases hf : pb.failBlock with
            | some target =>
              rw [hf] at hb; dsimp only at hb
              unfold FullMachine.jump at hb
              by_cases hle : target ≤ s.frame.point.pc <;>
                simp only [FullMachine.State.charge, FullMachine.State.atPc, hle, ↓reduceIte,
                  TracedStep.prepend] at hb <;>
                (repeat split at hb) <;> (try simp at hb) <;> (try obtain ⟨-, rfl⟩ := hb) <;> exact hmb0
            | none =>
              rw [hf] at hb; dsimp only at hb
              exact (unwind_mailbox_eq hb).trans hmb0
      have hst : drainState s' pending w' =
          { s' with process := { pid := s'.process.pid, reds := s'.process.reds, heap := s'.process.heap, mailbox := CertCheck.WorldAhead.enqueueAll s.process.mailbox pending, world := w' } } := by
        simp [drainState, drainProc, hmb]
      exact ⟨by rwa [← hst] at hD, hp, hw⟩
    | ext _ => exact hblock.elim
    | control term =>
      cases term with
      | recvWait _ _ | recvWaitForever _ => exact hblock.elim
      | ret operand =>
        change FullSsa.execTerm runtime p.tables (p.returnInput s) (.ret operand) = .next ev s' at hnext
        change FullSsa.execTerm runtime p.tables (p.returnInput (drainState s pending w')) (.ret operand) =
          .next ev (drainState s' pending w') ∧ _
        rw [liftSsaExt_returnInput_drain]
        have ⟨hD, hp, hw⟩ := fullSsa_execTerm_drain_of_quiet (s := p.returnInput s)
          (pending := pending) (w' := w') trivial hq hnext
        exact ⟨hD, hp.trans (by rw [hret_proc]), hw.trans (by rw [hret_proc])⟩
      | retMany operands =>
        change FullSsa.execTerm runtime p.tables (p.returnInput s) (.retMany operands) = .next ev s' at hnext
        change FullSsa.execTerm runtime p.tables (p.returnInput (drainState s pending w')) (.retMany operands) =
          .next ev (drainState s' pending w') ∧ _
        rw [liftSsaExt_returnInput_drain]
        have ⟨hD, hp, hw⟩ := fullSsa_execTerm_drain_of_quiet (s := p.returnInput s)
          (pending := pending) (w' := w') trivial hq hnext
        exact ⟨hD, hp.trans (by rw [hret_proc]), hw.trans (by rw [hret_proc])⟩
      | callImport m f args mode =>
        cases mode with
        | keep _ | keepMany _ =>
          dsimp only [LiftSsaExt.exec, FullSsa.exec] at hnext ⊢
          exact fullSsa_execTerm_drain_of_quiet trivial hq hnext
        | tail =>
          change p.finishTailCall s (p.tailBuiltinReturns runtime s (.callImport m f args .tail))
            (FullSsa.execTerm runtime p.tables s (.callImport m f args .tail)) = .next ev s' at hnext
          change p.finishTailCall (drainState s pending w')
            (p.tailBuiltinReturns runtime (drainState s pending w') (.callImport m f args .tail))
            (FullSsa.execTerm runtime p.tables (drainState s pending w') (.callImport m f args .tail)) =
            .next ev (drainState s' pending w') ∧ _
          cases ht : FullSsa.execTerm runtime p.tables s (.callImport m f args .tail) with
          | next tev ts =>
            rw [ht] at hnext
            have htev : tev = ev := by
              unfold LiftSsaExt.Program.finishTailCall at hnext
              dsimp only at hnext
              cases hret : p.tailBuiltinReturns runtime s (.callImport m f args .tail) with
              | false => rw [hret] at hnext; exact (TracedStep.next.inj hnext).1
              | true =>
                rw [hret] at hnext
                cases hst : s.stack with
                | nil => rw [hst] at hnext; exact (TracedStep.next.inj hnext).1
                | cons c rs =>
                  rw [hst] at hnext; dsimp only at hnext
                  split at hnext <;> exact (TracedStep.next.inj hnext).1
            subst tev
            rw [tailBuiltinReturns_drain_of_quiet hq ht]
            have ⟨htD, hp, hw⟩ := fullSsa_execTerm_drain_of_quiet (pending := pending) (w' := w') trivial hq ht
            rw [htD]
            have hft := liftSsaExt_finishTailCall_drain p s
              (p.tailBuiltinReturns runtime s (.callImport m f args .tail)) (.next ev ts) pending w'
            dsimp only at hft
            rw [hft, hnext]
            refine ⟨rfl, ?_, ?_⟩ <;>
              (unfold LiftSsaExt.Program.finishTailCall at hnext; dsimp only at hnext;
               cases hret : p.tailBuiltinReturns runtime s (.callImport m f args .tail) with
               | false => rw [hret] at hnext; simp only [TracedStep.next.injEq] at hnext; obtain ⟨_, rfl⟩ := hnext; assumption
               | true =>
                 rw [hret] at hnext
                 cases hst : s.stack with
                 | nil => rw [hst] at hnext; simp only [TracedStep.next.injEq] at hnext; obtain ⟨_, rfl⟩ := hnext; assumption
                 | cons c rs =>
                   rw [hst] at hnext; dsimp only at hnext
                   split at hnext <;> (simp only [TracedStep.next.injEq] at hnext; obtain ⟨_, rfl⟩ := hnext; assumption))
          | done _ _ => rw [ht] at hnext; unfold LiftSsaExt.Program.finishTailCall at hnext; cases hnext
          | blocked _ _ => rw [ht] at hnext; unfold LiftSsaExt.Program.finishTailCall at hnext; cases hnext
          | stuck => rw [ht] at hnext; unfold LiftSsaExt.Program.finishTailCall at hnext; cases hnext
      | callApply m f args mode =>
        cases mode with
        | keep _ | keepMany _ =>
          dsimp only [LiftSsaExt.exec, FullSsa.exec] at hnext ⊢
          exact fullSsa_execTerm_drain_of_quiet trivial hq hnext
        | tail =>
          change p.finishTailCall s (p.tailBuiltinReturns runtime s (.callApply m f args .tail))
            (FullSsa.execTerm runtime p.tables s (.callApply m f args .tail)) = .next ev s' at hnext
          change p.finishTailCall (drainState s pending w')
            (p.tailBuiltinReturns runtime (drainState s pending w') (.callApply m f args .tail))
            (FullSsa.execTerm runtime p.tables (drainState s pending w') (.callApply m f args .tail)) =
            .next ev (drainState s' pending w') ∧ _
          cases ht : FullSsa.execTerm runtime p.tables s (.callApply m f args .tail) with
          | next tev ts =>
            rw [ht] at hnext
            have htev : tev = ev := by
              unfold LiftSsaExt.Program.finishTailCall at hnext
              dsimp only at hnext
              cases hret : p.tailBuiltinReturns runtime s (.callApply m f args .tail) with
              | false => rw [hret] at hnext; exact (TracedStep.next.inj hnext).1
              | true =>
                rw [hret] at hnext
                cases hst : s.stack with
                | nil => rw [hst] at hnext; exact (TracedStep.next.inj hnext).1
                | cons c rs =>
                  rw [hst] at hnext; dsimp only at hnext
                  split at hnext <;> exact (TracedStep.next.inj hnext).1
            subst tev
            rw [tailBuiltinReturns_drain_of_quiet hq ht]
            have ⟨htD, hp, hw⟩ := fullSsa_execTerm_drain_of_quiet (pending := pending) (w' := w') trivial hq ht
            rw [htD]
            have hft := liftSsaExt_finishTailCall_drain p s
              (p.tailBuiltinReturns runtime s (.callApply m f args .tail)) (.next ev ts) pending w'
            dsimp only at hft
            rw [hft, hnext]
            refine ⟨rfl, ?_, ?_⟩ <;>
              (unfold LiftSsaExt.Program.finishTailCall at hnext; dsimp only at hnext;
               cases hret : p.tailBuiltinReturns runtime s (.callApply m f args .tail) with
               | false => rw [hret] at hnext; simp only [TracedStep.next.injEq] at hnext; obtain ⟨_, rfl⟩ := hnext; assumption
               | true =>
                 rw [hret] at hnext
                 cases hst : s.stack with
                 | nil => rw [hst] at hnext; simp only [TracedStep.next.injEq] at hnext; obtain ⟨_, rfl⟩ := hnext; assumption
                 | cons c rs =>
                   rw [hst] at hnext; dsimp only at hnext
                   split at hnext <;> (simp only [TracedStep.next.injEq] at hnext; obtain ⟨_, rfl⟩ := hnext; assumption))
          | done _ _ => rw [ht] at hnext; unfold LiftSsaExt.Program.finishTailCall at hnext; cases hnext
          | blocked _ _ => rw [ht] at hnext; unfold LiftSsaExt.Program.finishTailCall at hnext; cases hnext
          | stuck => rw [ht] at hnext; unfold LiftSsaExt.Program.finishTailCall at hnext; cases hnext
      | callClosure fn args mode =>
        cases mode with
        | keep _ | keepMany _ =>
          dsimp only [LiftSsaExt.exec, FullSsa.exec] at hnext ⊢
          exact fullSsa_execTerm_drain_of_quiet trivial hq hnext
        | tail =>
          change p.finishTailCall s (p.tailBuiltinReturns runtime s (.callClosure fn args .tail))
            (FullSsa.execTerm runtime p.tables s (.callClosure fn args .tail)) = .next ev s' at hnext
          change p.finishTailCall (drainState s pending w')
            (p.tailBuiltinReturns runtime (drainState s pending w') (.callClosure fn args .tail))
            (FullSsa.execTerm runtime p.tables (drainState s pending w') (.callClosure fn args .tail)) =
            .next ev (drainState s' pending w') ∧ _
          cases ht : FullSsa.execTerm runtime p.tables s (.callClosure fn args .tail) with
          | next tev ts =>
            rw [ht] at hnext
            have htev : tev = ev := by
              unfold LiftSsaExt.Program.finishTailCall at hnext
              dsimp only at hnext
              cases hret : p.tailBuiltinReturns runtime s (.callClosure fn args .tail) with
              | false => rw [hret] at hnext; exact (TracedStep.next.inj hnext).1
              | true =>
                rw [hret] at hnext
                cases hst : s.stack with
                | nil => rw [hst] at hnext; exact (TracedStep.next.inj hnext).1
                | cons c rs =>
                  rw [hst] at hnext; dsimp only at hnext
                  split at hnext <;> exact (TracedStep.next.inj hnext).1
            subst tev
            rw [tailBuiltinReturns_drain_of_quiet hq ht]
            have ⟨htD, hp, hw⟩ := fullSsa_execTerm_drain_of_quiet (pending := pending) (w' := w') trivial hq ht
            rw [htD]
            have hft := liftSsaExt_finishTailCall_drain p s
              (p.tailBuiltinReturns runtime s (.callClosure fn args .tail)) (.next ev ts) pending w'
            dsimp only at hft
            rw [hft, hnext]
            refine ⟨rfl, ?_, ?_⟩ <;>
              (unfold LiftSsaExt.Program.finishTailCall at hnext; dsimp only at hnext;
               cases hret : p.tailBuiltinReturns runtime s (.callClosure fn args .tail) with
               | false => rw [hret] at hnext; simp only [TracedStep.next.injEq] at hnext; obtain ⟨_, rfl⟩ := hnext; assumption
               | true =>
                 rw [hret] at hnext
                 cases hst : s.stack with
                 | nil => rw [hst] at hnext; simp only [TracedStep.next.injEq] at hnext; obtain ⟨_, rfl⟩ := hnext; assumption
                 | cons c rs =>
                   rw [hst] at hnext; dsimp only at hnext
                   split at hnext <;> (simp only [TracedStep.next.injEq] at hnext; obtain ⟨_, rfl⟩ := hnext; assumption))
          | done _ _ => rw [ht] at hnext; unfold LiftSsaExt.Program.finishTailCall at hnext; cases hnext
          | blocked _ _ => rw [ht] at hnext; unfold LiftSsaExt.Program.finishTailCall at hnext; cases hnext
          | stuck => rw [ht] at hnext; unfold LiftSsaExt.Program.finishTailCall at hnext; cases hnext
      | branch _ | condBr _ _ _ | callDirect _ _ _ | reenterLocal _ _
      | callWorker _ _ _ _ | checkReductions _ | installHandler _ _
      | removeTry _ | landingPad _ | raiseTryClause _ | finishCatch _
      | throwException _ _ _ =>
        dsimp only [LiftSsaExt.exec, FullSsa.exec] at hnext ⊢
        exact fullSsa_execTerm_drain_of_quiet trivial hq hnext
  | primitive _ _ _ _ => exact hextra hnext
  | caughtPrimitive _ _ _ _ => exact hextra hnext
  | caughtCall _ _ => exact hextra hnext
  | select kind operand cases fallback =>
    dsimp only [LiftSsaExt.exec] at hnext ⊢
    cases hread : operand.read s.frame.regs with
    | none => rw [hread] at hnext; cases hnext
    | some v =>
      rw [hread] at hnext; dsimp only at hnext ⊢
      unfold FullSsa.execEdge at hnext ⊢
      cases hargs : (LiftSsaExt.selectDestination kind v cases fallback).arguments.mapM
          (fun (dst, op) => (op.read s.frame.regs).map (dst, ·)) with
      | none => rw [hargs] at hnext; cases hnext
      | some args =>
        rw [hargs] at hnext; dsimp only at hnext ⊢
        unfold FullMachine.jump at hnext ⊢
        simp only [FullMachine.State.charge, FullMachine.State.withRegs] at hnext ⊢
        by_cases hle : (LiftSsaExt.selectDestination kind v cases fallback).target ≤ s.frame.point.pc <;>
          simp only [show (drainState s pending w').frame.point.pc = s.frame.point.pc from rfl,
            hle, ↓reduceIte, TracedStep.next.injEq] at hnext ⊢
        · obtain ⟨rfl, rfl⟩ := hnext
          refine ⟨?_, rfl, rfl⟩
          simp only [show (drainState s pending w').frame.regs = s.frame.regs from rfl, hread, hargs,
            show (drainState s pending w').frame.point.pc = s.frame.point.pc from rfl, hle, ↓reduceIte]
          rfl
        · obtain ⟨rfl, rfl⟩ := hnext
          refine ⟨?_, rfl, rfl⟩
          simp only [show (drainState s pending w').frame.regs = s.frame.regs from rfl, hread, hargs,
            show (drainState s pending w').frame.point.pc = s.frame.point.pc from rfl, hle, ↓reduceIte]
          rfl
  | landing kind writes =>
    dsimp only [LiftSsaExt.exec] at hnext ⊢
    cases hc : s.frame.caught with
    | none => rw [hc] at hnext; cases hnext
    | some p =>
      rcases p with ⟨h, exc⟩
      rw [hc] at hnext; dsimp only at hnext ⊢
      by_cases hkind : h.kind = kind
      · simp only [hkind, ↓reduceIte] at hnext
        cases hbind : FullSsa.bindResults s.frame.regs writes (LiftSsaExt.landingValues runtime kind exc) with
        | none => rw [hbind] at hnext; cases hnext
        | some regs =>
          rw [hbind] at hnext; simp only [TracedStep.next.injEq] at hnext
          obtain ⟨rfl, rfl⟩ := hnext
          refine ⟨?_, rfl, rfl⟩
          simp only [show (drainState s pending w').frame.caught = some (h, exc) from hc,
            hkind, ↓reduceIte, show (drainState s pending w').frame.regs = s.frame.regs from rfl,
            hbind]
          rfl
      · simp only [hkind, ↓reduceIte] at hnext
        cases hnext
  | recvPeek _ _ | recvWait _ _ | recvWaitForever => exact hblock.elim

/-- **Any quiet `LiftSsaExt.step` on a non-receive, non-`ext`, non-mailbox block commutes
unconditionally with `drainState`** (zero `hbif` premise!). -/
theorem liftSsaExt_step_drain_of_quiet
    {runtime : Runtime World} {p : LiftSsaExt.Program}
    {s s' : FullMachine.State World} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hblock : match p.fetch s.frame.point with
      | some (.reference (.prim pb)) => isNonMailboxPrim pb.op
      | some (.reference (.control (.recvWait _ _)))
      | some (.reference (.control (.recvWaitForever _))) => False
      | some (.reference (.control _)) => True
      | some (.reference (.ext _)) => False
      | some (.primitive op _ _ _) => isNonMailboxLiftPrim op
      | some (.caughtPrimitive op _ _ _) => isNonMailboxLiftPrim op
      | some (.caughtCall (.recvWait _ _) _)
      | some (.caughtCall (.recvWaitForever _) _) => False
      | some (.caughtCall _ _) => True
      | some (.select _ _ _ _) => True
      | some (.landing _ _) => True
      | _ => False)
    (hq : eraseInternalEvents ev = [])
    (hextra : match p.fetch s.frame.point with
      | some (blk@(.primitive _ _ _ _))
      | some (blk@(.caughtPrimitive _ _ _ _))
      | some (blk@(.caughtCall _ _)) =>
        LiftSsaExt.exec runtime p s blk = .next ev s' →
        LiftSsaExt.exec runtime p (drainState s pending w') blk =
          .next ev (drainState s' pending w') ∧
        s'.process.pid = s.process.pid ∧
        s'.process.world = s.process.world
      | _ => True)
    (hnext : LiftSsaExt.step runtime p s = .next ev s') :
    LiftSsaExt.step runtime p (drainState s pending w') =
      .next ev (drainState s' pending w') ∧
    s'.process.pid = s.process.pid ∧
    s'.process.world = s.process.world := by
  cases p with
  | reference code =>
    have hretId : ∀ u : FullMachine.State World,
        (LiftSsaExt.Program.reference code).returnInput u = u := by
      intro u; rcases u with ⟨fr, stk, pr⟩
      cases stk <;> simp [LiftSsaExt.Program.returnInput, LiftSsaExt.Program.returnCaller_reference]
    dsimp only [LiftSsaExt.step] at hnext ⊢
    cases hf : (code.blocks s.currentModule)[s.frame.point.pc]? with
    | none =>
      rw [LiftSsaExt.Program.fetch, show s.frame.point.modAtom = s.currentModule from rfl, hf] at hblock
      exact hblock.elim
    | some rb =>
      rw [LiftSsaExt.Program.fetch, show s.frame.point.modAtom = s.currentModule from rfl, hf] at hblock
      have hblk : match (LiftSsaExt.Block.reference rb) with
        | .reference (.prim pb) => isNonMailboxPrim pb.op
        | .reference (.control (.recvWait _ _)) | .reference (.control (.recvWaitForever _)) => False
        | .reference (.control _) => True
        | .reference (.ext _) => False
        | .primitive op _ _ _ => isNonMailboxLiftPrim op
        | .caughtPrimitive op _ _ _ => isNonMailboxLiftPrim op
        | .caughtCall (.recvWait _ _) _ | .caughtCall (.recvWaitForever _) _ => False
        | .caughtCall _ _ => True
        | .select _ _ _ _ => True
        | .landing _ _ => True
        | .recvPeek _ _ | .recvWait _ _ | .recvWaitForever => False := by
        cases rb with
        | prim pb => exact hblock
        | ext e => exact hblock.elim
        | control term => cases term <;> exact hblock
      have hnext' : LiftSsaExt.exec runtime (.reference code) s (.reference rb) = .next ev s' := by
        unfold FullSsa.step at hnext
        rw [hf] at hnext
        cases rb with
        | prim pb => exact hnext
        | ext e => exact hblock.elim
        | control term =>
          cases term with
          | ret _ | retMany _ =>
            simpa [LiftSsaExt.exec, FullSsa.exec, hretId, LiftSsaExt.Program.tables] using hnext
          | callImport _ _ _ mode | callApply _ _ _ mode | callClosure _ _ mode =>
            cases mode <;> simpa [LiftSsaExt.exec, FullSsa.exec,
              LiftSsaExt.Program.finishTailCall_reference, LiftSsaExt.Program.tables] using hnext
          | _ => exact hnext
      obtain ⟨hD, hp, hw⟩ := liftSsaExt_exec_drain_of_quiet (p := .reference code) hblk hq trivial hnext'
      refine ⟨?_, hp, hw⟩
      unfold FullSsa.step
      simp only [show (drainState s pending w').currentModule = s.currentModule from rfl,
        show (drainState s pending w').frame.point.pc = s.frame.point.pc from rfl, hf]
      cases rb with
      | prim pb => exact hD
      | ext e => exact hblock.elim
      | control term =>
        cases term with
        | ret _ | retMany _ =>
          simpa [LiftSsaExt.exec, FullSsa.exec, hretId, LiftSsaExt.Program.tables] using hD
        | callImport _ _ _ mode | callApply _ _ _ mode | callClosure _ _ mode =>
          cases mode <;> simpa [LiftSsaExt.exec, FullSsa.exec,
            LiftSsaExt.Program.finishTailCall_reference, LiftSsaExt.Program.tables] using hD
        | _ => exact hD
  | extended tables blocks =>
    dsimp only [LiftSsaExt.step] at hnext ⊢
    cases hf : (blocks s.currentModule)[s.frame.point.pc]? with
    | none =>
      rw [LiftSsaExt.Program.fetch, show s.frame.point.modAtom = s.currentModule from rfl, hf] at hblock
      exact hblock.elim
    | some blk =>
      rw [LiftSsaExt.Program.fetch, show s.frame.point.modAtom = s.currentModule from rfl, hf] at hblock
      rw [LiftSsaExt.Program.fetch, show s.frame.point.modAtom = s.currentModule from rfl, hf] at hextra
      rw [hf] at hnext
      rw [show (drainState s pending w').currentModule = s.currentModule from rfl,
        show (drainState s pending w').frame.point.pc = s.frame.point.pc from rfl, hf]
      cases blk with
      | reference rb =>
        cases rb with
        | prim pb => exact liftSsaExt_exec_drain_of_quiet (p := .extended tables blocks) hblock hq trivial hnext
        | ext _ => exact hblock.elim
        | control t =>
          cases t <;> first | exact hblock.elim | exact liftSsaExt_exec_drain_of_quiet (p := .extended tables blocks) trivial hq trivial hnext
      | caughtCall t _ =>
        cases t <;> first | exact hblock.elim | exact liftSsaExt_exec_drain_of_quiet (p := .extended tables blocks) trivial hq hextra hnext
      | recvPeek _ _ | recvWait _ _ | recvWaitForever => exact hblock.elim
      | primitive _ _ _ _ | caughtPrimitive _ _ _ _ =>
        exact liftSsaExt_exec_drain_of_quiet (p := .extended tables blocks) hblock hq hextra hnext
      | select _ _ _ _ | landing _ _ =>
        exact liftSsaExt_exec_drain_of_quiet (p := .extended tables blocks) trivial hq trivial hnext

/-- **Any quiet `FullBeam.exec` on a non-receive, non-NIF, non-mailbox instruction commutes
unconditionally with `drainState`** (zero `hbif` premise!). -/
theorem fullBeam_exec_drain_of_quiet
    {runtime : Runtime World} {p : FullBeam.Program}
    {s s' : FullMachine.State World} {ins : FullBeam.Instr}
    {ev : Trace} {pending : List (Bool × FullVal)} {w' : World}
    (hins : match ins with
      | .waitTimeout _ _ | .wait _ | .nifStart _ _ _ => False
      | .exec op _ _ _ => isNonMailboxPrim op
      | _ => True)
    (hq : eraseInternalEvents ev = [])
    (hnext : FullBeam.exec runtime p s ins = .next ev s') :
    FullBeam.exec runtime p (drainState s pending w') ins =
      .next ev (drainState s' pending w') ∧
    s'.process.pid = s.process.pid ∧
    s'.process.world = s.process.world := by
  cases ins with
  | waitTimeout _ _ | wait _ | nifStart _ _ _ => exact hins.elim
  | exec op args dsts fail =>
    dsimp only [FullBeam.exec] at hnext ⊢
    cases hargs : args.mapM (FullBeam.Src.read s.frame.regs) with
    | none => rw [hargs] at hnext; cases hnext
    | some vs =>
      have hargsD : args.mapM (FullBeam.Src.read (drainState s pending w').frame.regs) = some vs := hargs
      rw [hargs] at hnext; rw [hargsD]; dsimp only at hnext ⊢
      cases hev : op.eval runtime s.currentModule s.process vs with
      | malformed => rw [hev] at hnext; cases hnext
      | values defs proc tr =>
        rw [hev] at hnext; dsimp only at hnext ⊢
        cases hwr : s.frame.regs.writeMany dsts defs with
        | none => rw [hwr] at hnext; cases hnext
        | some regs =>
          rw [hwr] at hnext; simp only [TracedStep.next.injEq] at hnext
          obtain ⟨rfl, rfl⟩ := hnext
          obtain ⟨hED, hp, hw⟩ := (prim_eval_drain_of_quiet (op := op) (exc := ⟨.error, .atom 0, .nil⟩)
            (pending := pending) (w' := w') hins hq).1 hev
          have hmb := prim_eval_values_mailbox_eq_of_quiet hins hq hev
          refine ⟨?_, hp, hw⟩
          have hED' : Prim.eval runtime s.currentModule (drainState s pending w').process op vs =
              PrimOutcome.values defs
                { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll s.process.mailbox pending } tr := hED
          rw [show (drainState s pending w').currentModule = s.currentModule from rfl, hED']
          dsimp only
          rw [show (drainState s pending w').frame.regs = s.frame.regs from rfl, hwr]
          simp only [drainState, drainProc, hmb]
          rfl
      | failed exc proc tr =>
        rw [hev] at hnext; dsimp only at hnext ⊢
        obtain ⟨htrQ, b, hb, _⟩ := eraseInternalEvents_prepend_left hnext hq
        obtain ⟨hED, hp, hw⟩ := (prim_eval_drain_of_quiet (op := op) (defs := [])
          (pending := pending) (w' := w') hins htrQ).2 hev
        have hmb := prim_eval_failed_mailbox_eq_of_quiet hins htrQ hev
        rw [show (drainState s pending w').currentModule = s.currentModule from rfl,
          show (drainState s pending w').process = drainProc s.process pending w' from rfl, hED]
        cases fail with
        | some pc =>
          dsimp only at hnext ⊢
          cases hj : FullMachine.jump runtime { s with process := proc } pc with
          | next jtr js =>
            rw [hj] at hnext
            have hjD : FullMachine.jump runtime { drainState s pending w' with
                process := { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll s.process.mailbox pending } } pc =
                .next jtr (drainState js pending w') := by
              unfold FullMachine.jump at hj ⊢
              simp only [FullMachine.State.charge] at hj ⊢
              by_cases hle : pc ≤ s.frame.point.pc
              · simp only [show ({ s with process := proc } : FullMachine.State World).frame.point.pc = s.frame.point.pc from rfl,
                  hle, ↓reduceIte, TracedStep.next.injEq] at hj
                obtain ⟨rfl, rfl⟩ := hj
                simp only [drainState, drainProc, FullMachine.State.atPc, hle, ↓reduceIte, hmb]
              · simp only [show ({ s with process := proc } : FullMachine.State World).frame.point.pc = s.frame.point.pc from rfl,
                  hle, ↓reduceIte, TracedStep.next.injEq] at hj
                obtain ⟨rfl, rfl⟩ := hj
                simp only [drainState, drainProc, FullMachine.State.atPc, hle, ↓reduceIte, hmb]
            rw [hjD]
            simp only [TracedStep.prepend, TracedStep.next.injEq] at hnext ⊢
            obtain ⟨rfl, rfl⟩ := hnext
            have ⟨hjp, hjw⟩ : js.process.pid = proc.pid ∧ js.process.world = proc.world := by
              unfold FullMachine.jump at hj; simp only [FullMachine.State.charge] at hj
              by_cases hle : pc ≤ s.frame.point.pc <;>
                (simp only [show ({ s with process := proc } : FullMachine.State World).frame.point.pc = s.frame.point.pc from rfl,
                  hle, ↓reduceIte, TracedStep.next.injEq] at hj;
                 obtain ⟨_, rfl⟩ := hj; exact ⟨rfl, rfl⟩)
            exact ⟨⟨rfl, rfl⟩, hjp.trans hp, hjw.trans hw⟩
          | done _ _ => rw [hj] at hnext; cases hnext
          | blocked _ _ => rw [hj] at hnext; cases hnext
          | stuck => rw [hj] at hnext; cases hnext
        | none =>
          dsimp only at hnext ⊢
          cases hu : FullMachine.State.raise { s with process := proc } exc with
          | next utr us =>
            rw [hu] at hnext
            have ⟨huD, hup, huw⟩ := unwind_drain (proc := proc) (pending := pending) (w' := w') hu
            change FullMachine.State.raise { drainState s pending w' with
                process := { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending } } exc =
                .next utr (drainState us pending w') at huD
            rw [hmb] at huD
            rw [huD]
            simp only [TracedStep.prepend, TracedStep.next.injEq] at hnext ⊢
            obtain ⟨rfl, rfl⟩ := hnext
            exact ⟨⟨rfl, rfl⟩, hup.trans hp, huw.trans hw⟩
          | done _ _ => rw [hu] at hnext; cases hnext
          | blocked _ _ => rw [hu] at hnext; cases hnext
          | stuck => rw [hu] at hnext; cases hnext
  | callExt modAtom funAtom args mode =>
    dsimp only [FullBeam.exec] at hnext ⊢
    cases hargs : args.mapM (FullBeam.Src.read s.frame.regs) with
    | none => rw [hargs] at hnext; cases hnext
    | some vs =>
      have hargsD : args.mapM (FullBeam.Src.read (drainState s pending w').frame.regs) = some vs := hargs
      rw [hargs] at hnext; rw [hargsD]; dsimp only at hnext ⊢
      exact callExt_drain_of_quiet hq hnext
  | callFun funArg args mode =>
    dsimp only [FullBeam.exec] at hnext ⊢
    cases hfn : funArg.read s.frame.regs with
    | none => rw [hfn] at hnext; cases hnext
    | some fv =>
      cases hargs : args.mapM (FullBeam.Src.read s.frame.regs) with
      | none => rw [hfn, hargs] at hnext; cases hnext
      | some vs =>
        have hfnD : funArg.read (drainState s pending w').frame.regs = some fv := hfn
        have hargsD : args.mapM (FullBeam.Src.read (drainState s pending w').frame.regs) = some vs := hargs
        rw [hfn, hargs] at hnext; rw [hfnD, hargsD]; dsimp only at hnext ⊢
        exact callFun_drain_of_quiet hq hnext
  | apply modArg funArg args mode =>
    dsimp only [FullBeam.exec] at hnext ⊢
    cases hm : modArg.read s.frame.regs with
    | none => rw [hm] at hnext; cases hnext
    | some mv =>
      cases hfn : funArg.read s.frame.regs with
      | none => rw [hm, hfn] at hnext; cases hnext
      | some fv =>
        cases hargs : args.mapM (FullBeam.Src.read s.frame.regs) with
        | none => rw [hm, hfn, hargs] at hnext; cases hnext
        | some vs =>
          have hmD : modArg.read (drainState s pending w').frame.regs = some mv := hm
          have hfnD : funArg.read (drainState s pending w').frame.regs = some fv := hfn
          have hargsD : args.mapM (FullBeam.Src.read (drainState s pending w').frame.regs) = some vs := hargs
          rw [hm, hfn, hargs] at hnext; rw [hmD, hfnD, hargsD]; dsimp only at hnext ⊢
          exact apply_drain_of_quiet hq hnext
  | jump pc =>
    dsimp only [FullBeam.exec] at hnext ⊢
    unfold FullMachine.jump at hnext ⊢
    simp only [FullMachine.State.charge] at hnext ⊢
    by_cases hle : pc ≤ s.frame.point.pc <;>
      simp only [show (drainState s pending w').frame.point.pc = s.frame.point.pc from rfl,
        hle, ↓reduceIte, TracedStep.next.injEq] at hnext ⊢
    · obtain ⟨rfl, rfl⟩ := hnext; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := hnext; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  | tryEnter slot target =>
    dsimp only [FullBeam.exec] at hnext ⊢
    unfold FullMachine.pushHandler at hnext ⊢
    simp only [TracedStep.next.injEq] at hnext
    obtain ⟨rfl, rfl⟩ := hnext; exact ⟨rfl, rfl, rfl⟩
  | tryEnd slot =>
    dsimp only [FullBeam.exec] at hnext ⊢
    unfold FullMachine.tryEnd FullMachine.popHandler at hnext ⊢
    cases hh : s.frame.handlers with
    | nil => rw [hh] at hnext; cases hnext
    | cons hd tl =>
      rw [hh] at hnext
      simp only [show (drainState s pending w').frame.handlers = hd :: tl from hh]
      by_cases hc : (hd.slot == slot && hd.kind == .tryHandler) = true
      · simp only [hc, ↓reduceIte, TracedStep.next.injEq] at hnext ⊢
        obtain ⟨rfl, rfl⟩ := hnext; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hnext; cases hnext
  | tryCase slot =>
    dsimp only [FullBeam.exec] at hnext ⊢
    unfold FullMachine.tryCase at hnext ⊢
    cases hc : s.frame.caught with
    | none => rw [hc] at hnext; cases hnext
    | some pair =>
      rw [hc] at hnext
      simp only [show (drainState s pending w').frame.caught = some pair from hc]
      by_cases hcond : (pair.1.slot == slot && pair.1.kind == .tryHandler) = true
      · simp only [hcond, ↓reduceIte, TracedStep.next.injEq] at hnext ⊢
        obtain ⟨rfl, rfl⟩ := hnext; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hnext; cases hnext
  | tryCaseEnd arg =>
    dsimp only [FullBeam.exec] at hnext ⊢
    cases harg : arg.read s.frame.regs with
    | none => rw [harg] at hnext; cases hnext
    | some v =>
      rw [harg] at hnext
      simp only [show arg.read (drainState s pending w').frame.regs = some v from harg]
      exact unwind_drain hnext
  | catchEnter slot target =>
    dsimp only [FullBeam.exec] at hnext ⊢
    unfold FullMachine.pushHandler at hnext ⊢
    simp only [TracedStep.next.injEq] at hnext
    obtain ⟨rfl, rfl⟩ := hnext; exact ⟨rfl, rfl, rfl⟩
  | catchEnd slot =>
    dsimp only [FullBeam.exec] at hnext ⊢
    unfold FullMachine.catchEnd at hnext ⊢
    cases hc : s.frame.caught with
    | none =>
      rw [hc] at hnext
      simp only [show (drainState s pending w').frame.caught = none from hc, FullMachine.popHandler] at hnext ⊢
      cases hh : s.frame.handlers with
      | nil => rw [hh] at hnext; cases hnext
      | cons hd tl =>
        rw [hh] at hnext
        simp only [show (drainState s pending w').frame.handlers = hd :: tl from hh]
        by_cases hcond : (hd.slot == slot && hd.kind == .catchHandler) = true
        · simp only [hcond, ↓reduceIte, TracedStep.next.injEq] at hnext ⊢
          obtain ⟨rfl, rfl⟩ := hnext; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hnext; cases hnext
    | some pair =>
      rw [hc] at hnext
      simp only [show (drainState s pending w').frame.caught = some pair from hc]
      by_cases hcond : (pair.1.slot == slot && pair.1.kind == .catchHandler) = true
      · simp only [hcond, ↓reduceIte, TracedStep.next.injEq] at hnext ⊢
        obtain ⟨rfl, rfl⟩ := hnext; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hnext; cases hnext
  | raise cls reason stacktrace =>
    dsimp only [FullBeam.exec] at hnext ⊢
    cases hr : reason.read s.frame.regs with
    | none => rw [hr] at hnext; cases hnext
    | some rv =>
      cases hs : stacktrace.read s.frame.regs with
      | none => rw [hr, hs] at hnext; cases hnext
      | some sv =>
        rw [hr, hs] at hnext
        simp only [show reason.read (drainState s pending w').frame.regs = some rv from hr,
          show stacktrace.read (drainState s pending w').frame.regs = some sv from hs]
        exact unwind_drain hnext
  | callLocal target args mode =>
    dsimp only [FullBeam.exec] at hnext ⊢
    cases hargs : args.mapM (FullBeam.Src.read s.frame.regs) with
    | none => rw [hargs] at hnext; cases hnext
    | some vs =>
      rw [hargs] at hnext
      simp only [show args.mapM (FullBeam.Src.read (drainState s pending w').frame.regs) = some vs from hargs]
      cases mode <;> simp only [FullMachine.enterCall, TracedStep.next.injEq] at hnext ⊢
      · obtain ⟨rfl, rfl⟩ := hnext; exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := hnext; exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := hnext; exact ⟨rfl, rfl, rfl⟩
  | redsCheck cost =>
    dsimp only [FullBeam.exec] at hnext ⊢
    simp only [FullMachine.State.charge, FullMachine.State.advance, TracedStep.next.injEq] at hnext ⊢
    obtain ⟨rfl, rfl⟩ := hnext; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  | ret arg =>
    dsimp only [FullBeam.exec] at hnext ⊢
    cases harg : arg.read s.frame.regs with
    | none => rw [harg] at hnext; cases hnext
    | some v =>
      rw [harg] at hnext
      simp only [show arg.read (drainState s pending w').frame.regs = some v from harg]
      unfold FullMachine.returnValue FullMachine.returnValues at hnext ⊢
      cases hs : s.stack with
      | nil => simp [hs] at hnext
      | cons c rs =>
        rw [hs] at hnext
        simp only [show (drainState s pending w').stack = c :: rs from hs]
        cases hwr : c.frame.regs.writeMany (c.workerDsts.getD [c.dst]) [v] with
        | none => simp [hwr] at hnext
        | some regs =>
          simp only [hwr, TracedStep.next.injEq] at hnext ⊢
          obtain ⟨rfl, rfl⟩ := hnext; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- **Any quiet `LiftGuard.sourceStep` on a non-receive, non-NIF, non-mailbox instruction commutes
unconditionally with `drainState`** (zero `hbif` premise!). -/
theorem liftGuard_sourceStep_drain_of_quiet
    {runtime : Runtime World} {p : LiftGuard.SourceProgram}
    {s s' : FullMachine.State World} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hstep : match p with
      | .reference code =>
        match (code.code s.currentModule)[s.frame.point.pc]? with
        | some ins =>
          match ins with
          | .waitTimeout _ _ | .wait _ | .nifStart _ _ _ => False
          | .exec op _ _ _ => isNonMailboxPrim op
          | _ => True
        | none => False
      | .extended _ code =>
        match (code s.currentModule)[s.frame.point.pc]? with
        | some (.reference ins) =>
          match ins with
          | .waitTimeout _ _ | .wait _ | .nifStart _ _ _ => False
          | .exec op _ _ _ => isNonMailboxPrim op
          | _ => True
        | some (.missingClosure) | none => False
        | some _ => True)
    (hq : eraseInternalEvents ev = [])
    (hnext : LiftGuard.sourceStep runtime p s = .next ev s') :
    LiftGuard.sourceStep runtime p (drainState s pending w') =
      .next ev (drainState s' pending w') ∧
    s'.process.pid = s.process.pid ∧
    s'.process.world = s.process.world := by
  cases p with
  | reference code =>
    dsimp only at hstep
    dsimp only [LiftGuard.sourceStep, FullBeam.step] at hnext ⊢
    cases hfetch : (code.code s.currentModule)[s.frame.point.pc]? with
    | none => rw [hfetch] at hstep; exact hstep.elim
    | some ins =>
      rw [hfetch] at hstep hnext
      rw [show (drainState s pending w').currentModule = s.currentModule from rfl,
        show (drainState s pending w').frame.point.pc = s.frame.point.pc from rfl, hfetch]
      exact fullBeam_exec_drain_of_quiet hstep hq hnext
  | extended tables code =>
    dsimp only at hstep
    cases hfetch : (code s.currentModule)[s.frame.point.pc]? with
    | none => rw [hfetch] at hstep; exact hstep.elim
    | some si =>
      rw [hfetch] at hstep
      have hfetchD : (code (drainState s pending w').currentModule)[
          (drainState s pending w').frame.point.pc]? = some si := hfetch
      cases si with
      | reference ins =>
        dsimp only [LiftGuard.sourceStep] at hnext ⊢
        rw [hfetch] at hnext
        rw [hfetchD]
        exact fullBeam_exec_drain_of_quiet hstep hq hnext
      | guard _ => exact liftGuard_guard_select_drain (by rw [hfetch]; trivial) hnext
      | select _ => exact liftGuard_guard_select_drain (by rw [hfetch]; trivial) hnext
      | data _ => exact liftGuard_pure_source_drain (by rw [hfetch]; trivial) hnext
      | raise _ => exact liftGuard_pure_source_drain (by rw [hfetch]; trivial) hnext
      | trim _ => exact liftGuard_pure_source_drain (by rw [hfetch]; trivial) hnext
      | tailClosure fn args =>
        dsimp only [LiftGuard.sourceStep] at hnext ⊢
        rw [hfetch] at hnext
        rw [hfetchD]
        change FullBeam.exec runtime tables s
          (.callFun fn args (if s.frame.handlers.isEmpty then .tail else .keep 0)) = .next ev s' at hnext
        change FullBeam.exec runtime tables (drainState s pending w')
          (.callFun fn args (if s.frame.handlers.isEmpty then .tail else .keep 0)) =
          .next ev (drainState s' pending w') ∧ _
        exact fullBeam_exec_drain_of_quiet trivial hq hnext
      | missingClosure => exact hstep.elim

/-- Close any relation on target states under finite quiet `target`-step prefixes
(eliminating the need to re-execute non-quiet `source` steps inside `RelR.post` tails
when draining `SyncStep`). -/
def QuietCloseRel {T S : Type} (target : Opt.FullPassSound.StepFn T) (rel : T → S → Prop)
    (t : T) (s : S) : Prop :=
  ∃ r t' raw, Opt.FullPassSound.Segment target t r raw t' ∧
    eraseInternalEvents raw = [] ∧ rel t' s

theorem quietCloseRel_of_rel {T S : Type} {target : Opt.FullPassSound.StepFn T} {rel : T → S → Prop}
    {t : T} {s : S} (h : rel t s) : QuietCloseRel target rel t s :=
  ⟨0, t, [], .nil t, rfl, h⟩

theorem quietCloseRel_step {T S : Type} {target : Opt.FullPassSound.StepFn T} {rel : T → S → Prop}
    {t t1 : T} {ev : Trace} {s : S}
    (hstep : target t = .next ev t1) (hq : eraseInternalEvents ev = [])
    (hrel : QuietCloseRel target rel t1 s) : QuietCloseRel target rel t s := by
  obtain ⟨r, t', raw, hseg, hrawQ, hr⟩ := hrel
  refine ⟨r + 1, t', ev ++ raw, .cons hstep hseg, ?_, hr⟩
  rw [eraseInternalEvents_append, hq, hrawQ]; rfl

theorem quietCloseRel_append {T S : Type} {target : Opt.FullPassSound.StepFn T} {rel : T → S → Prop}
    {t t1 : T} {r1 : Nat} {raw1 : Trace} {s : S}
    (hseg : Opt.FullPassSound.Segment target t r1 raw1 t1)
    (hq1 : eraseInternalEvents raw1 = [])
    (hrel : QuietCloseRel target rel t1 s) : QuietCloseRel target rel t s := by
  induction hseg with
  | nil => exact hrel
  | cons hs _ ih =>
    rw [eraseInternalEvents_append] at hq1
    obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.mp hq1
    exact quietCloseRel_step hs h1 (ih h2 hrel)

/-- If `QuietCloseRel target rel t s` holds and `target t` is not a `.next` step,
then `rel t s` holds directly (minimal witness `r = 0`). -/
theorem rel_of_quietCloseRel_no_next {T S : Type} {target : Opt.FullPassSound.StepFn T}
    {rel : T → S → Prop} {t : T} {s : S}
    (h : QuietCloseRel target rel t s)
    (hno : ∀ ev t1, target t ≠ .next ev t1) : rel t s := by
  obtain ⟨r, t', raw, hseg, _, hr⟩ := h
  cases hseg with
  | nil => exact hr
  | cons hs _ => exact (hno _ _ hs).elim

/-- **Close any `ResumableHop` under finite quiet target prefixes.** -/
noncomputable def quietCloseHop {S T : Type} {target : Opt.FullPassSound.StepFn T}
    {source : Opt.FullPassSound.StepFn S} {targetStart : T} {sourceStart : S}
    (hop : ResumableHop target source targetStart sourceStart) :
    ResumableHop target source targetStart sourceStart where
  sim :=
    let R := QuietCloseRel (resumeStep target) hop.sim.related
    let minLen : ∀ t s, R t s → Nat := fun t s h =>
      by classical exact Nat.find (show ∃ r, ∃ t' raw,
        Opt.FullPassSound.Segment (resumeStep target) t r raw t' ∧
          eraseInternalEvents raw = [] ∧ hop.sim.related t' s from h)
    let endAt : ∀ t s, R t s → T := fun t s h =>
      by classical exact (Nat.find_spec (show ∃ r, ∃ t' raw,
        Opt.FullPassSound.Segment (resumeStep target) t r raw t' ∧
          eraseInternalEvents raw = [] ∧ hop.sim.related t' s from h)).choose
    { related := R
      Rank := Option (Nat × hop.sim.Rank)
      lt := fun a b =>
        match a, b with
        | some (r1, x1), some (r2, x2) => r1 < r2 ∨ (r1 = r2 ∧ hop.sim.lt x1 x2)
        | none, some _ => True
        | _, none => False
      wf := by
        have hpair : WellFounded (fun p1 p2 : Nat × hop.sim.Rank =>
            p1.1 < p2.1 ∨ (p1.1 = p2.1 ∧ hop.sim.lt p1.2 p2.2)) :=
          ⟨fun ⟨n, x⟩ => by
            induction n using Nat.strongRecOn generalizing x with
            | ind n ih =>
              refine hop.sim.wf.induction (C := fun x => Acc (fun p1 p2 : Nat × hop.sim.Rank =>
                p1.1 < p2.1 ∨ (p1.1 = p2.1 ∧ hop.sim.lt p1.2 p2.2)) (n, x)) x ?_
              intro x ihx
              refine ⟨(n, x), fun ⟨m, y⟩ h => ?_⟩
              rcases h with hlt | ⟨rfl, hy⟩
              · exact ih m hlt y
              · exact ihx y hy⟩
        refine ⟨fun a => ?_⟩
        cases a with
        | none => exact ⟨none, fun b h => by cases b <;> exact h.elim⟩
        | some p =>
          refine hpair.induction (C := fun p => Acc _ (some p)) p ?_
          intro p ihp
          refine ⟨some p, fun b hb => ?_⟩
          cases b with
          | none => exact ⟨none, fun c h => by cases c <;> exact h.elim⟩
          | some q => exact ihp q hb
      trans := fun {a b c} hab hbc => by
        cases a <;> cases b <;> cases c <;> simp_all
        · rcases hab with h1 | ⟨heq1, h1⟩ <;> rcases hbc with h2 | ⟨heq2, h2⟩
          · exact Or.inl (Nat.lt_trans h1 h2)
          · exact Or.inl (heq2 ▸ h1)
          · exact Or.inl (heq1.symm ▸ h2)
          · exact Or.inr ⟨heq1.trans heq2, hop.sim.trans h1 h2⟩
      total := fun a b => by
        cases a <;> cases b
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl trivial
        · exact Or.inr (Or.inr trivial)
        · rename_i p q
          rcases Nat.lt_trichotomy p.1 q.1 with hlt | heq | hgt
          · exact Or.inl (Or.inl hlt)
          · rcases hop.sim.total p.2 q.2 with h1 | h2 | h3
            · exact Or.inl (Or.inr ⟨heq, h1⟩)
            · exact Or.inr (Or.inl (congrArg some (Prod.ext heq h2)))
            · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, h3⟩))
          · exact Or.inr (Or.inr (Or.inl hgt))
      rank := fun t s => by
        classical
        exact if h : R t s then some (minLen t s h, hop.sim.rank (endAt t s h) s) else none
      continuing := fun {t s} hrel {output t1} hedge => by
        classical
        change resumeStep target t = .next output t1 at hedge
        have hspec := Nat.find_spec (show ∃ r, ∃ t' raw,
          Opt.FullPassSound.Segment (resumeStep target) t r raw t' ∧
            eraseInternalEvents raw = [] ∧ hop.sim.related t' s from hrel)
        obtain ⟨raw, hseg, hrawQ, hrel'⟩ := hspec.choose_spec
        change Opt.FullPassSound.Segment (resumeStep target) t (minLen t s hrel) raw (endAt t s hrel) at hseg
        cases hr : minLen t s hrel with
        | zero =>
          have hseg0 : Opt.FullPassSound.Segment (resumeStep target) t 0 raw (endAt t s hrel) := by
            rwa [hr] at hseg
          have htEq : endAt t s hrel = t := by
            generalize he : endAt t s hrel = e at hseg0
            cases hseg0; rfl
          have htRel : hop.sim.related t s := htEq ▸ hrel'
          obtain ⟨k, tr, s', hsrcSeg, hsRel, htrEq, hlt⟩ := hop.sim.continuing htRel hedge
          refine ⟨k, tr, s', hsrcSeg, quietCloseRel_of_rel hsRel, htrEq, fun hk0 => ?_⟩
          have hr1 : R t1 s' := quietCloseRel_of_rel hsRel
          have hmin1 : minLen t1 s' hr1 = 0 := by
            exact Nat.le_zero.mp (Nat.find_min' _ ⟨t1, [], .nil t1, rfl, hsRel⟩)
          have hend1 : endAt t1 s' hr1 = t1 := by
            have hs1 := (Nat.find_spec (show ∃ r, ∃ t' raw,
              Opt.FullPassSound.Segment (resumeStep target) t1 r raw t' ∧
                eraseInternalEvents raw = [] ∧ hop.sim.related t' s' from hr1)).choose_spec
            obtain ⟨rw1, hsg1, _, _⟩ := hs1
            change Opt.FullPassSound.Segment (resumeStep target) t1 (minLen t1 s' hr1) rw1 (endAt t1 s' hr1) at hsg1
            have : Opt.FullPassSound.Segment (resumeStep target) t1 0 rw1 (endAt t1 s' hr1) := by
              rwa [hmin1] at hsg1
            generalize he1 : endAt t1 s' hr1 = e1 at this
            cases this; rfl
          simp only [hrel, hr1, ↓reduceDIte, hmin1, hr, hend1, htEq]
          exact Or.inr ⟨trivial, hlt hk0⟩
        | succ r' =>
          have hsegS : Opt.FullPassSound.Segment (resumeStep target) t (r' + 1) raw (endAt t s hrel) := by
            rwa [hr] at hseg
          cases hsegS with
          | cons hs hrest =>
            rw [hedge] at hs
            simp only [TracedStep.next.injEq] at hs
            obtain ⟨rfl, rfl⟩ := hs
            rw [eraseInternalEvents_append] at hrawQ
            obtain ⟨houtQ, hrestQ⟩ := List.append_eq_nil_iff.mp hrawQ
            have hr1 : R t1 s := ⟨r', endAt t s hrel, _, hrest, hrestQ, hrel'⟩
            refine ⟨0, [], s, .nil s, hr1, houtQ.symm, fun _ => ?_⟩
            have hmin1 : minLen t1 s hr1 ≤ r' :=
              Nat.find_min' _ ⟨endAt t s hrel, _, hrest, hrestQ, hrel'⟩
            simp only [hrel, hr1, ↓reduceDIte, hr]
            exact Or.inl (Nat.lt_succ_of_le hmin1)
      finished := fun {t s} hrel {output final} hends => by
        change resumeStep target t = .done output final at hends
        have htRel : hop.sim.related t s :=
          rel_of_quietCloseRel_no_next hrel (fun _ _ h => by rw [hends] at h; cases h)
        exact hop.sim.finished htRel hends }
  initial := quietCloseRel_of_rel hop.initial
  stuckMatches := fun {t s} hrel hstuck =>
    hop.stuckMatches
      (rel_of_quietCloseRel_no_next hrel (fun _ _ h => by
        simp only [resumeStep, hstuck] at h; cases h))
      hstuck

/-- **Build `ResumableHopSyncAt` directly from `QuietCloseRel` of `rc.simulation.related`.** -/
noncomputable def midHopSyncAt_of_quietClose
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {start booted landed : FullMachine.State World}
    {waiting : FullMachine.State World → FullMachine.State World → Prop}
    {prefixEvents : Trace}
    (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted)
      booted prefixEvents landed)
    (quiet : eraseInternalEvents prefixEvents = [])
    (covered : JoinedCoveredSync runtime commutes drainPrefix core folded lifted start landed
      (fun a b => LiftMixed.StatesAgree core lifted a b ∨ waiting a b))
    {canSyncTgt canSyncSrc : FullMachine.State World → Prop}
    (hpid : ∀ {t s}, QuietCloseRel (resumeStep (LiftSsaExt.step runtime lifted))
        (resumableSyncOf prefixSteps quiet covered).simulation.related t s →
      canSyncTgt t → t.process.pid = s.process.pid)
    (hworld : ∀ {t s}, QuietCloseRel (resumeStep (LiftSsaExt.step runtime lifted))
        (resumableSyncOf prefixSteps quiet covered).simulation.related t s →
      canSyncTgt t → t.process.world = s.process.world)
    (hcs : ∀ {t s}, QuietCloseRel (resumeStep (LiftSsaExt.step runtime lifted))
        (resumableSyncOf prefixSteps quiet covered).simulation.related t s →
      canSyncTgt t → canSyncSrc s)
    (hdrain : ∀ {t s pending w'}, QuietCloseRel (resumeStep (LiftSsaExt.step runtime lifted))
        (resumableSyncOf prefixSteps quiet covered).simulation.related t s →
      canSyncTgt t →
      SyncStep runtime s.process.pid commutes drainPrefix s.process.world pending w' →
      QuietCloseRel (resumeStep (LiftSsaExt.step runtime lifted))
        (resumableSyncOf prefixSteps quiet covered).simulation.related
        (drainState t pending w') (drainState s pending w')) :
    ResumableHopSyncAt runtime commutes drainPrefix canSyncTgt canSyncSrc
      (LiftSsaExt.step runtime lifted) (LiftGuard.sourceStep runtime folded) booted start :=
  let rc := resumableSyncOf prefixSteps quiet covered
  let entry0 : rc.Entry start booted := ⟨.refl, Or.inr ⟨rfl, rfl⟩⟩
  let baseHop := (rc.hopSyncAt (runtime := runtime) (commutes := commutes)
    (drainPrefix := drainPrefix) (canSyncTgt := fun _ => False) (canSyncSrc := fun _ => False)
    entry0 (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h _ => h.elim)).hop
  { hop := quietCloseHop baseHop
    sync := {
      pid_eq := hpid
      world_eq := hworld
      canSync_src := hcs
      drain := hdrain } }

/-- Quiet `Segment` commutation with `drainState`: only requires single-step commutation
on **quiet** steps (`eraseInternalEvents ev = []`), zero non-quiet assumption! -/
theorem segment_drain_of_quiet
    {step : Opt.FullPassSound.StepFn (FullMachine.State World)}
    {pending : List (Bool × FullVal)} {w' : World}
    {a b : FullMachine.State World} {n : Nat} {raw : Trace}
    (hseg : Opt.FullPassSound.Segment step a n raw b)
    (hq : eraseInternalEvents raw = [])
    (hcomm : ∀ x y ev, step x = .next ev y → eraseInternalEvents ev = [] →
      step (drainState x pending w') = .next ev (drainState y pending w') ∧
      y.process.pid = x.process.pid ∧
      y.process.world = x.process.world) :
    Opt.FullPassSound.Segment step (drainState a pending w') n raw (drainState b pending w') ∧
    b.process.pid = a.process.pid ∧
    b.process.world = a.process.world := by
  induction hseg with
  | nil _ => exact ⟨.nil _, rfl, rfl⟩
  | cons hs _ ih =>
    rw [eraseInternalEvents_append] at hq
    obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.mp hq
    obtain ⟨hsD, hp1, hw1⟩ := hcomm _ _ _ hs h1
    obtain ⟨hrD, hp2, hw2⟩ := ih h2
    exact ⟨.cons hsD hrD, hp2.trans hp1, hw2.trans hw1⟩

/-- Every quiet `.next` step on `target` is also a quiet `.next` step on `resumeStep target`,
so `segment_drain_of_quiet` lifts straight to `resumeStep`. -/
theorem segment_resumeStep_of_segment
    {step : Opt.FullPassSound.StepFn (FullMachine.State World)}
    {a b : FullMachine.State World} {n : Nat} {raw : Trace}
    (hseg : Opt.FullPassSound.Segment step a n raw b) :
    Opt.FullPassSound.Segment (resumeStep step) a n raw b := by
  induction hseg with
  | nil _ => exact .nil _
  | cons hs _ ih => exact .cons (by simp [resumeStep, hs]) ih

/-- **Lift any `RelR` drain preservation theorem into `QuietCloseRel`**, handling arbitrary
quiet target prefixes before `RelR` in 6 lines via `segment_drain_of_quiet`. -/
theorem quietClose_drain_of_relR
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {start booted landed t s : FullMachine.State World}
    {prefixEvents : Trace} {pending : List (Bool × FullVal)} {w' : World}
    (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted)
      booted prefixEvents landed)
    (quiet : eraseInternalEvents prefixEvents = [])
    (covered : JoinedCoveredSync runtime commutes drainPrefix core folded lifted start landed
      (fun a b => LiftMixed.StatesAgree core lifted a b ∨
        LiftReceiveWait.WaitPair runtime folded lifted core a b))
    (hrel : QuietCloseRel (resumeStep (LiftSsaExt.step runtime lifted))
      (resumableSyncOf prefixSteps quiet covered).simulation.related t s)
    (htgtQ : ∀ x y ev, resumeStep (LiftSsaExt.step runtime lifted) x = .next ev y →
      eraseInternalEvents ev = [] →
      resumeStep (LiftSsaExt.step runtime lifted) (drainState x pending w') =
        .next ev (drainState y pending w') ∧
      y.process.pid = x.process.pid ∧
      y.process.world = x.process.world)
    (hinner : ∀ {t' s'},
      (resumableSyncOf prefixSteps quiet covered).simulation.related t' s' →
      t'.process.pid = s'.process.pid ∧
      t'.process.world = s'.process.world ∧
      QuietCloseRel (resumeStep (LiftSsaExt.step runtime lifted))
        (resumableSyncOf prefixSteps quiet covered).simulation.related
        (drainState t' pending w') (drainState s' pending w')) :
    t.process.pid = s.process.pid ∧
    t.process.world = s.process.world ∧
    QuietCloseRel (resumeStep (LiftSsaExt.step runtime lifted))
      (resumableSyncOf prefixSteps quiet covered).simulation.related
      (drainState t pending w') (drainState s pending w') := by
  obtain ⟨r, t', raw, hseg, hrawQ, hrel'⟩ := hrel
  obtain ⟨hsegD, hp1, hw1⟩ := segment_drain_of_quiet hseg hrawQ htgtQ
  obtain ⟨hp2, hw2, hcl⟩ := hinner hrel'
  exact ⟨hp1.symm.trans hp2, hw1.symm.trans hw2, quietCloseRel_append hsegD hrawQ hcl⟩

/-- **Core `QuietCloseRel` drain preservation by structural induction on `LiftResumable.RelR`**,
requiring ONLY quiet-step commutation on `target` and `source` (plus non-quiet `sourceStep`
preservation for `RelR.pre` with `k > 0`). Zero non-quiet `s0` re-execution in `RelR.post`! -/
theorem quietClose_relR_drain
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {start booted landed t s : FullMachine.State World}
    {prefixEvents : Trace} {r : Nat} {pending : List (Bool × FullVal)} {w' : World}
    (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted)
      booted prefixEvents landed)
    (quiet : eraseInternalEvents prefixEvents = [])
    (covered : JoinedCoveredSync runtime commutes drainPrefix core folded lifted start landed
      (fun a b => LiftMixed.StatesAgree core lifted a b ∨
        LiftReceiveWait.WaitPair runtime folded lifted core a b))
    (hrel : LiftResumable.RelR (resumableSyncOf prefixSteps quiet covered) r t s)
    (hsync : SyncStep runtime s.process.pid commutes drainPrefix s.process.world pending w')
    (hpairNoBoot : ∀ {a b}, LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered) a b →
      ¬ (a = start ∧ b = booted))
    (htgtQ : ∀ x y ev, LiftSsaExt.step runtime lifted x = .next ev y →
      eraseInternalEvents ev = [] →
      LiftSsaExt.step runtime lifted (drainState x pending w') =
        .next ev (drainState y pending w') ∧
      y.process.pid = x.process.pid ∧
      y.process.world = x.process.world)
    (hsrcQ : ∀ x y ev, LiftGuard.sourceStep runtime folded x = .next ev y →
      eraseInternalEvents ev = [] →
      LiftGuard.sourceStep runtime folded (drainState x pending w') =
        .next ev (drainState y pending w') ∧
      y.process.pid = x.process.pid ∧
      y.process.world = x.process.world)
    (hsrcNQ : ∀ {s0 s' events},
      LiftGuard.sourceStep runtime folded s0 = .next events s' →
      eraseInternalEvents events ≠ [] →
      ∃ eventsD s'D,
        LiftGuard.sourceStep runtime folded (drainState s0 pending w') = .next eventsD s'D ∧
        eraseInternalEvents eventsD ≠ [])
    (hstop : ∀ {s0 atEnd},
      (∀ events s', LiftGuard.sourceStep runtime folded s0 ≠ .next events s') →
      LiftResumable.StopMatch (resumableSyncOf prefixSteps quiet covered)
        (LiftGuard.sourceStep runtime folded s0)
        (LiftSsaExt.step runtime lifted atEnd) →
      (∀ events s',
        LiftGuard.sourceStep runtime folded (drainState s0 pending w') ≠ .next events s') ∧
      (∀ ev sw, LiftGuard.sourceStep runtime folded s0 ≠ .blocked ev sw) ∧
      (LiftGuard.sourceStep runtime folded s0 = .stuck →
        LiftGuard.sourceStep runtime folded (drainState s0 pending w') = .stuck) ∧
      (LiftSsaExt.step runtime lifted atEnd = .stuck →
        LiftSsaExt.step runtime lifted (drainState atEnd pending w') = .stuck) ∧
      (∀ ev f, LiftGuard.sourceStep runtime folded s0 = .done ev f →
        LiftGuard.sourceStep runtime folded (drainState s0 pending w') = .done ev f) ∧
      (∀ ev f, LiftSsaExt.step runtime lifted atEnd = .done ev f →
        LiftSsaExt.step runtime lifted (drainState atEnd pending w') = .done ev f) ∧
      atEnd.process.pid = s0.process.pid ∧
      atEnd.process.world = s0.process.world) :
    t.process.pid = s.process.pid ∧
    t.process.world = s.process.world ∧
    QuietCloseRel (resumeStep (LiftSsaExt.step runtime lifted))
      (resumableSyncOf prefixSteps quiet covered).simulation.related
      (drainState t pending w') (drainState s pending w') := by
  induction hrel with
  | @pre s0 t0 s' t' t events raw pre n j k pair0 pair' span hk pref =>
    rcases Nat.eq_zero_or_pos k with hk0 | hpos
    · subst hk0
      cases pref
      have hnb0 := hpairNoBoot pair0
      obtain ⟨hpt, hwt, _⟩ := pair_resumableSyncOf_drain_any_wait prefixSteps quiet covered pair0 hnb0
      obtain ⟨_, _, entry, srcR, _, hrel⟩ := pair0
      have hpairs : PairsSync runtime commutes drainPrefix lifted start booted landed
          (fun a b => LiftMixed.StatesAgree core lifted a b ∨
            LiftReceiveWait.WaitPair runtime folded lifted core a b) s0 t0 := hrel
      have srcSyncR : ReachableSync runtime commutes drainPrefix
          (resumeStep (LiftGuard.sourceStep runtime folded)) start s0 := by
        obtain ⟨tr, hsteps⟩ := srcR
        have go : ∀ {a b : FullMachine.State World} {tr : Trace},
            ReachableSync runtime commutes drainPrefix
              (resumeStep (LiftGuard.sourceStep runtime folded)) start a →
            Opt.Extracted.ProgramSimulation.Steps (LiftGuard.sourceStep runtime folded) a tr b →
            ReachableSync runtime commutes drainPrefix
              (resumeStep (LiftGuard.sourceStep runtime folded)) start b := by
          intro a b tr ha hs
          induction hs with
          | refl => exact ha
          | @next x y z head _ hd _ ih => exact ih (.step ha (tr := head) (by simp [resumeStep, hd]))
        exact go entry.1 hsteps
      have hrelD : (resumableSyncOf prefixSteps quiet covered).simulation.related
          (drainState t0 pending w') (drainState s0 pending w') := by
        rcases hpairs with ⟨hagree | hwait, tgtSyncR⟩ | hb
        · have hsyncT : SyncStep runtime t0.process.pid commutes drainPrefix t0.process.world pending w' := by
            rw [← statesAgree_pid_eq hagree, ← statesAgree_world_eq hagree]; exact hsync
          let rc := resumableSyncOf prefixSteps quiet covered
          let entry' : rc.Entry (drainState s0 pending w') (drainState t0 pending w') :=
            ⟨.drain srcSyncR hsync, pairsSync_drain_agree hagree tgtSyncR hsyncT⟩
          exact (rc.hop entry').initial
        · have hsyncT : SyncStep runtime t0.process.pid commutes drainPrefix t0.process.world pending w' := by
            rw [← waitPair_pid_eq hwait, ← waitPair_world_eq hwait]; exact hsync
          let rc := resumableSyncOf prefixSteps quiet covered
          let entry' : rc.Entry (drainState s0 pending w') (drainState t0 pending w') :=
            ⟨.drain srcSyncR hsync, Or.inl ⟨Or.inr (waitPair_drainState hwait), .drain tgtSyncR hsyncT⟩⟩
          exact (rc.hop entry').initial
        · exact absurd hb hnb0
      exact ⟨hpt, hwt, quietCloseRel_of_rel hrelD⟩
    · by_cases hqEv : eraseInternalEvents events = []
      · have hrawQ : eraseInternalEvents raw = [] := span.same.symm.trans hqEv
        have hpreQ : eraseInternalEvents pre = [] := span.before hk pref
        obtain ⟨hsegD, _, _⟩ := segment_drain_of_quiet span.segment hrawQ htgtQ
        obtain ⟨hprefD, hpt, hwt⟩ := segment_drain_of_quiet pref hpreQ htgtQ
        obtain ⟨hsrcD, hs'p, hs'w⟩ := hsrcQ s0 s' events span.sourceStep hqEv
        obtain ⟨ht0p, ht0w, hp0D⟩ := pair_resumableSyncOf_drain_any_wait prefixSteps quiet covered pair0
          (hpairNoBoot pair0)
        obtain ⟨_, _, hp'D⟩ := pair_resumableSyncOf_drain_any_wait prefixSteps quiet covered pair'
          (hpairNoBoot pair')
        have hspanD : LiftResumable.Span (runtime := runtime) (source := folded) (target := lifted)
            (drainState s0 pending w') (drainState t0 pending w')
            (drainState s' pending w') (drainState t' pending w') events raw n j :=
          span_drain_of_commute (core := core) span hsrcD hsegD (fun {k0 pre0 tk0} hkn hseg0 => by
            obtain ⟨tr0, m0, tr1, hbef, _, hrawEq⟩ := segment_split' span.segment hkn
            obtain ⟨tr0', m0', _, hbefD, _, _⟩ := segment_split' hsegD hkn
            obtain ⟨hpre0Eq, _⟩ := segment_unique' hseg0 hbefD
            have htr0Q : eraseInternalEvents tr0 = [] := by
              rw [hrawEq, eraseInternalEvents_append] at hrawQ
              exact (List.append_eq_nil_iff.mp hrawQ).1
            obtain ⟨hbefD', _, _⟩ := segment_drain_of_quiet hbef htr0Q htgtQ
            obtain ⟨htr0Eq, _⟩ := segment_unique' hbefD' hbefD
            exact ⟨m0, by rw [hpre0Eq, ← htr0Eq]; exact hbef⟩)
        exact ⟨hpt.trans ht0p, hwt.trans ht0w,
          quietCloseRel_of_rel ⟨j - k, relR_pre_drain
            (hp0D pending w' hsync)
            (hp'D pending w' (by rwa [hs'p, hs'w]))
            hspanD hk hprefD⟩⟩
      · have hpreQ : eraseInternalEvents pre = [] := span.before hk pref
        obtain ⟨hprefD, hpt, hwt⟩ := segment_drain_of_quiet pref hpreQ htgtQ
        obtain ⟨eventsD, s'D, hsrcD, hneD⟩ := hsrcNQ span.sourceStep hqEv
        obtain ⟨ht0p, ht0w, hpd⟩ := pair_resumableSyncOf_drain_any_wait prefixSteps quiet covered pair0
          (hpairNoBoot pair0)
        have pair0D := hpd pending w' hsync
        obtain ⟨rawD, t'D, nD, pair'D, segD, sameD, hzeroD, hposD⟩ := span_of_pair_next pair0D hsrcD
        have hpos : 0 < nD := by
          by_contra hz
          have h0 : nD = 0 := by omega
          exact hneD (hzeroD h0).1
        obtain ⟨jD, spanD⟩ := hposD hpos
        have hneRaw : eraseInternalEvents rawD ≠ [] := by rwa [← sameD]
        have hrelD := relR_pre_drain_of_quiet_prefix pair0D pair'D spanD hprefD
          (le_of_quiet_prefix_nonquiet_segment hprefD hpreQ segD (by rwa [← sameD])) hpreQ (.inl hneRaw)
        exact ⟨hpt.trans ht0p, hwt.trans ht0w, quietCloseRel_of_rel ⟨jD - k, hrelD⟩⟩
  | @post s0 t0 s' t' t events raw pre n j k r0 span hjk hk pref tail ih =>
    obtain ⟨pre', m, post', hbef, haft, heq⟩ := segment_split' span.segment (Nat.le_of_lt hk)
    obtain ⟨hpeq, hm⟩ := segment_unique' pref hbef
    subst hm
    have hpostQ : eraseInternalEvents post' = [] := by
      have hpreEq := span.after hjk (Nat.le_of_lt hk) pref
      rw [heq, eraseInternalEvents_append, ← hpeq] at hpreEq
      have hlen := congrArg List.length hpreEq
      simp only [List.length_append] at hlen
      exact List.eq_nil_of_length_eq_zero (by omega)
    obtain ⟨hpostD, hpt, hwt⟩ := segment_drain_of_quiet haft hpostQ htgtQ
    obtain ⟨ihPid, ihWorld, ihCl⟩ := ih hsync
    exact ⟨hpt.symm.trans ihPid, hwt.symm.trans ihWorld,
      quietCloseRel_append (segment_resumeStep_of_segment hpostD) hpostQ ihCl⟩
  | @stop s t atEnd setup r noNext prelude quietP hmatch =>
    obtain ⟨noNextD, hnotBlk, hstuckS, hstuckT, hdoneS, hdoneT, hpidEnd, hworldEnd⟩ :=
      hstop noNext hmatch
    obtain ⟨preludeD, hpt, hwt⟩ := segment_drain_of_quiet prelude quietP htgtQ
    have hmatchD : LiftResumable.StopMatch (resumableSyncOf prefixSteps quiet covered)
        (LiftGuard.sourceStep runtime folded (drainState s pending w'))
        (LiftSsaExt.step runtime lifted (drainState atEnd pending w')) := by
      unfold LiftResumable.StopMatch at hmatch ⊢
      cases hs : LiftGuard.sourceStep runtime folded s <;>
        cases ht : LiftSsaExt.step runtime lifted atEnd <;>
        rw [hs, ht] at hmatch
      all_goals
        first
        | exact hmatch.elim
        | (rw [hstuckS hs, hstuckT ht]; trivial)
        | (rw [hdoneS _ _ hs, hdoneT _ _ ht]; exact hmatch)
        | exact absurd hs (hnotBlk _ _)
    exact ⟨hpt.symm.trans hpidEnd, hwt.symm.trans hworldEnd,
      quietCloseRel_of_rel ⟨r, .stop noNextD preludeD quietP hmatchD⟩⟩
  | @erased s s' t events pair hsrc hq pair' hrank =>
    obtain ⟨hsrcD, hs'p, hs'w⟩ := hsrcQ s s' events hsrc hq
    obtain ⟨hpt, hwt, hpD⟩ := pair_resumableSyncOf_drain_any_wait prefixSteps quiet covered pair
      (hpairNoBoot pair)
    obtain ⟨_, _, hp'D⟩ := pair_resumableSyncOf_drain_any_wait prefixSteps quiet covered pair'
      (hpairNoBoot pair')
    have hR := LiftResumable.RelR.erased
      (hpD pending w' hsync) hsrcD hq
      (hp'D pending w' (by rwa [hs'p, hs'w]))
      (by rwa [sourceRank_drainState, sourceRank_drainState])
    exact ⟨hpt, hwt, quietCloseRel_of_rel ⟨0, hR⟩⟩

/-- Quiet `Segment` preserves `process.pid` and `process.world` when quiet single steps do. -/
theorem pid_world_of_quiet_segment
    {step : FullMachine.State World → TracedStep (FullMachine.State World)}
    {a b : FullMachine.State World} {n : Nat} {tr : Trace}
    (hseg : Opt.FullPassSound.Segment step a n tr b)
    (hq : eraseInternalEvents tr = [])
    (hpw : ∀ x y ev, step x = .next ev y → eraseInternalEvents ev = [] →
      y.process.pid = x.process.pid ∧ y.process.world = x.process.world) :
    b.process.pid = a.process.pid ∧ b.process.world = a.process.world := by
  induction hseg with
  | nil _ => exact ⟨rfl, rfl⟩
  | cons hstep _ ih =>
    rw [eraseInternalEvents_append] at hq
    obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.mp hq
    obtain ⟨hpx, hwx⟩ := hpw _ _ _ hstep h1
    obtain ⟨hpz, hwz⟩ := ih h2
    exact ⟨hpz.trans hpx, hwz.trans hwx⟩

/-- **Build `ResumableHopSyncAt` directly from `QuietCloseRel` + `quietClose_relR_drain`.**
Zero non-quiet `s0` re-execution in `RelR.post`; `hpid` and `hworld` are derived automatically
from `pid_world_of_quiet_segment` and `hrelPW`. -/
noncomputable def midHopSyncAt_of_quietClose_relR
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {start booted landed : FullMachine.State World}
    {prefixEvents : Trace}
    (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted)
      booted prefixEvents landed)
    (quiet : eraseInternalEvents prefixEvents = [])
    (covered : JoinedCoveredSync runtime commutes drainPrefix core folded lifted start landed
      (fun a b => LiftMixed.StatesAgree core lifted a b ∨
        LiftReceiveWait.WaitPair runtime folded lifted core a b))
    {canSyncTgt canSyncSrc : FullMachine.State World → Prop}
    (hrelPW : ∀ {t s},
      (resumableSyncOf prefixSteps quiet covered).simulation.related t s →
      t.process.pid = s.process.pid ∧ t.process.world = s.process.world)
    (hcs : ∀ {t s},
      QuietCloseRel (resumeStep (LiftSsaExt.step runtime lifted))
        (resumableSyncOf prefixSteps quiet covered).simulation.related t s →
      canSyncTgt t → canSyncSrc s)
    (htgtResPW : ∀ x y ev,
      resumeStep (LiftSsaExt.step runtime lifted) x = .next ev y →
      eraseInternalEvents ev = [] →
      y.process.pid = x.process.pid ∧ y.process.world = x.process.world)
    (hpairNoBoot : ∀ {a b},
      LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered) a b →
      ¬ (a = start ∧ b = booted))
    (htgtResQ : ∀ {pending w'} x y ev,
      resumeStep (LiftSsaExt.step runtime lifted) x = .next ev y →
      eraseInternalEvents ev = [] →
      resumeStep (LiftSsaExt.step runtime lifted) (drainState x pending w') =
        .next ev (drainState y pending w') ∧
      y.process.pid = x.process.pid ∧
      y.process.world = x.process.world)
    (htgtQ : ∀ {pending w'} x y ev,
      LiftSsaExt.step runtime lifted x = .next ev y →
      eraseInternalEvents ev = [] →
      LiftSsaExt.step runtime lifted (drainState x pending w') =
        .next ev (drainState y pending w') ∧
      y.process.pid = x.process.pid ∧
      y.process.world = x.process.world)
    (hsrcQ : ∀ {pending w'} x y ev,
      LiftGuard.sourceStep runtime folded x = .next ev y →
      eraseInternalEvents ev = [] →
      LiftGuard.sourceStep runtime folded (drainState x pending w') =
        .next ev (drainState y pending w') ∧
      y.process.pid = x.process.pid ∧
      y.process.world = x.process.world)
    (hsrcNQ : ∀ {pending w' s0 s' events},
      LiftGuard.sourceStep runtime folded s0 = .next events s' →
      eraseInternalEvents events ≠ [] →
      ∃ eventsD s'D,
        LiftGuard.sourceStep runtime folded (drainState s0 pending w') = .next eventsD s'D ∧
        eraseInternalEvents eventsD ≠ [])
    (hstop : ∀ {pending w' s0 atEnd},
      (∀ events s', LiftGuard.sourceStep runtime folded s0 ≠ .next events s') →
      LiftResumable.StopMatch (resumableSyncOf prefixSteps quiet covered)
        (LiftGuard.sourceStep runtime folded s0)
        (LiftSsaExt.step runtime lifted atEnd) →
      (∀ events s',
        LiftGuard.sourceStep runtime folded (drainState s0 pending w') ≠ .next events s') ∧
      (∀ ev sw, LiftGuard.sourceStep runtime folded s0 ≠ .blocked ev sw) ∧
      (LiftGuard.sourceStep runtime folded s0 = .stuck →
        LiftGuard.sourceStep runtime folded (drainState s0 pending w') = .stuck) ∧
      (LiftSsaExt.step runtime lifted atEnd = .stuck →
        LiftSsaExt.step runtime lifted (drainState atEnd pending w') = .stuck) ∧
      (∀ ev f, LiftGuard.sourceStep runtime folded s0 = .done ev f →
        LiftGuard.sourceStep runtime folded (drainState s0 pending w') = .done ev f) ∧
      (∀ ev f, LiftSsaExt.step runtime lifted atEnd = .done ev f →
        LiftSsaExt.step runtime lifted (drainState atEnd pending w') = .done ev f) ∧
      atEnd.process.pid = s0.process.pid ∧
      atEnd.process.world = s0.process.world) :
    ResumableHopSyncAt runtime commutes drainPrefix canSyncTgt canSyncSrc
      (LiftSsaExt.step runtime lifted) (LiftGuard.sourceStep runtime folded) booted start :=
  midHopSyncAt_of_quietClose prefixSteps quiet covered
    (fun hrel _ => by
      obtain ⟨_, t', raw, hseg, hrawQ, hrel'⟩ := hrel
      exact (pid_world_of_quiet_segment hseg hrawQ htgtResPW).1.symm.trans (hrelPW hrel').1)
    (fun hrel _ => by
      obtain ⟨_, t', raw, hseg, hrawQ, hrel'⟩ := hrel
      exact (pid_world_of_quiet_segment hseg hrawQ htgtResPW).2.symm.trans (hrelPW hrel').2)
    hcs
    (fun hrel hct hsync => by
      obtain ⟨_, t', raw, hseg, hrawQ, _, hR⟩ := hrel
      obtain ⟨hsegD, _, _⟩ := segment_drain_of_quiet hseg hrawQ htgtResQ
      obtain ⟨_, _, hcl⟩ := quietClose_relR_drain prefixSteps quiet covered hR hsync
        hpairNoBoot htgtQ hsrcQ hsrcNQ hstop
      exact quietCloseRel_append hsegD hrawQ hcl)

/-- **Any non-quiet `Runtime.callBif` remains non-quiet under `drainProc`** (unconditional:
`pureOutcome` is independent of `drainProc`, so the `none` branch still emits `BifRequest.event`). -/
theorem callBif_nonquiet_drain
    {runtime : Runtime World} {proc proc' : Process World}
    {callerMod modAtom funAtom : Nat} {args : List FullVal}
    {out : Spec.BifOutcome} {tr : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hne : eraseInternalEvents tr ≠ [])
    (hc : runtime.callBif proc callerMod modAtom funAtom args = (out, proc', tr)) :
    ∃ outD proc'D trD,
      runtime.callBif (drainProc proc pending w') callerMod modAtom funAtom args =
        (outD, proc'D, trD) ∧
      eraseInternalEvents trD ≠ [] := by
  have hba : runtime.bifArgs (drainProc proc pending w') modAtom funAtom args =
      runtime.bifArgs proc modAtom funAtom args := by
    unfold Runtime.bifArgs bitstringSizeArgs
    cases args with
    | nil => rfl
    | cons a rest =>
      cases a <;> cases rest <;> simp [drainProc]
  unfold Runtime.callBif Runtime.bifCall Runtime.bifStep at hc ⊢
  rw [hba]
  cases hp : pureOutcome runtime.atomNames modAtom funAtom
      (runtime.bifArgs proc modAtom funAtom args) with
  | some outcome =>
    rw [hp] at hc
    simp only [Prod.mk.injEq] at hc
    obtain ⟨_, _, rfl⟩ := hc
    simp [eraseInternalEvents] at hne
  | none =>
    exact ⟨_, _, _, rfl, by simp [eraseInternalEvents, BifRequest.event]⟩

/-- Prepending a non-quiet trace prefix to a `.next` step yields a non-quiet `.next` step. -/
theorem eraseInternalEvents_prepend_ne {a ev : Trace}
    {x : TracedStep (FullMachine.State World)} {s : FullMachine.State World}
    (ha : eraseInternalEvents a ≠ [])
    (h : TracedStep.prepend a x = .next ev s) :
    eraseInternalEvents ev ≠ [] := by
  cases x with
  | next b s' =>
    simp only [TracedStep.prepend, TracedStep.next.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [eraseInternalEvents_append]
    intro heq
    exact ha (List.append_eq_nil_iff.mp heq).1
  | done _ _ => simp [TracedStep.prepend] at h
  | blocked _ _ => simp [TracedStep.prepend] at h
  | stuck => simp [TracedStep.prepend] at h

/-- **Every quiet `.next` step on `target` commutes with `drainState` under `resumeStep`
whenever `target` does not emit a quiet `.blocked` step.** -/
theorem resumeStep_drain_of_quiet
    {step : Opt.FullPassSound.StepFn (FullMachine.State World)}
    {x y : FullMachine.State World} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hnotBlk : ∀ ev' y', step x ≠ .blocked ev' y')
    (hcomm : ∀ x' y' ev', step x' = .next ev' y' → eraseInternalEvents ev' = [] →
      step (drainState x' pending w') = .next ev' (drainState y' pending w') ∧
      y'.process.pid = x'.process.pid ∧
      y'.process.world = x'.process.world)
    (hnext : resumeStep step x = .next ev y)
    (hq : eraseInternalEvents ev = []) :
    resumeStep step (drainState x pending w') = .next ev (drainState y pending w') ∧
    y.process.pid = x.process.pid ∧
    y.process.world = x.process.world := by
  unfold resumeStep at hnext ⊢
  cases hs : step x with
  | next ev' y' =>
    rw [hs] at hnext
    simp only [TracedStep.next.injEq] at hnext
    obtain ⟨rfl, rfl⟩ := hnext
    obtain ⟨hD, hp, hw⟩ := hcomm x y' ev' hs hq
    rw [hD]
    exact ⟨rfl, hp, hw⟩
  | blocked ev' y' => exact absurd hs (hnotBlk ev' y')
  | done _ _ => rw [hs] at hnext; cases hnext
  | stuck => rw [hs] at hnext; cases hnext

/-- **End-to-end `liftHopSyncAt_of_shape` powered by `midHopSyncAt_of_quietClose_relR`**
(zero non-quiet `s0` re-execution in `RelR.post`; `hpid`/`hworld` derived internally). -/
theorem liftHopSyncAt_of_shape_quietClose
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram)
    (real : RealLift core) (lifted : LiftSsaExt.Program)
    {input : FullSsa.Program}
    (linked : LiftSsaExt.program core (linkExternal real.link) real.funTable = some lifted)
    (atoms : RuntimeAtomsAgree real.link.names runtime)
    (shape : LiftFamilySites.ProgramShape real.beam)
    (bifs : LiftVisibleExports.BifFirstExactN real.link real.link.names)
    (full : CoreToFullSsa.programExt core (linkExternal real.link) real.funTable = some input)
    (call : Opt.FullPassSound.ExportedCall) (process : Process World)
    (start : FullMachine.State World) (s : Point)
    (boot : SourceBoot real.canonical call process start)
    (entry : call.entry input = some s)
    (safe : SafeFrom (LiftGuard.sourceStep runtime real.canonical) start)
    (safeCut : ∀ n tr s'',
      RelSeg (addSyncEdge runtime commutes drainPrefix
        (resumeStep (LiftGuard.sourceStep runtime real.folded))) start n tr s'' →
      LiftGuard.sourceStep runtime real.folded s'' ≠ .stuck)
    {canSyncIn canSyncLifted : FullMachine.State World → Prop}
    (hcsProj : ∀ {u v},
      (Classical.choice (LiftProjectStep.projectHopSync
        (commutes := commutes) (drainPrefix := drainPrefix)
        runtime linked full s process call.args)).hop.sim.related u v →
      canSyncIn u → canSyncLifted v)
    (hmid : ∀ (prefixEvents : Trace) (landed : FullMachine.State World)
      (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted)
        (FullMachine.State.initial s process call.args) prefixEvents landed)
      (quiet : eraseInternalEvents prefixEvents = [])
      (covered : @JoinedCoveredSync World runtime commutes drainPrefix core real.progOf
        real.folded lifted start landed
        (fun a b => @LiftMixed.StatesAgree World core real.progOf lifted a b ∨
          @LiftReceiveWait.WaitPair World runtime
            (LiftIndirect.foldClosureTails real.tailSites real.canonical) lifted core real.progOf a b)),
      Nonempty (ResumableHopSyncAt runtime commutes drainPrefix canSyncLifted (fun _ => True)
        (LiftSsaExt.step runtime lifted) (LiftGuard.sourceStep runtime real.folded)
        (FullMachine.State.initial s process call.args) start)) :
    Nonempty (ResumableHopSyncAt runtime commutes drainPrefix canSyncIn (fun _ => True)
      (FullSsa.step runtime input) (LiftGuard.sourceStep runtime real.canonical)
      (FullMachine.State.initial s process call.args) start) := by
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
    obtain ⟨_, exported, rfl⟩ := boot
    exact LiftCleanEntry.tabledEntry_boot real exported
  have covered := joinedCoveredSync_of_entry setting shape bifs clean exported safeFold safeCut agreement
  obtain ⟨mid⟩ := hmid prefixEvents landed prefixSteps quiet covered
  exact CutLiftChainSync.liftHopSyncAt_of_mid runtime real.tailSites real.canonical linked full
    s process call.args start (fun _ _ => trivial) hcsProj mid

/-- **End-to-end `NativeRefinesCut` directly from `FollowedProg` fields and any
middle `ResumableHopSyncAt` (e.g. `midHopSyncAt_of_quietClose_relR`).** -/
theorem nativeRefinesCut_of_followed_prog_quietClose
    {isa : Spec.Mach.LTS} {reds : RedsBackend isa.St}
    {model : NativeModel isa.St World} {obj : Image}
    {i : MachEvInst} {guard : MachEv.State World → Prop}
    (prod : Production) (raw : List (Slice Std.U8)) (target : Target)
    (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img : Image)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (run : CutStmtSync.CertifiedRunCutSync prod raw target witness st img)
    (real : RealLift st.core)
    {lifted : LiftSsaExt.Program} {input lowered : FullSsa.Program}
    (linked : LiftSsaExt.program st.core (linkExternal real.link) real.funTable = some lifted)
    (hlinkEq : real.link = model.link)
    (htableEq : real.funTable = some st.funIndex)
    (atoms : RuntimeAtomsAgree real.link.names model.runtime)
    (shape : LiftFamilySites.ProgramShape real.beam)
    (bifs : LiftVisibleExports.BifFirstExactN real.link real.link.names)
    (inLinks : Opt.Extracted.CoreToFullSsa.programExt st.core (linkExternal real.link)
      real.funTable = some input)
    (hopt : st.optimized = st.core)
    (lowLinks : Opt.Extracted.CoreToFullSsa.programExt (loweredProgram st.optimized st.low)
      (linkExternal model.link) (some st.funIndex) = some lowered)
    (call : Opt.FullPassSound.ExportedCall) (process : Process World) (s t : Point)
    (valid : call.ValidFor input)
    (runtimeLinked : input.RuntimeLinked model.runtime)
    (hs : call.entry input = some s) (ht : call.entry lowered = some t)
    {P : RouteB.Checker.CutWhole.WProg World}
    {row : MachEv.AbiRow} {sigs : SsaSym.Sigs} {cert : Sim.MachRel.Cert}
    (harch : P.arch = i.arch) (hprogP : P.prog = i.prog) (htbl : P.tbl = i.tbl World)
    (hruntime : P.runtime = model.runtime) (hcode : P.code = lowered)
    (hf0Adm : P.prog.f0Adm = CutStmtSync.commutesOf model.link.names)
    (hstat : ∀ cm ma pw, RouteB.Checker.WholeStep.ProgStat
      (RouteB.Checker.CutWholeBootRun.withProph P cm ma pw) i.abi row sigs)
    (ulens : ∀ L ∈ P.ulens, 0 < L) (hne : ∃ L, L ∈ P.ulens)
    (hX : RouteB.Checker.CutWholeBoot.BootX P i.abi cert)
    (hcert : ∀ g fc, cert.funcs g = some fc → g < P.nfun)
    {native : EventState isa.St World} {s0 : MachEv.State World}
    (srcStart : FullMachine.State World)
    (boot : SourceBoot real.canonical call process srcStart)
    (bP : RouteB.Checker.FollowRun.Boot P i.abi cert s0
      (FullMachine.State.initial t process call.args))
    (O : RouteB.Checker.FollowStubCut.RunsOweCut P i.abi drainPrefix row
      (FullMachine.State.initial t process call.args) s0)
    (safeCutW : ∀ τ : Traj (RouteB.Checker.CutWholeRuns.edgeW P i.abi) s0,
      RouteB.Checker.CutWholeSync.SafeFromWCut
        (RouteB.Checker.FollowRun.selfProg τ) i.abi
        (RouteB.Checker.FollowRun.selfRun τ) drainPrefix
        (FullMachine.State.initial t process call.args))
    (ap : RouteB.Checker.RecvTotal.RetApart P.arch)
    (live : ∀ {x}, guard x → RouteB.Checker.CutDead.LiveGuard P.arch i.abi P.prog P.tbl x)
    (outer : FirstHopI isa reds model obj i guard)
    (howedNil : ∀ {t' m owed}, outer.related t' m owed → owed = [])
    (rel0 : outer.related native s0 [])
    (hguard : ∀ {n tr s'}, RelSeg (MachEvStep i.arch i.abi i.prog (i.tbl World) model.runtime) s0 n tr s' → guard s')
    (hprog : ∀ trace reached, EventPath (stripEdge (NativeEdge isa reds model obj)) native trace reached →
      (∃ events next, stripEdge (NativeEdge isa reds model obj) reached events next) ∨
        (∃ last final, EventFinal model.abi.strip reached last final) ∨
        model.abi.strip.failStopAt reached.cpu ∨
        ∃ e, model.abi.strip.envEndAt reached.cpu reached.world e)
    (safeLow : SafeFromCut
      (addSyncEdge model.runtime (CutStmtSync.commutesOf model.link.names) drainPrefix
        (resumeStep (FullSsa.step model.runtime input)))
      (FullSsa.step model.runtime input) (FullMachine.State.initial s process call.args))
    (safe : SafeFromCut (sourceStepCutResumed model.runtime model.link.names drainPrefix real.canonical)
      (LiftGuard.sourceStep model.runtime real.canonical) srcStart)
    (safeCanon : SafeFrom (LiftGuard.sourceStep model.runtime real.canonical) srcStart)
    (safeCutFold : ∀ n tr s'',
      RelSeg (addSyncEdge model.runtime (CutStmtSync.commutesOf model.link.names) drainPrefix
        (resumeStep (LiftGuard.sourceStep model.runtime real.folded))) srcStart n tr s'' →
      LiftGuard.sourceStep model.runtime real.folded s'' ≠ .stuck)
    {canSyncLifted : FullMachine.State World → Prop}
    (hcsProj : ∀ {u v},
      (Classical.choice (LiftProjectStep.projectHopSync
        (commutes := CutStmtSync.commutesOf model.link.names) (drainPrefix := drainPrefix)
        model.runtime
        (show LiftSsaExt.program st.core (linkExternal model.link) (some st.funIndex) = some lifted by
          rwa [← hlinkEq, ← htableEq])
        (show Opt.Extracted.CoreToFullSsa.programExt st.core (linkExternal model.link)
            (some st.funIndex) = some input by
          rwa [← hlinkEq, ← htableEq])
        s process call.args)).hop.sim.related u v →
      AtSyncChain input u.currentModule u.frame.point.pc →
      canSyncLifted v)
    (hmid : ∀ (prefixEvents : Trace) (landed : FullMachine.State World)
      (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step model.runtime lifted)
        (FullMachine.State.initial s process call.args) prefixEvents landed)
      (quiet : eraseInternalEvents prefixEvents = [])
      (covered : @JoinedCoveredSync World model.runtime
        (CutStmtSync.commutesOf model.link.names) drainPrefix st.core real.progOf
        real.folded lifted srcStart landed
        (fun a b => @LiftMixed.StatesAgree World st.core real.progOf lifted a b ∨
          @LiftReceiveWait.WaitPair World model.runtime
            (LiftIndirect.foldClosureTails real.tailSites real.canonical) lifted st.core real.progOf a b))
      (agreement : @LiftMixed.StatesAgree World st.core real.progOf lifted srcStart landed),
      Nonempty (ResumableHopSyncAt model.runtime (CutStmtSync.commutesOf model.link.names) drainPrefix
        canSyncLifted (fun _ => True)
        (LiftSsaExt.step model.runtime lifted) (LiftGuard.sourceStep model.runtime real.folded)
        (FullMachine.State.initial s process call.args) srcStart)) :
    NativeRefinesCut
      (stripEdge (NativeEdge isa reds model obj))
      model.abi.strip
      native
      (sourceStepCutResumed model.runtime model.link.names drainPrefix real.canonical)
      (sourceDoneCut model.runtime real.canonical)
      (fun x tr x' => stripStep (LiftGuard.sourceStep model.runtime real.canonical) x = .blocked tr x')
      srcStart := by
  letI : LiftMixed.ProgOf st.core := real.progOf
  let R0 : SsaSym.W.Reads := SsaSym.W.Reads.ofState s0.m
  have hguardP : ∀ {n tr s'}, RelSeg (RouteB.Checker.CutWholeRuns.edgeW P i.abi) s0 n tr s' → guard s' := by
    intro n tr s' seg
    rw [RouteB.Checker.CutWholeRuns.edgeW, harch, hprogP, htbl, hruntime] at seg
    exact hguard seg
  let F := fun τ => RouteB.Checker.FollowStubCut.follow_all_cut R0 hstat ulens hne hX hcert bP O safeCutW τ
  let mf := fun τ => RouteB.Checker.StubRunCut.macroFactsCut_run R0 hstat ulens hne hX hcert bP O safeCutW τ
  have rfP := CutSelHopSync.runFactsRel_followed_cut R0 hstat ulens hne hX hcert bP O safeCutW ap hguardP live
  have rf : RunFactsRel
      (MachEvStep i.arch i.abi i.prog (i.tbl World) model.runtime)
      (Ends i.arch i.abi i.prog (i.tbl World))
      (lowCut model.runtime (CutStmtSync.commutesOf model.link.names) drainPrefix lowered)
      (fun x last final => CutCompose.low model.runtime lowered x = .done last final)
      (fun x => CutCompose.low model.runtime lowered x = .stuck)
      guard (MidStop i.arch i.abi i.prog (i.tbl World)) s0
      (FullMachine.State.initial t process call.args) := by
    have hf0I : i.prog.f0Adm = CutStmtSync.commutesOf model.link.names := by
      rwa [← hprogP]
    simpa only [RouteB.Checker.CutWholeRuns.edgeW, harch, hprogP, htbl, hruntime, hcode, hf0I] using rfP
  have linked' : LiftSsaExt.program st.core (linkExternal model.link) (some st.funIndex) = some lifted := by
    rwa [← hlinkEq, ← htableEq]
  have inLinks' : Opt.Extracted.CoreToFullSsa.programExt st.core (linkExternal model.link)
      (some st.funIndex) = some input := by
    rwa [← hlinkEq, ← htableEq]
  have setting : Setting model.runtime st.core real lifted real.folded := ⟨linked, rfl, atoms, rfl⟩
  have safeFold : SafeFrom (LiftGuard.sourceStep model.runtime real.folded) srcStart := by
    let fold := Classical.choice (LiftTailSource.folded_resumableHop_sync
      (commutes := CutStmtSync.commutesOf model.link.names) (drainPrefix := drainPrefix)
      model.runtime real.tailSites real.canonical srcStart)
    exact fold.hop.safe safeCanon
  obtain ⟨prefixEvents, landed, prefixSteps, quiet, agreement⟩ :=
    LiftEntryAgree.entry_agree_all model.runtime st.core real lifted real.folded setting shape bifs
      input inLinks call process srcStart s boot hs safeFold
  have clean : LiftCleanEntry.CleanEntry srcStart := by
    obtain ⟨_, _, rfl⟩ := boot
    exact LiftCleanEntry.cleanEntry_initial _ _ _
  have exported : LiftCleanEntry.TabledEntry real.folded srcStart := by
    obtain ⟨_, exported, rfl⟩ := boot
    exact LiftCleanEntry.tabledEntry_boot real exported
  have covered := joinedCoveredSync_of_entry setting shape bifs clean exported safeFold safeCutFold agreement
  obtain ⟨mid⟩ := hmid prefixEvents landed prefixSteps quiet covered agreement
  exact nativeRefinesCut_source_closed_hdiv prod raw target witness st img drainPrefix
    run real.tailSites real.canonical linked' inLinks' hopt lowLinks call process s t
    valid runtimeLinked hs ht harch hprogP htbl hruntime hcode hf0Adm srcStart outer howedNil rel0
    hguard F mf rf hprog safeLow (fun _ _ => trivial) hcsProj mid safe

/-- `FullMachine.State.charge` commutes identically with `drainState` (it only touches `reds`). -/
theorem state_charge_drainState
    {runtime : Runtime World} {s : FullMachine.State World} {cost : Nat}
    {pending : List (Bool × FullVal)} {w' : World} :
    (drainState s pending w').charge runtime cost =
      ((s.charge runtime cost).1, drainState (s.charge runtime cost).2 pending w') := by
  rfl

/-- **Non-quiet `FullMachine.invokeResolved` `.builtin` step stays non-quiet `.next` under
`drainState`** whenever the drained outcome still continues in-frame (`.returned` on `.keep`/`.keepMany [_]`,
or `.raised` with a live handler on `s.frame.handlers`). -/
theorem invokeResolved_nonquiet_drain
    {runtime : Runtime World} {exports : FullMachine.Exports}
    {s s' : FullMachine.State World} {modAtom funAtom : Nat}
    {args : List FullVal} {mode : FullMachine.CallMode} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hbuiltin : exports modAtom funAtom args.length = .builtin)
    (hne : ∃ out proc tr,
      runtime.callBif s.process s.currentModule modAtom funAtom args = (out, proc, tr) ∧
      eraseInternalEvents tr ≠ [])
    (hcont : ∀ outD procD trD,
      runtime.callBif (drainProc s.process pending w') s.currentModule modAtom funAtom args =
        (outD, procD, trD) →
      match outD with
      | .returned _ => ∃ dst, mode = .keep dst ∨ mode = .keepMany [dst]
      | .raised _ => s.frame.handlers ≠ [])
    (hnext : FullMachine.invokeResolved runtime exports s modAtom funAtom args mode = .next ev s') :
    ∃ evD s'D,
      FullMachine.invokeResolved runtime exports (drainState s pending w')
        modAtom funAtom args mode = .next evD s'D ∧
      eraseInternalEvents evD ≠ [] := by
  obtain ⟨out, proc, tr, hc, htrNe⟩ := hne
  obtain ⟨outD, procD, trD, hcD, htrDNe⟩ := callBif_nonquiet_drain (pending := pending) (w' := w') htrNe hc
  have hcm : (drainState s pending w').currentModule = s.currentModule := rfl
  have hproc : (drainState s pending w').process = drainProc s.process pending w' := rfl
  unfold FullMachine.invokeResolved
  rw [hbuiltin, hcm, hproc, hcD]
  dsimp only
  have hc' := hcont outD procD trD hcD
  cases outD with
  | returned val =>
    obtain ⟨dst, rfl | rfl⟩ := hc'
    · exact ⟨trD ++ [], _, rfl, by rwa [List.append_nil]⟩
    · exact ⟨trD ++ [], _, rfl, by rwa [List.append_nil]⟩
  | raised exc =>
    cases hh : s.frame.handlers with
    | nil => exact absurd hh hc'
    | cons h hs =>
      simp only [FullMachine.State.raise, drainState]
      unfold FullMachine.unwind
      simp only [hh, TracedStep.prepend]
      exact ⟨trD ++ [], _, rfl, by rwa [List.append_nil]⟩

/-- Helper: `TracedStep.prepend tr x = .next ev s'` unpacks `ev = tr ++ ev1` and `x = .next ev1 s'`. -/
private theorem tracedStep_prepend_next {tr ev : Trace}
    {x : TracedStep (FullMachine.State World)} {s' : FullMachine.State World}
    (h : TracedStep.prepend tr x = .next ev s') :
    ∃ ev1, ev = tr ++ ev1 ∧ x = .next ev1 s' := by
  cases x with
  | next ev1 s1 =>
    simp only [TracedStep.prepend, TracedStep.next.injEq] at h
    exact ⟨ev1, h.1.symm, congrArg (TracedStep.next ev1) h.2⟩
  | done _ _ => simp [TracedStep.prepend] at h
  | blocked _ _ => simp [TracedStep.prepend] at h
  | stuck => simp [TracedStep.prepend] at h

/-- **Non-quiet `FullMachine.invokeResolved` stays non-quiet `.next` under `drainState`**
across all 3 export arms (`.function`, `.undefined`, and `.builtin`). -/
theorem invokeResolved_nonquiet_drain_any
    {runtime : Runtime World} {exports : FullMachine.Exports}
    {s s' : FullMachine.State World} {modAtom funAtom : Nat}
    {args : List FullVal} {mode : FullMachine.CallMode} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hne : eraseInternalEvents ev ≠ [])
    (hcont : exports modAtom funAtom args.length = .builtin →
      ∀ outD procD trD,
        runtime.callBif (drainProc s.process pending w') s.currentModule modAtom funAtom args =
          (outD, procD, trD) →
        match outD with
        | .returned _ => ∃ dst, mode = .keep dst ∨ mode = .keepMany [dst]
        | .raised _ => s.frame.handlers ≠ [])
    (hnext : FullMachine.invokeResolved runtime exports s modAtom funAtom args mode = .next ev s') :
    ∃ evD s'D,
      FullMachine.invokeResolved runtime exports (drainState s pending w')
        modAtom funAtom args mode = .next evD s'D ∧
      eraseInternalEvents evD ≠ [] := by
  have hnext0 := hnext
  unfold FullMachine.invokeResolved at hnext
  cases hexp : exports modAtom funAtom args.length with
  | function pc =>
    rw [hexp] at hnext
    unfold FullMachine.enterCall at hnext
    simp only [TracedStep.next.injEq] at hnext
    exact absurd (by rw [← hnext.1]; rfl) hne
  | undefined =>
    rw [hexp] at hnext
    obtain ⟨hD, _, _⟩ := unwind_drain (pending := pending) (w' := w') hnext
    refine ⟨ev, drainState s' pending w', ?_, hne⟩
    unfold FullMachine.invokeResolved
    rw [hexp]
    exact hD
  | builtin =>
    rw [hexp] at hnext
    dsimp only at hnext
    cases hc : runtime.callBif s.process s.currentModule modAtom funAtom args with
    | mk out rest =>
      cases rest with
      | mk proc tr =>
        rw [hc] at hnext
        dsimp only at hnext
        obtain ⟨ev1, rfl, hinner⟩ := tracedStep_prepend_next hnext
        by_cases htrQ : eraseInternalEvents tr = []
        · obtain ⟨hcD, _, _⟩ := callBif_drain_of_quiet (pending := pending) (w' := w') htrQ hc
          rw [eraseInternalEvents_append, htrQ, List.nil_append] at hne
          cases out with
          | returned val =>
            have hev1 : eraseInternalEvents ev1 ≠ [] := hne
            cases mode with
            | keep dst => simp [FullMachine.returnCall] at hinner; obtain ⟨rfl, _⟩ := hinner; simp [eraseInternalEvents] at hev1
            | keepMany dsts =>
              rcases dsts with _ | ⟨dst, _ | ⟨o, r⟩⟩ <;> simp [FullMachine.returnCall] at hinner
              obtain ⟨rfl, _⟩ := hinner; simp [eraseInternalEvents] at hev1
            | tail =>
              cases hs : s.stack with
              | nil => simp [FullMachine.returnCall, FullMachine.returnValue, FullMachine.returnValues, hs] at hinner
              | cons k ks =>
                simp only [FullMachine.returnCall, FullMachine.returnValue, FullMachine.returnValues, hs] at hinner
                cases hw : k.frame.regs.writeMany (k.workerDsts.getD [k.dst]) [val] with
                | none => rw [hw] at hinner; cases hinner
                | some regs => rw [hw] at hinner; simp only [TracedStep.next.injEq] at hinner; obtain ⟨rfl, _⟩ := hinner; simp [eraseInternalEvents] at hev1
          | raised exc =>
            have ⟨hD, _, _⟩ := unwind_drain (pending := pending) (w' := w') hinner
            refine ⟨tr ++ ev1, drainState s' pending w', ?_, ?_⟩
            · unfold FullMachine.invokeResolved
              rw [hexp]
              dsimp only
              rw [show (drainState s pending w').process = drainProc s.process pending w' from rfl,
                  show (drainState s pending w').currentModule = s.currentModule from rfl, hcD]
              dsimp only
              have hD' : (⟨s.frame, s.stack, drainProc proc pending w'⟩ :
                  FullMachine.State World).raise exc =
                  .next ev1 (drainState s' pending w') := hD
              dsimp only [drainState]
              rw [hD']
              rfl
            · rw [eraseInternalEvents_append, htrQ, List.nil_append]; exact hne
        · exact invokeResolved_nonquiet_drain hexp ⟨out, proc, tr, hc, htrQ⟩ (hcont hexp) hnext0

/-- **Non-quiet `FullMachine.invokeExport` stays non-quiet `.next` under `drainState`.** -/
theorem invokeExport_nonquiet_drain_any
    {runtime : Runtime World} {exports : FullMachine.Exports} {funs : FullMachine.FunEntries}
    {s s' : FullMachine.State World} {modAtom funAtom : Nat}
    {args : List FullVal} {mode : FullMachine.CallMode} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hne : eraseInternalEvents ev ≠ [])
    (hcont : ∀ m f xs (next : FullMachine.State World),
      exports m f xs.length = .builtin →
      ∀ outD procD trD,
        runtime.callBif (drainProc next.process pending w') next.currentModule m f xs =
          (outD, procD, trD) →
        match outD with
        | .returned _ => ∃ dst, mode = .keep dst ∨ mode = .keepMany [dst]
        | .raised _ => next.frame.handlers ≠ [])
    (hnext : FullMachine.invokeExport runtime exports funs s modAtom funAtom args mode = .next ev s') :
    ∃ evD s'D,
      FullMachine.invokeExport runtime exports funs (drainState s pending w')
        modAtom funAtom args mode = .next evD s'D ∧
      eraseInternalEvents evD ≠ [] := by
  by_cases ha : runtime.isApply modAtom funAtom args.length = true
  · rw [FullMachine.invokeExport_of_apply runtime exports funs s mode ha] at hnext
    rw [FullMachine.invokeExport_of_apply runtime exports funs (drainState s pending w') mode ha]
    cases hu : FullMachine.unwrapApply runtime modAtom funAtom args with
    | call m f xs evs cost =>
      rw [hu] at hnext
      dsimp only at ⊢
      rw [state_charge_drainState]
      obtain ⟨ev1, rfl, h1⟩ := tracedStep_prepend_next hnext
      obtain ⟨ev2, rfl, h2⟩ := tracedStep_prepend_next h1
      by_cases hev2Q : eraseInternalEvents ev2 = []
      · obtain ⟨hD, _, _⟩ := invokeResolved_drain_of_quiet
          (pending := pending) (w' := w') hev2Q h2
        exact ⟨(s.charge runtime cost).1 ++ (evs ++ ev2), drainState s' pending w',
          by simp [hD, TracedStep.prepend], hne⟩
      · obtain ⟨ev2D, s'D, hD, hneD⟩ := invokeResolved_nonquiet_drain_any
          (pending := pending) (w' := w') hev2Q (hcont m f xs (s.charge runtime cost).2) h2
        refine ⟨(s.charge runtime cost).1 ++ (evs ++ ev2D), s'D, ?_, ?_⟩
        · simp [hD, TracedStep.prepend]
        · intro heq
          rw [eraseInternalEvents_append, eraseInternalEvents_append] at heq
          have hrest := (List.append_eq_nil_iff.mp heq).2
          exact hneD (List.append_eq_nil_iff.mp hrest).2
    | localFun funVal m index arity captures xs evs cost =>
      rw [hu] at hnext
      dsimp only at ⊢
      rw [state_charge_drainState]
      obtain ⟨ev1, rfl, h1⟩ := tracedStep_prepend_next hnext
      obtain ⟨ev2, rfl, h2⟩ := tracedStep_prepend_next h1
      obtain ⟨hD, _, _⟩ := enterLocalFun_drain (pending := pending) (w' := w') h2
      exact ⟨(s.charge runtime cost).1 ++ (evs ++ ev2), drainState s' pending w',
        by simp [hD, TracedStep.prepend], hne⟩
    | raise exc evs cost =>
      rw [hu] at hnext
      dsimp only at ⊢
      rw [state_charge_drainState]
      obtain ⟨ev1, rfl, h1⟩ := tracedStep_prepend_next hnext
      obtain ⟨ev2, rfl, h2⟩ := tracedStep_prepend_next h1
      obtain ⟨hD, _, _⟩ := unwind_drain (pending := pending) (w' := w') h2
      exact ⟨(s.charge runtime cost).1 ++ (evs ++ ev2), drainState s' pending w', by
        have hD' : (drainState (s.charge runtime cost).2 pending w').raise exc =
            .next ev2 (drainState s' pending w') := hD
        rw [hD']
        rfl, hne⟩
  · have haf : runtime.isApply modAtom funAtom args.length = false := by
      cases h : runtime.isApply modAtom funAtom args.length <;> simp_all
    rw [FullMachine.invokeExport_of_not_apply runtime exports funs s mode haf] at hnext
    rw [FullMachine.invokeExport_of_not_apply runtime exports funs (drainState s pending w') mode haf]
    exact invokeResolved_nonquiet_drain_any hne (hcont modAtom funAtom args s) hnext

/-- **Non-quiet `FullMachine.callExt` stays non-quiet `.next` under `drainState`.** -/
theorem callExt_nonquiet_drain_any
    {runtime : Runtime World} {exports : FullMachine.Exports} {funs : FullMachine.FunEntries}
    {s s' : FullMachine.State World} {modAtom funAtom : Nat}
    {args : List FullVal} {mode : FullMachine.CallMode} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hne : eraseInternalEvents ev ≠ [])
    (hcont : ∀ m f xs (next : FullMachine.State World),
      exports m f xs.length = .builtin →
      ∀ outD procD trD,
        runtime.callBif (drainProc next.process pending w') next.currentModule m f xs =
          (outD, procD, trD) →
        match outD with
        | .returned _ => ∃ dst, mode = .keep dst ∨ mode = .keepMany [dst]
        | .raised _ => next.frame.handlers ≠ [])
    (hnext : FullMachine.callExt runtime exports funs s modAtom funAtom args mode = .next ev s') :
    ∃ evD s'D,
      FullMachine.callExt runtime exports funs (drainState s pending w')
        modAtom funAtom args mode = .next evD s'D ∧
      eraseInternalEvents evD ≠ [] := by
  unfold FullMachine.callExt at hnext ⊢
  dsimp only at hnext ⊢
  rw [state_charge_drainState]
  obtain ⟨ev1, rfl, h1⟩ := tracedStep_prepend_next hnext
  by_cases h1Q : eraseInternalEvents ev1 = []
  · obtain ⟨hD, _, _⟩ := invokeExport_drain_of_quiet (pending := pending) (w' := w') h1Q h1
    exact ⟨(s.charge runtime 1).1 ++ ev1, drainState s' pending w', by simp [hD, TracedStep.prepend], hne⟩
  · obtain ⟨ev1D, s'D, hD, hneD⟩ := invokeExport_nonquiet_drain_any (pending := pending) (w' := w') h1Q hcont h1
    refine ⟨(s.charge runtime 1).1 ++ ev1D, s'D, by simp [hD, TracedStep.prepend], ?_⟩
    intro heq
    rw [eraseInternalEvents_append] at heq
    exact hneD (List.append_eq_nil_iff.mp heq).2

/-- **Non-quiet `FullMachine.apply` stays non-quiet `.next` under `drainState`.** -/
theorem apply_nonquiet_drain_any
    {runtime : Runtime World} {exports : FullMachine.Exports} {funs : FullMachine.FunEntries}
    {s s' : FullMachine.State World} {modVal funVal : FullVal}
    {args : List FullVal} {mode : FullMachine.CallMode} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hne : eraseInternalEvents ev ≠ [])
    (hcont : ∀ m f xs (next : FullMachine.State World),
      exports m f xs.length = .builtin →
      ∀ outD procD trD,
        runtime.callBif (drainProc next.process pending w') next.currentModule m f xs =
          (outD, procD, trD) →
        match outD with
        | .returned _ => ∃ dst, mode = .keep dst ∨ mode = .keepMany [dst]
        | .raised _ => next.frame.handlers ≠ [])
    (hnext : FullMachine.apply runtime exports funs s modVal funVal args mode = .next ev s') :
    ∃ evD s'D,
      FullMachine.apply runtime exports funs (drainState s pending w')
        modVal funVal args mode = .next evD s'D ∧
      eraseInternalEvents evD ≠ [] := by
  unfold FullMachine.apply at hnext ⊢
  dsimp only at hnext ⊢
  rw [state_charge_drainState]
  obtain ⟨ev1, rfl, h1⟩ := tracedStep_prepend_next hnext
  cases modVal <;> cases funVal
  case atom.atom m f =>
    dsimp only at h1 ⊢
    obtain ⟨ev2, rfl, h2⟩ := tracedStep_prepend_next h1
    by_cases h2Q : eraseInternalEvents ev2 = []
    · obtain ⟨hD, _, _⟩ := invokeExport_drain_of_quiet (pending := pending) (w' := w') h2Q h2
      exact ⟨(s.charge runtime 1).1 ++ ([.evApply m f args] ++ ev2), drainState s' pending w',
        by simp [hD, TracedStep.prepend], hne⟩
    · obtain ⟨ev2D, s'D, hD, hneD⟩ := invokeExport_nonquiet_drain_any (pending := pending) (w' := w') h2Q hcont h2
      refine ⟨(s.charge runtime 1).1 ++ ([.evApply m f args] ++ ev2D), s'D,
        by simp [hD, TracedStep.prepend], ?_⟩
      intro heq
      rw [eraseInternalEvents_append, eraseInternalEvents_append] at heq
      exact hneD (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp heq).2).2
  all_goals
    dsimp only at h1 ⊢
    obtain ⟨hD, _, _⟩ := unwind_drain (pending := pending) (w' := w') h1
    exact ⟨(s.charge runtime 1).1 ++ ev1, drainState s' pending w', by
      have hD' : (drainState (s.charge runtime 1).2 pending w').raise FullMachine.badarg =
          .next ev1 (drainState s' pending w') := hD
      rw [hD']; rfl, hne⟩

/-- **Non-quiet `FullMachine.callFun` stays non-quiet `.next` under `drainState`.** -/
theorem callFun_nonquiet_drain_any
    {runtime : Runtime World} {exports : FullMachine.Exports} {funs : FullMachine.FunEntries}
    {s s' : FullMachine.State World} {funVal : FullVal}
    {args : List FullVal} {mode : FullMachine.CallMode} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hne : eraseInternalEvents ev ≠ [])
    (hcont : ∀ m f xs (next : FullMachine.State World),
      exports m f xs.length = .builtin →
      ∀ outD procD trD,
        runtime.callBif (drainProc next.process pending w') next.currentModule m f xs =
          (outD, procD, trD) →
        match outD with
        | .returned _ => ∃ dst, mode = .keep dst ∨ mode = .keepMany [dst]
        | .raised _ => next.frame.handlers ≠ [])
    (hnext : FullMachine.callFun runtime exports funs s funVal args mode = .next ev s') :
    ∃ evD s'D,
      FullMachine.callFun runtime exports funs (drainState s pending w')
        funVal args mode = .next evD s'D ∧
      eraseInternalEvents evD ≠ [] := by
  unfold FullMachine.callFun at hnext ⊢
  dsimp only at hnext ⊢
  rw [state_charge_drainState]
  obtain ⟨ev1, rfl, h1⟩ := tracedStep_prepend_next hnext
  cases funVal with
  | fn target captures =>
    dsimp only at h1 ⊢
    obtain ⟨ev2, rfl, h2⟩ := tracedStep_prepend_next h1
    cases target with
    | «local» modAtom index arity =>
      dsimp only at h2 ⊢
      by_cases hlen : args.length ≠ arity
      · rw [if_pos hlen] at h2 ⊢
        obtain ⟨hD, _, _⟩ := unwind_drain (pending := pending) (w' := w') h2
        exact ⟨(s.charge runtime 1).1 ++ ([.evFunCall (.local modAtom index arity) args] ++ ev2),
          drainState s' pending w', by
            have hD' : (drainState (s.charge runtime 1).2 pending w').raise _ =
                .next ev2 (drainState s' pending w') := hD
            rw [hD']; rfl, hne⟩
      · rw [if_neg hlen] at h2 ⊢
        cases hfun : funs modAtom index with
        | none =>
          rw [hfun] at h2
          dsimp only at h2 ⊢
          obtain ⟨hD, _, _⟩ := unwind_drain (pending := pending) (w' := w') h2
          exact ⟨(s.charge runtime 1).1 ++ ([.evFunCall (.local modAtom index arity) args] ++ ev2),
            drainState s' pending w', by
              have hD' : (drainState (s.charge runtime 1).2 pending w').raise _ =
                  .next ev2 (drainState s' pending w') := hD
              rw [hD']; rfl, hne⟩
        | some entry =>
          rw [hfun] at h2
          dsimp only at h2 ⊢
          by_cases hsig : entry.signature = ⟨arity, captures.length⟩
          · rw [if_pos hsig] at h2 ⊢
            unfold FullMachine.enterCall at h2 ⊢
            simp only [TracedStep.next.injEq] at h2
            refine ⟨_, _, rfl, ?_⟩
            rw [← h2.1] at hne
            exact hne
          · rw [if_neg hsig] at h2 ⊢
            obtain ⟨hD, _, _⟩ := unwind_drain (pending := pending) (w' := w') h2
            exact ⟨(s.charge runtime 1).1 ++ ([.evFunCall (.local modAtom index arity) args] ++ ev2),
              drainState s' pending w', by
                have hD' : (drainState (s.charge runtime 1).2 pending w').raise _ =
                    .next ev2 (drainState s' pending w') := hD
                rw [hD']; rfl, hne⟩
    | exported modAtom funAtom arity =>
      dsimp only at h2 ⊢
      by_cases hlen : args.length = arity
      · rw [if_pos hlen] at h2 ⊢
        by_cases h2Q : eraseInternalEvents ev2 = []
        · obtain ⟨hD, _, _⟩ := invokeExport_drain_of_quiet (pending := pending) (w' := w') h2Q h2
          exact ⟨(s.charge runtime 1).1 ++ ([.evFunCall (.exported modAtom funAtom arity) args] ++ ev2),
            drainState s' pending w', by simp [hD, TracedStep.prepend], hne⟩
        · obtain ⟨ev2D, s'D, hD, hneD⟩ := invokeExport_nonquiet_drain_any (pending := pending) (w' := w') h2Q hcont h2
          refine ⟨(s.charge runtime 1).1 ++ ([.evFunCall (.exported modAtom funAtom arity) args] ++ ev2D),
            s'D, by simp [hD, TracedStep.prepend], ?_⟩
          intro heq
          rw [eraseInternalEvents_append, eraseInternalEvents_append] at heq
          exact hneD (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp heq).2).2
      · rw [if_neg hlen] at h2 ⊢
        obtain ⟨hD, _, _⟩ := unwind_drain (pending := pending) (w' := w') h2
        exact ⟨(s.charge runtime 1).1 ++ ([.evFunCall (.exported modAtom funAtom arity) args] ++ ev2),
          drainState s' pending w', by
            have hD' : (drainState (s.charge runtime 1).2 pending w').raise _ =
                .next ev2 (drainState s' pending w') := hD
            rw [hD']; rfl, hne⟩
    | legacy _ =>
      dsimp only at h2 ⊢
      obtain ⟨hD, _, _⟩ := unwind_drain (pending := pending) (w' := w') h2
      exact ⟨(s.charge runtime 1).1 ++ ([.evFunCall _ args] ++ ev2),
        drainState s' pending w', by
          have hD' : (drainState (s.charge runtime 1).2 pending w').raise _ =
              .next ev2 (drainState s' pending w') := hD
          rw [hD']; rfl, hne⟩
  | _ =>
    dsimp only at h1 ⊢
    obtain ⟨hD, _, _⟩ := unwind_drain (pending := pending) (w' := w') h1
    exact ⟨(s.charge runtime 1).1 ++ ev1, drainState s' pending w', by
      have hD' : (drainState (s.charge runtime 1).2 pending w').raise _ =
          .next ev1 (drainState s' pending w') := hD
      rw [hD']; rfl, hne⟩

/-- **Non-quiet `FullBeam.exec` stays non-quiet `.next` under `drainState`** across all non-wait,
non-NIF instructions (delegating `callExt`/`callFun`/`apply` directly to their `_nonquiet_drain_any`
theorems, `exec` to `hexec`, and ruling out the remaining 11 pure/charge instructions via `charge_erase`). -/
theorem fullBeam_exec_nonquiet_drain_any
    {runtime : Runtime World} {p : FullBeam.Program}
    {s s' : FullMachine.State World} {ins : FullBeam.Instr}
    {ev : Trace} {pending : List (Bool × FullVal)} {w' : World}
    (hins : match ins with
      | .waitTimeout _ _ | .wait _ | .nifStart _ _ _ => False
      | _ => True)
    (hne : eraseInternalEvents ev ≠ [])
    (hcont : ∀ m f xs (next : FullMachine.State World) mode,
      (match ins with
        | .callExt _ _ _ md | .callFun _ _ md | .apply _ _ _ md => mode = md
        | _ => True) →
      p.exports m f xs.length = .builtin →
      ∀ outD procD trD,
        runtime.callBif (drainProc next.process pending w') next.currentModule m f xs =
          (outD, procD, trD) →
        match outD with
        | .returned _ => ∃ dst, mode = .keep dst ∨ mode = .keepMany [dst]
        | .raised _ => next.frame.handlers ≠ [])
    (hexec : ∀ op args dsts fail,
      ins = .exec op args dsts fail →
      FullBeam.exec runtime p s (.exec op args dsts fail) = .next ev s' →
      ∃ evD s'D,
        FullBeam.exec runtime p (drainState s pending w') (.exec op args dsts fail) =
          .next evD s'D ∧
        eraseInternalEvents evD ≠ [])
    (hnext : FullBeam.exec runtime p s ins = .next ev s') :
    ∃ evD s'D,
      FullBeam.exec runtime p (drainState s pending w') ins = .next evD s'D ∧
      eraseInternalEvents evD ≠ [] := by
  cases ins with
  | waitTimeout _ _ | wait _ | nifStart _ _ _ => exact hins.elim
  | exec op args dsts fail => exact hexec op args dsts fail rfl hnext
  | callExt m f args mode =>
    dsimp only [FullBeam.exec] at hnext ⊢
    cases hargs : args.mapM (FullBeam.Src.read s.frame.regs) with
    | none => rw [hargs] at hnext; cases hnext
    | some vs =>
      have hargsD : args.mapM (FullBeam.Src.read (drainState s pending w').frame.regs) = some vs := hargs
      rw [hargs] at hnext; rw [hargsD]; dsimp only at hnext ⊢
      exact callExt_nonquiet_drain_any hne (fun mm ff xs next => hcont mm ff xs next mode rfl) hnext
  | callFun fnArg args mode =>
    dsimp only [FullBeam.exec] at hnext ⊢
    cases hfn : fnArg.read s.frame.regs with
    | none => rw [hfn] at hnext; cases hnext
    | some fv =>
      cases hargs : args.mapM (FullBeam.Src.read s.frame.regs) with
      | none => rw [hfn, hargs] at hnext; cases hnext
      | some vs =>
        have hfnD : fnArg.read (drainState s pending w').frame.regs = some fv := hfn
        have hargsD : args.mapM (FullBeam.Src.read (drainState s pending w').frame.regs) = some vs := hargs
        rw [hfn, hargs] at hnext; rw [hfnD, hargsD]; dsimp only at hnext ⊢
        exact callFun_nonquiet_drain_any hne (fun mm ff xs next => hcont mm ff xs next mode rfl) hnext
  | apply modArg funArg args mode =>
    dsimp only [FullBeam.exec] at hnext ⊢
    cases hm : modArg.read s.frame.regs with
    | none => rw [hm] at hnext; cases hnext
    | some mv =>
      cases hfn : funArg.read s.frame.regs with
      | none => rw [hm, hfn] at hnext; cases hnext
      | some fv =>
        cases hargs : args.mapM (FullBeam.Src.read s.frame.regs) with
        | none => rw [hm, hfn, hargs] at hnext; cases hnext
        | some vs =>
          have hmD : modArg.read (drainState s pending w').frame.regs = some mv := hm
          have hfnD : funArg.read (drainState s pending w').frame.regs = some fv := hfn
          have hargsD : args.mapM (FullBeam.Src.read (drainState s pending w').frame.regs) = some vs := hargs
          rw [hm, hfn, hargs] at hnext; rw [hmD, hfnD, hargsD]; dsimp only at hnext ⊢
          exact apply_nonquiet_drain_any hne (fun mm ff xs next => hcont mm ff xs next mode rfl) hnext
  | jump pc =>
    dsimp only [FullBeam.exec, FullMachine.jump] at hnext
    by_cases hle : pc ≤ s.frame.point.pc
    · rw [if_pos hle] at hnext
      simp only [TracedStep.next.injEq] at hnext
      exact absurd (by rw [← hnext.1]; exact CertCheck.TailVals.charge_erase (runtime := runtime) s 1) hne
    · rw [if_neg hle] at hnext
      simp only [TracedStep.next.injEq] at hnext
      exact absurd (by rw [← hnext.1]; rfl) hne
  | tryEnter _ _ =>
    dsimp only [FullBeam.exec, FullMachine.pushHandler] at hnext
    simp only [TracedStep.next.injEq] at hnext
    exact absurd (by rw [← hnext.1]; rfl) hne
  | tryEnd slot =>
    dsimp only [FullBeam.exec, FullMachine.tryEnd, FullMachine.popHandler] at hnext
    cases hh : s.frame.handlers with
    | nil => rw [hh] at hnext; cases hnext
    | cons hd tl =>
      rw [hh] at hnext
      by_cases hc : (hd.slot == slot && hd.kind == .tryHandler) = true
      · simp only [hc, ↓reduceIte, TracedStep.next.injEq] at hnext
        exact absurd (by rw [← hnext.1]; rfl) hne
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hnext; cases hnext
  | tryCase slot =>
    dsimp only [FullBeam.exec, FullMachine.tryCase] at hnext
    cases hc : s.frame.caught with
    | none => rw [hc] at hnext; cases hnext
    | some pair =>
      rw [hc] at hnext
      by_cases hcond : (pair.1.slot == slot && pair.1.kind == .tryHandler) = true
      · simp only [hcond, ↓reduceIte, TracedStep.next.injEq] at hnext
        exact absurd (by rw [← hnext.1]; rfl) hne
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hnext; cases hnext
  | tryCaseEnd arg =>
    dsimp only [FullBeam.exec] at hnext ⊢
    cases harg : arg.read s.frame.regs with
    | none => rw [harg] at hnext; cases hnext
    | some v =>
      rw [harg] at hnext
      have hargD : arg.read (drainState s pending w').frame.regs = some v := harg
      rw [hargD]
      obtain ⟨hD, _, _⟩ := unwind_drain (pending := pending) (w' := w') hnext
      exact ⟨ev, drainState s' pending w', hD, hne⟩
  | catchEnter _ _ =>
    dsimp only [FullBeam.exec, FullMachine.pushHandler] at hnext
    simp only [TracedStep.next.injEq] at hnext
    exact absurd (by rw [← hnext.1]; rfl) hne
  | catchEnd slot =>
    dsimp only [FullBeam.exec, FullMachine.catchEnd] at hnext
    cases hc : s.frame.caught with
    | none =>
      rw [hc] at hnext
      simp only [FullMachine.popHandler] at hnext
      cases hh : s.frame.handlers with
      | nil => rw [hh] at hnext; cases hnext
      | cons hd tl =>
        rw [hh] at hnext
        by_cases hcond : (hd.slot == slot && hd.kind == .catchHandler) = true
        · simp only [hcond, ↓reduceIte, TracedStep.next.injEq] at hnext
          exact absurd (by rw [← hnext.1]; rfl) hne
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hnext; cases hnext
    | some pair =>
      rw [hc] at hnext
      by_cases hcond : (pair.1.slot == slot && pair.1.kind == .catchHandler) = true
      · simp only [hcond, ↓reduceIte, TracedStep.next.injEq] at hnext
        exact absurd (by rw [← hnext.1]; rfl) hne
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hnext; cases hnext
  | raise cls reason stacktrace =>
    dsimp only [FullBeam.exec] at hnext ⊢
    cases hr : reason.read s.frame.regs with
    | none => rw [hr] at hnext; cases hnext
    | some rv =>
      cases hs : stacktrace.read s.frame.regs with
      | none => rw [hr, hs] at hnext; cases hnext
      | some sv =>
        rw [hr, hs] at hnext
        simp only [show reason.read (drainState s pending w').frame.regs = some rv from hr,
          show stacktrace.read (drainState s pending w').frame.regs = some sv from hs]
        obtain ⟨hD, _, _⟩ := unwind_drain (pending := pending) (w' := w') hnext
        exact ⟨ev, drainState s' pending w', hD, hne⟩
  | callLocal target args mode =>
    dsimp only [FullBeam.exec] at hnext
    cases hargs : args.mapM (FullBeam.Src.read s.frame.regs) with
    | none => rw [hargs] at hnext; cases hnext
    | some vs =>
      rw [hargs] at hnext
      cases mode <;>
        simp only [FullMachine.callLocal, FullMachine.enterCall, TracedStep.prepend,
          TracedStep.next.injEq] at hnext
      all_goals
        exact absurd (by rw [← hnext.1, List.append_nil]; exact CertCheck.TailVals.charge_erase (runtime := runtime) s 1) hne
  | redsCheck cost =>
    dsimp only [FullBeam.exec] at hnext
    simp only [TracedStep.next.injEq] at hnext
    exact absurd (by rw [← hnext.1]; exact CertCheck.TailVals.charge_erase (runtime := runtime) s cost) hne
  | ret arg =>
    dsimp only [FullBeam.exec] at hnext
    cases harg : arg.read s.frame.regs with
    | none => rw [harg] at hnext; cases hnext
    | some v =>
      rw [harg] at hnext
      unfold FullMachine.returnValue FullMachine.returnValues at hnext
      cases hs : s.stack with
      | nil => simp [hs] at hnext
      | cons c rs =>
        rw [hs] at hnext
        cases hwr : c.frame.regs.writeMany (c.workerDsts.getD [c.dst]) [v] with
        | none => simp [hwr] at hnext
        | some regs =>
          simp only [hwr, TracedStep.next.injEq] at hnext
          exact absurd (by rw [← hnext.1]; rfl) hne

/-- **Non-quiet `LiftGuard.sourceStep` stays non-quiet `.next` under `drainState`** across all
8 `LiftGuard.SourceInstr` constructors (closing `hsrcNQ` for `quietClose_relR_drain`). -/
theorem liftGuard_sourceStep_nonquiet_drain_any
    {runtime : Runtime World} {p : LiftGuard.SourceProgram}
    {s s' : FullMachine.State World} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hstep : match p with
      | .reference code =>
        match (code.code s.currentModule)[s.frame.point.pc]? with
        | some (.waitTimeout _ _) | some (.wait _) | some (.nifStart _ _ _) | none => False
        | some _ => True
      | .extended _ code =>
        match (code s.currentModule)[s.frame.point.pc]? with
        | some (.reference (.waitTimeout _ _))
        | some (.reference (.wait _))
        | some (.reference (.nifStart _ _ _))
        | some (.missingClosure) | none => False
        | some _ => True)
    (hne : eraseInternalEvents ev ≠ [])
    (hcont : ∀ m f xs (next : FullMachine.State World) (mode : FullMachine.CallMode),
      (match p with
        | .reference code => code.exports m f xs.length = .builtin
        | .extended tables _ => tables.exports m f xs.length = .builtin) →
      ∀ outD procD trD,
        runtime.callBif (drainProc next.process pending w') next.currentModule m f xs =
          (outD, procD, trD) →
        match outD with
        | .returned _ => ∃ dst, mode = .keep dst ∨ mode = .keepMany [dst]
        | .raised _ => next.frame.handlers ≠ [])
    (hexec : ∀ (tbl : FullBeam.Program) op args dsts (fail : Option Nat),
      (match p with
        | .reference code => tbl = code
        | .extended tables _ => tbl = tables) →
      FullBeam.exec runtime tbl s (.exec op args dsts fail) = .next ev s' →
      ∃ evD s'D,
        FullBeam.exec runtime tbl (drainState s pending w') (.exec op args dsts fail) =
          .next evD s'D ∧
        eraseInternalEvents evD ≠ [])
    (hnext : LiftGuard.sourceStep runtime p s = .next ev s') :
    ∃ evD s'D,
      LiftGuard.sourceStep runtime p (drainState s pending w') = .next evD s'D ∧
      eraseInternalEvents evD ≠ [] := by
  cases p with
  | reference code =>
    dsimp only at hstep
    dsimp only [LiftGuard.sourceStep, FullBeam.step] at hnext ⊢
    cases hfetch : (code.code s.currentModule)[s.frame.point.pc]? with
    | none => rw [hfetch] at hstep; exact hstep.elim
    | some ins =>
      rw [hfetch] at hstep hnext
      rw [show (drainState s pending w').currentModule = s.currentModule from rfl,
        show (drainState s pending w').frame.point.pc = s.frame.point.pc from rfl, hfetch]
      exact fullBeam_exec_nonquiet_drain_any (by cases ins <;> first | exact hstep | trivial) hne
        (fun mm ff xs next md _ => hcont mm ff xs next md)
        (fun op args dsts fail _ => hexec code op args dsts fail rfl) hnext
  | extended tables code =>
    dsimp only at hstep
    cases hfetch : (code s.currentModule)[s.frame.point.pc]? with
    | none => rw [hfetch] at hstep; exact hstep.elim
    | some si =>
      rw [hfetch] at hstep
      have hfetchD : (code (drainState s pending w').currentModule)[
          (drainState s pending w').frame.point.pc]? = some si := hfetch
      cases si with
      | reference ins =>
        dsimp only [LiftGuard.sourceStep] at hnext ⊢
        rw [hfetch] at hnext
        rw [hfetchD]
        exact fullBeam_exec_nonquiet_drain_any (by cases ins <;> first | exact hstep | trivial) hne
          (fun mm ff xs next md _ => hcont mm ff xs next md)
          (fun op args dsts fail _ => hexec tables op args dsts fail rfl) hnext
      | guard _ =>
        obtain ⟨hD, _, _⟩ := liftGuard_guard_select_drain (pending := pending) (w' := w')
          (by rw [hfetch]; trivial) hnext
        exact ⟨ev, drainState s' pending w', hD, hne⟩
      | select _ =>
        obtain ⟨hD, _, _⟩ := liftGuard_guard_select_drain (pending := pending) (w' := w')
          (by rw [hfetch]; trivial) hnext
        exact ⟨ev, drainState s' pending w', hD, hne⟩
      | data _ =>
        obtain ⟨hD, _, _⟩ := liftGuard_pure_source_drain (pending := pending) (w' := w')
          (by rw [hfetch]; trivial) hnext
        exact ⟨ev, drainState s' pending w', hD, hne⟩
      | raise _ =>
        obtain ⟨hD, _, _⟩ := liftGuard_pure_source_drain (pending := pending) (w' := w')
          (by rw [hfetch]; trivial) hnext
        exact ⟨ev, drainState s' pending w', hD, hne⟩
      | trim _ =>
        obtain ⟨hD, _, _⟩ := liftGuard_pure_source_drain (pending := pending) (w' := w')
          (by rw [hfetch]; trivial) hnext
        exact ⟨ev, drainState s' pending w', hD, hne⟩
      | tailClosure fn args =>
        dsimp only [LiftGuard.sourceStep] at hnext ⊢
        rw [hfetch] at hnext
        rw [hfetchD]
        exact fullBeam_exec_nonquiet_drain_any trivial hne
          (fun mm ff xs next md _ => hcont mm ff xs next md)
          (fun _ _ _ _ h => by cases h) hnext
      | missingClosure => exact hstep.elim

/-- **Non-quiet `Prim.eval` on `.callBif`, `.callSizeBif`, or `.callTotalBif` stays non-quiet
under `drainProc`** (via `callBif_nonquiet_drain` and `oversized_drainProc`). -/
theorem prim_eval_bif_nonquiet_drain
    {runtime : Runtime World} {caller : Nat} {proc proc' : Process World}
    {op : Prim} {args : List FullVal}
    {tr : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hbifOp : match op with
      | .callBif _ _ | .callSizeBif _ _ => True
      | _ => False)
    (hne : eraseInternalEvents tr ≠ []) :
    (∀ {defs : List FullVal}, Prim.eval runtime caller proc op args = .values defs proc' tr →
      (∃ val pD tD, Prim.eval runtime caller (drainProc proc pending w') op args = .values [val] pD tD ∧
        eraseInternalEvents tD ≠ []) ∨
      (∃ eD pD tD, Prim.eval runtime caller (drainProc proc pending w') op args = .failed eD pD tD ∧
        eraseInternalEvents tD ≠ [])) ∧
    (∀ {exc : Exception}, Prim.eval runtime caller proc op args = .failed exc proc' tr →
      (∃ val pD tD, Prim.eval runtime caller (drainProc proc pending w') op args = .values [val] pD tD ∧
        eraseInternalEvents tD ≠ []) ∨
      (∃ eD pD tD, Prim.eval runtime caller (drainProc proc pending w') op args = .failed eD pD tD ∧
        eraseInternalEvents tD ≠ [])) := by
  have hstep : ∀ {modAtom funAtom : Nat} {out : Spec.BifOutcome},
      runtime.callBif proc caller modAtom funAtom args = (out, proc', tr) →
      (∃ val pD tD,
        (match (runtime.callBif (drainProc proc pending w') caller modAtom funAtom args).1 with
          | .returned v => PrimOutcome.values [v] (runtime.callBif (drainProc proc pending w') caller modAtom funAtom args).2.1
              (runtime.callBif (drainProc proc pending w') caller modAtom funAtom args).2.2
          | .raised e => PrimOutcome.failed e (runtime.callBif (drainProc proc pending w') caller modAtom funAtom args).2.1
              (runtime.callBif (drainProc proc pending w') caller modAtom funAtom args).2.2) = .values [val] pD tD ∧
        eraseInternalEvents tD ≠ []) ∨
      (∃ eD pD tD,
        (match (runtime.callBif (drainProc proc pending w') caller modAtom funAtom args).1 with
          | .returned v => PrimOutcome.values [v] (runtime.callBif (drainProc proc pending w') caller modAtom funAtom args).2.1
              (runtime.callBif (drainProc proc pending w') caller modAtom funAtom args).2.2
          | .raised e => PrimOutcome.failed e (runtime.callBif (drainProc proc pending w') caller modAtom funAtom args).2.1
              (runtime.callBif (drainProc proc pending w') caller modAtom funAtom args).2.2) = .failed eD pD tD ∧
        eraseInternalEvents tD ≠ []) := by
    intro modAtom funAtom out hc
    obtain ⟨outD, pD, tD, hcD, hneD⟩ := callBif_nonquiet_drain (pending := pending) (w' := w') hne hc
    rw [hcD]
    cases outD with
    | returned v => exact .inl ⟨v, pD, tD, rfl, hneD⟩
    | raised e => exact .inr ⟨e, pD, tD, rfl, hneD⟩
  cases op with
  | callBif modAtom funAtom =>
    constructor
    · intro defs h
      simp only [Prim.eval] at h ⊢
      cases hc : runtime.callBif proc caller modAtom funAtom args with
      | mk out rest =>
        rcases rest with ⟨p1, t1⟩
        rw [hc] at h; dsimp only at h
        cases out with
        | returned _ => simp only [PrimOutcome.values.injEq] at h; obtain ⟨_, rfl, rfl⟩ := h; exact hstep hc
        | raised _ => simp at h
    · intro exc h
      simp only [Prim.eval] at h ⊢
      cases hc : runtime.callBif proc caller modAtom funAtom args with
      | mk out rest =>
        rcases rest with ⟨p1, t1⟩
        rw [hc] at h; dsimp only at h
        cases out with
        | returned _ => simp at h
        | raised _ => simp only [PrimOutcome.failed.injEq] at h; obtain ⟨_, rfl, rfl⟩ := h; exact hstep hc
  | callSizeBif modAtom funAtom =>
    constructor
    · intro defs h
      simp only [Prim.eval] at h ⊢
      rw [oversized_drainProc]
      by_cases hov : oversized proc args = true
      · simp [hov] at h
      · simp only [hov, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hc : runtime.callBif proc caller modAtom funAtom args with
        | mk out rest =>
          rcases rest with ⟨p1, t1⟩
          rw [hc] at h; dsimp only at h
          cases out with
          | returned _ => simp only [PrimOutcome.values.injEq] at h; obtain ⟨_, rfl, rfl⟩ := h; exact hstep hc
          | raised _ => simp at h
    · intro exc h
      simp only [Prim.eval] at h ⊢
      rw [oversized_drainProc]
      by_cases hov : oversized proc args = true
      · simp [hov] at h
      · simp only [hov, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hc : runtime.callBif proc caller modAtom funAtom args with
        | mk out rest =>
          rcases rest with ⟨p1, t1⟩
          rw [hc] at h; dsimp only at h
          cases out with
          | returned _ => simp at h
          | raised _ => simp only [PrimOutcome.failed.injEq] at h; obtain ⟨_, rfl, rfl⟩ := h; exact hstep hc
  | _ => exact hbifOp.elim

/-- **Non-quiet `FullBeam.exec (.exec op args dsts fail)` on a BIF primitive stays non-quiet
`.next` under `drainState`** whenever the drained outcome still writes/continues in-frame. -/
theorem fullBeam_exec_bif_nonquiet_drain
    {runtime : Runtime World} {p : FullBeam.Program}
    {s s' : FullMachine.State World} {op : Prim}
    {args : List FullBeam.Src} {dsts : List Nat} {fail : Option Nat}
    {ev : Trace} {pending : List (Bool × FullVal)} {w' : World}
    (hbifOp : match op with
      | .callBif _ _ | .callSizeBif _ _ => True
      | _ => False)
    (hne : eraseInternalEvents ev ≠ [])
    (hdst : dsts.length = 1)
    (hfail : fail.isSome ∨ s.frame.handlers ≠ [])
    (hnext : FullBeam.exec runtime p s (.exec op args dsts fail) = .next ev s') :
    ∃ evD s'D,
      FullBeam.exec runtime p (drainState s pending w') (.exec op args dsts fail) =
        .next evD s'D ∧
      eraseInternalEvents evD ≠ [] := by
  dsimp only [FullBeam.exec] at hnext ⊢
  cases hargs : args.mapM (FullBeam.Src.read s.frame.regs) with
  | none => rw [hargs] at hnext; cases hnext
  | some vs =>
    have hargsD : args.mapM (FullBeam.Src.read (drainState s pending w').frame.regs) = some vs := hargs
    rw [hargs] at hnext; rw [hargsD]; dsimp only at hnext ⊢
    cases hev : op.eval runtime s.currentModule s.process vs with
    | malformed => rw [hev] at hnext; cases hnext
    | values defs proc tr =>
      rw [hev] at hnext; dsimp only at hnext ⊢
      cases hwr : s.frame.regs.writeMany dsts defs with
      | none => rw [hwr] at hnext; cases hnext
      | some regs =>
        rw [hwr] at hnext; simp only [TracedStep.next.injEq] at hnext
        have htrNe : eraseInternalEvents tr ≠ [] := by rw [hnext.1]; exact hne
        rcases (prim_eval_bif_nonquiet_drain (pending := pending) (w' := w') hbifOp htrNe).1 hev with
          ⟨val, pD, tD, hED, hneD⟩ | ⟨eD, pD, tD, hED, hneD⟩
        · rw [show (drainState s pending w').currentModule = s.currentModule from rfl,
              show (drainState s pending w').process = drainProc s.process pending w' from rfl, hED]
          dsimp only
          rcases List.length_eq_one_iff.mp hdst with ⟨d, rfl⟩
          simp only [FullMachine.RegFile.writeMany]
          exact ⟨tD, _, rfl, hneD⟩
        · rw [show (drainState s pending w').currentModule = s.currentModule from rfl,
              show (drainState s pending w').process = drainProc s.process pending w' from rfl, hED]
          dsimp only
          cases fail with
          | some pc =>
            unfold FullMachine.jump
            by_cases hle : pc ≤ s.frame.point.pc
            · simp only [show (drainState s pending w').frame.point.pc = s.frame.point.pc from rfl, hle, ↓reduceIte, TracedStep.prepend]
              exact ⟨_, _, rfl, fun heq => by rw [eraseInternalEvents_append] at heq; exact hneD (List.append_eq_nil_iff.mp heq).1⟩
            · simp only [show (drainState s pending w').frame.point.pc = s.frame.point.pc from rfl, hle, ↓reduceIte, TracedStep.prepend]
              exact ⟨_, _, rfl, by rwa [List.append_nil]⟩
          | none =>
            rcases hfail with hf | hh
            · simp at hf
            · cases hhd : s.frame.handlers with
              | nil => exact absurd hhd hh
              | cons h hs =>
                simp only [FullMachine.State.raise, drainState]
                unfold FullMachine.unwind
                simp only [hhd, TracedStep.prepend]
                exact ⟨tD ++ [], _, rfl, by rwa [List.append_nil]⟩
    | failed exc proc tr =>
      rw [hev] at hnext; dsimp only at hnext ⊢
      cases fail with
      | some pc =>
        have htrNe : eraseInternalEvents tr ≠ [] := by
          unfold FullMachine.jump at hnext
          by_cases hle : pc ≤ s.frame.point.pc
          · simp only [hle, ↓reduceIte, TracedStep.prepend, TracedStep.next.injEq] at hnext
            intro htrQ
            rw [← hnext.1, eraseInternalEvents_append, htrQ, List.nil_append] at hne
            exact hne (CertCheck.TailVals.charge_erase (runtime := runtime) { s with process := proc } 1)
          · simp only [hle, ↓reduceIte, TracedStep.prepend, TracedStep.next.injEq] at hnext
            rw [← hnext.1, List.append_nil] at hne; exact hne
        rcases (prim_eval_bif_nonquiet_drain (pending := pending) (w' := w') hbifOp htrNe).2 hev with
          ⟨val, pD, tD, hED, hneD⟩ | ⟨eD, pD, tD, hED, hneD⟩
        · rw [show (drainState s pending w').currentModule = s.currentModule from rfl,
              show (drainState s pending w').process = drainProc s.process pending w' from rfl, hED]
          dsimp only
          rcases List.length_eq_one_iff.mp hdst with ⟨d, rfl⟩
          simp only [FullMachine.RegFile.writeMany]
          exact ⟨tD, _, rfl, hneD⟩
        · rw [show (drainState s pending w').currentModule = s.currentModule from rfl,
              show (drainState s pending w').process = drainProc s.process pending w' from rfl, hED]
          dsimp only
          unfold FullMachine.jump
          by_cases hle : pc ≤ s.frame.point.pc
          · simp only [show (drainState s pending w').frame.point.pc = s.frame.point.pc from rfl, hle, ↓reduceIte, TracedStep.prepend]
            exact ⟨_, _, rfl, fun heq => by rw [eraseInternalEvents_append] at heq; exact hneD (List.append_eq_nil_iff.mp heq).1⟩
          · simp only [show (drainState s pending w').frame.point.pc = s.frame.point.pc from rfl, hle, ↓reduceIte, TracedStep.prepend]
            exact ⟨_, _, rfl, by rwa [List.append_nil]⟩
      | none =>
        rcases hfail with hf | hh
        · simp at hf
        · cases hhd : s.frame.handlers with
          | nil => exact absurd hhd hh
          | cons h hs =>
            have htrNe : eraseInternalEvents tr ≠ [] := by
              simp only [FullMachine.State.raise] at hnext
              unfold FullMachine.unwind at hnext
              simp only [hhd, TracedStep.prepend, TracedStep.next.injEq] at hnext
              rw [← hnext.1, List.append_nil] at hne; exact hne
            rcases (prim_eval_bif_nonquiet_drain (pending := pending) (w' := w') hbifOp htrNe).2 hev with
              ⟨val, pD, tD, hED, hneD⟩ | ⟨eD, pD, tD, hED, hneD⟩
            · rw [show (drainState s pending w').currentModule = s.currentModule from rfl,
                  show (drainState s pending w').process = drainProc s.process pending w' from rfl, hED]
              dsimp only
              rcases List.length_eq_one_iff.mp hdst with ⟨d, rfl⟩
              simp only [FullMachine.RegFile.writeMany]
              exact ⟨tD, _, rfl, hneD⟩
            · rw [show (drainState s pending w').currentModule = s.currentModule from rfl,
                  show (drainState s pending w').process = drainProc s.process pending w' from rfl, hED]
              dsimp only
              simp only [FullMachine.State.raise, drainState]
              unfold FullMachine.unwind
              simp only [hhd, TracedStep.prepend]
              exact ⟨tD ++ [], _, rfl, by rwa [List.append_nil]⟩

/-- **Unconditional quiet `LiftSsaExt.step` drain commutation** (discharging `hextra` via
`LiftSsaExt.exec_{primitive,caughtPrimitive,caughtCall}_eq`, `liftPrim_eval_drain_of_quiet`, and
`fullSsa_execTerm_drain_of_quiet`). -/
theorem liftSsaExt_step_drain_of_quiet_closed
    {runtime : Runtime World} {p : LiftSsaExt.Program}
    {s s' : FullMachine.State World} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hblock : match p.fetch s.frame.point with
      | some (.reference (.prim pb)) => isNonMailboxPrim pb.op
      | some (.reference (.control (.recvWait _ _)))
      | some (.reference (.control (.recvWaitForever _))) => False
      | some (.reference (.control _)) => True
      | some (.reference (.ext _)) => False
      | some (.primitive op _ _ _) => isNonMailboxLiftPrim op
      | some (.caughtPrimitive op _ _ _) => isNonMailboxLiftPrim op
      | some (.caughtCall (.recvWait _ _) _)
      | some (.caughtCall (.recvWaitForever _) _) => False
      | some (.caughtCall _ _) => True
      | some (.select _ _ _ _) => True
      | some (.landing _ _) => True
      | _ => False)
    (hq : eraseInternalEvents ev = [])
    (hnext : LiftSsaExt.step runtime p s = .next ev s') :
    LiftSsaExt.step runtime p (drainState s pending w') =
      .next ev (drainState s' pending w') ∧
    s'.process.pid = s.process.pid ∧
    s'.process.world = s.process.world := by
  refine liftSsaExt_step_drain_of_quiet hblock hq ?_ hnext
  cases hfetch : p.fetch s.frame.point with
  | none => trivial
  | some blk =>
    cases blk with
    | primitive op args writes failure =>
      rw [hfetch] at hblock
      intro hex
      rw [LiftSsaExt.exec_primitive_eq] at hex ⊢
      cases hargs : args.mapM (FullSsa.Operand.read s.frame.regs) with
      | none => rw [hargs] at hex; cases hex
      | some values =>
        have hargsD : args.mapM (FullSsa.Operand.read (drainState s pending w').frame.regs) = some values := hargs
        rw [hargs] at hex; rw [hargsD]; dsimp only at hex ⊢
        cases hev : op.eval runtime s.currentModule s.process values with
        | malformed => rw [hev] at hex; cases hex
        | values defs proc tr =>
          rw [hev] at hex; dsimp only at hex ⊢
          cases hwr : FullSsa.bindResults s.frame.regs writes defs with
          | none => rw [hwr] at hex; cases hex
          | some regs =>
            rw [hwr] at hex; simp only [TracedStep.next.injEq] at hex
            obtain ⟨rfl, rfl⟩ := hex
            obtain ⟨hED, hp, hw, _⟩ := (liftPrim_eval_drain_of_quiet (exc := ⟨.error, .atom 0, .nil⟩) (pending := pending) (w' := w') hblock hq).1 hev
            rw [show (drainState s pending w').currentModule = s.currentModule from rfl,
                show (drainState s pending w').process = drainProc s.process pending w' from rfl, hED]
            dsimp only
            rw [show (drainState s pending w').frame.regs = s.frame.regs from rfl, hwr]
            exact ⟨rfl, hp, hw⟩
        | failed exc proc tr =>
          rw [hev] at hex; dsimp only at hex ⊢
          cases failure with
          | some target =>
            unfold FullMachine.jump at hex ⊢
            by_cases hle : target ≤ s.frame.point.pc
            · simp only [hle, ↓reduceIte, TracedStep.prepend, TracedStep.next.injEq] at hex
              obtain ⟨rfl, rfl⟩ := hex
              rw [eraseInternalEvents_append] at hq
              obtain ⟨htrQ, _⟩ := List.append_eq_nil_iff.mp hq
              obtain ⟨hED, hp, hw, _⟩ := (liftPrim_eval_drain_of_quiet (defs := []) (pending := pending) (w' := w') hblock htrQ).2 hev
              rw [show (drainState s pending w').currentModule = s.currentModule from rfl,
                  show (drainState s pending w').process = drainProc s.process pending w' from rfl, hED]
              dsimp only
              simp only [show (drainState s pending w').frame.point.pc = s.frame.point.pc from rfl, hle, ↓reduceIte,
                TracedStep.prepend, TracedStep.next.injEq]
              exact ⟨⟨rfl, rfl⟩, hp, hw⟩
            · simp only [hle, ↓reduceIte, TracedStep.prepend, TracedStep.next.injEq] at hex
              obtain ⟨rfl, rfl⟩ := hex
              rw [List.append_nil] at hq
              obtain ⟨hED, hp, hw, _⟩ := (liftPrim_eval_drain_of_quiet (defs := []) (pending := pending) (w' := w') hblock hq).2 hev
              rw [show (drainState s pending w').currentModule = s.currentModule from rfl,
                  show (drainState s pending w').process = drainProc s.process pending w' from rfl, hED]
              dsimp only
              simp only [show (drainState s pending w').frame.point.pc = s.frame.point.pc from rfl, hle, ↓reduceIte,
                TracedStep.prepend, TracedStep.next.injEq]
              exact ⟨⟨trivial, rfl⟩, hp, hw⟩
          | none =>
            simp only [FullMachine.State.raise] at hex ⊢
            cases hu : FullMachine.unwind proc exc s.frame s.stack with
            | next ut us =>
              simp only [hu, TracedStep.prepend, TracedStep.next.injEq] at hex
              obtain ⟨rfl, rfl⟩ := hex
              rw [eraseInternalEvents_append] at hq
              obtain ⟨htrQ, _⟩ := List.append_eq_nil_iff.mp hq
              obtain ⟨hED, hp, hw, _⟩ := (liftPrim_eval_drain_of_quiet (defs := []) (pending := pending) (w' := w') hblock htrQ).2 hev
              obtain ⟨huD, hpr, hwr'⟩ := unwind_drain (pending := pending) (w' := w') hu
              rw [show (drainState s pending w').currentModule = s.currentModule from rfl,
                  show (drainState s pending w').process = drainProc s.process pending w' from rfl, hED]
              dsimp only
              rw [show (drainState s pending w').frame = s.frame from rfl,
                  show (drainState s pending w').stack = s.stack from rfl]
              simp only [drainProc, TracedStep.prepend, huD]
              exact ⟨trivial, hpr.trans hp, hwr'.trans hw⟩
            | done _ _ => simp [hu, TracedStep.prepend] at hex
            | blocked _ _ => simp [hu, TracedStep.prepend] at hex
            | stuck => simp [hu, TracedStep.prepend] at hex
    | caughtPrimitive op args writes handler =>
      rw [hfetch] at hblock
      intro hex
      rw [LiftSsaExt.exec_caughtPrimitive_eq] at hex ⊢
      cases hargs : args.mapM (FullSsa.Operand.read s.frame.regs) with
      | none => rw [hargs] at hex; cases hex
      | some values =>
        have hargsD : args.mapM (FullSsa.Operand.read (drainState s pending w').frame.regs) = some values := hargs
        rw [hargs] at hex; rw [hargsD]; dsimp only at hex ⊢
        cases hev : op.eval runtime s.currentModule s.process values with
        | malformed => rw [hev] at hex; cases hex
        | values defs proc tr =>
          rw [hev] at hex; dsimp only at hex ⊢
          cases hwr : FullSsa.bindResults s.frame.regs writes defs with
          | none => rw [hwr] at hex; cases hex
          | some regs =>
            rw [hwr] at hex; simp only [TracedStep.next.injEq] at hex
            obtain ⟨rfl, rfl⟩ := hex
            obtain ⟨hED, hp, hw, _⟩ := (liftPrim_eval_drain_of_quiet (exc := ⟨.error, .atom 0, .nil⟩) (pending := pending) (w' := w') hblock hq).1 hev
            rw [show (drainState s pending w').currentModule = s.currentModule from rfl,
                show (drainState s pending w').process = drainProc s.process pending w' from rfl, hED]
            dsimp only
            rw [show (drainState s pending w').frame.regs = s.frame.regs from rfl, hwr]
            exact ⟨rfl, hp, hw⟩
        | failed exc proc tr =>
          rw [hev] at hex; dsimp only at hex ⊢
          simp only [LiftSsaExt.exceptionEdge, TracedStep.prepend, TracedStep.next.injEq] at hex
          obtain ⟨rfl, rfl⟩ := hex
          rw [List.append_nil] at hq
          obtain ⟨hED, hp, hw, _⟩ := (liftPrim_eval_drain_of_quiet (defs := []) (pending := pending) (w' := w') hblock hq).2 hev
          rw [show (drainState s pending w').currentModule = s.currentModule from rfl,
              show (drainState s pending w').process = drainProc s.process pending w' from rfl, hED]
          dsimp only
          simp only [LiftSsaExt.exceptionEdge, TracedStep.prepend, TracedStep.next.injEq]
          exact ⟨⟨trivial, rfl⟩, hp, hw⟩
    | caughtCall call handler =>
      rw [hfetch] at hblock
      intro hex
      rw [LiftSsaExt.exec_caughtCall_eq] at hex ⊢
      by_cases hcond : (!s.frame.handlers.isEmpty) = true
      · simp [hcond] at hex
      · simp only [show (drainState s pending w').frame.handlers = s.frame.handlers from rfl,
          hcond, Bool.false_eq_true, ↓reduceIte] at hex ⊢
        let sInst : FullMachine.State World :=
          { s with frame := { s.frame with handlers := [handler.handler] }, stack := [] }
        have hinstD :
            { drainState s pending w' with
              frame := { (drainState s pending w').frame with handlers := [handler.handler] },
              stack := [] } = drainState sInst pending w' := rfl
        rw [hinstD]
        cases ht : FullSsa.execTerm runtime p.tables sInst call with
        | next tev ts =>
          rw [ht] at hex; simp only [TracedStep.next.injEq] at hex
          obtain ⟨rfl, rfl⟩ := hex
          obtain ⟨hD, hp, hw⟩ := fullSsa_execTerm_drain_of_quiet (p := p.tables) (s := sInst)
            (pending := pending) (w' := w') (by cases call <;> exact hblock) hq ht
          rw [hD]
          exact ⟨rfl, hp, hw⟩
        | done _ _ => rw [ht] at hex; cases hex
        | blocked _ _ => rw [ht] at hex; cases hex
        | stuck => rw [ht] at hex; cases hex
    | _ => trivial

/-- **Single-state quiet `resumeStep (LiftSsaExt.step ...)` drain commutation**, directly
composing `resumeStep` unfolding with `liftSsaExt_step_drain_of_quiet_closed`. -/
theorem resumeStep_liftSsaExt_drain_of_quiet_closed
    {runtime : Runtime World} {p : LiftSsaExt.Program}
    {s s' : FullMachine.State World} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hblock : match p.fetch s.frame.point with
      | some (.reference (.prim pb)) => isNonMailboxPrim pb.op
      | some (.reference (.control (.recvWait _ _)))
      | some (.reference (.control (.recvWaitForever _))) => False
      | some (.reference (.control _)) => True
      | some (.reference (.ext _)) => False
      | some (.primitive op _ _ _) => isNonMailboxLiftPrim op
      | some (.caughtPrimitive op _ _ _) => isNonMailboxLiftPrim op
      | some (.caughtCall (.recvWait _ _) _)
      | some (.caughtCall (.recvWaitForever _) _) => False
      | some (.caughtCall _ _) => True
      | some (.select _ _ _ _) => True
      | some (.landing _ _) => True
      | _ => False)
    (hnotBlk : ∀ ev' y', LiftSsaExt.step runtime p s ≠ .blocked ev' y')
    (hq : eraseInternalEvents ev = [])
    (hnext : resumeStep (LiftSsaExt.step runtime p) s = .next ev s') :
    resumeStep (LiftSsaExt.step runtime p) (drainState s pending w') =
      .next ev (drainState s' pending w') ∧
    s'.process.pid = s.process.pid ∧
    s'.process.world = s.process.world := by
  unfold resumeStep at hnext ⊢
  cases hs : LiftSsaExt.step runtime p s with
  | next ev' y' =>
    rw [hs] at hnext
    simp only [TracedStep.next.injEq] at hnext
    obtain ⟨rfl, rfl⟩ := hnext
    obtain ⟨hD, hp, hw⟩ := liftSsaExt_step_drain_of_quiet_closed hblock hq hs
    rw [hD]
    exact ⟨rfl, hp, hw⟩
  | blocked ev' y' => exact absurd hs (hnotBlk ev' y')
  | done _ _ => rw [hs] at hnext; cases hnext
  | stuck => rw [hs] at hnext; cases hnext

/-- **Fully-closed `midHopSyncAt_of_quietClose_relR` wrapper** that discharges `hrelPW`,
`htgtResPW`, `htgtResQ`, `htgtQ`, and `hsrcQ` internally using
`liftSsaExt_step_drain_of_quiet_closed`, `resumeStep_liftSsaExt_drain_of_quiet_closed`,
`liftGuard_sourceStep_drain_of_quiet`, `pid_world_of_relR_of_quiet`, and
`pid_world_of_pair_resumableSyncOf_no_wait`. -/
noncomputable def midHopSyncAt_of_quietClose_closed
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {start booted landed : FullMachine.State World}
    {prefixEvents : Trace}
    (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted)
      booted prefixEvents landed)
    (quiet : eraseInternalEvents prefixEvents = [])
    (covered : JoinedCoveredSync runtime commutes drainPrefix core folded lifted start landed
      (fun a b => LiftMixed.StatesAgree core lifted a b ∨
        LiftReceiveWait.WaitPair runtime folded lifted core a b))
    {canSyncTgt canSyncSrc : FullMachine.State World → Prop}
    (hinitAgree : LiftMixed.StatesAgree core lifted start landed)
    (htgtPW : ∀ x y ev, LiftSsaExt.step runtime lifted x = .next ev y →
      y.process.pid = x.process.pid ∧ y.process.world = x.process.world)
    (hsrcPW : ∀ x y ev, LiftGuard.sourceStep runtime folded x = .next ev y →
      y.process.pid = x.process.pid ∧ y.process.world = x.process.world)
    (hcs : ∀ {t s},
      QuietCloseRel (resumeStep (LiftSsaExt.step runtime lifted))
        (resumableSyncOf prefixSteps quiet covered).simulation.related t s →
      canSyncTgt t → canSyncSrc s)
    (hpairNoBoot : ∀ {a b},
      LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered) a b →
      ¬ (a = start ∧ b = booted))
    (htgtBlock : ∀ x y ev, LiftSsaExt.step runtime lifted x = .next ev y →
      eraseInternalEvents ev = [] →
      match lifted.fetch x.frame.point with
      | some (.reference (.prim pb)) => isNonMailboxPrim pb.op
      | some (.reference (.control (.recvWait _ _)))
      | some (.reference (.control (.recvWaitForever _))) => False
      | some (.reference (.control _)) => True
      | some (.reference (.ext _)) => False
      | some (.primitive op _ _ _) => isNonMailboxLiftPrim op
      | some (.caughtPrimitive op _ _ _) => isNonMailboxLiftPrim op
      | some (.caughtCall (.recvWait _ _) _)
      | some (.caughtCall (.recvWaitForever _) _) => False
      | some (.caughtCall _ _) => True
      | some (.select _ _ _ _) => True
      | some (.landing _ _) => True
      | _ => False)
    (htgtNotBlk : ∀ x y ev, resumeStep (LiftSsaExt.step runtime lifted) x = .next ev y →
      eraseInternalEvents ev = [] →
      ∀ ev' y', LiftSsaExt.step runtime lifted x ≠ .blocked ev' y')
    (hsrcBlock : ∀ x y ev, LiftGuard.sourceStep runtime folded x = .next ev y →
      eraseInternalEvents ev = [] →
      match folded with
      | .reference code =>
        match (code.code x.currentModule)[x.frame.point.pc]? with
        | some ins =>
          match ins with
          | .waitTimeout _ _ | .wait _ | .nifStart _ _ _ => False
          | .exec op _ _ _ => isNonMailboxPrim op
          | _ => True
        | none => False
      | .extended _ code =>
        match (code x.currentModule)[x.frame.point.pc]? with
        | some (.reference ins) =>
          match ins with
          | .waitTimeout _ _ | .wait _ | .nifStart _ _ _ => False
          | .exec op _ _ _ => isNonMailboxPrim op
          | _ => True
        | some (.missingClosure) | none => False
        | some _ => True)
    (hsrcNQ : ∀ {pending w' s0 s' events},
      LiftGuard.sourceStep runtime folded s0 = .next events s' →
      eraseInternalEvents events ≠ [] →
      ∃ eventsD s'D,
        LiftGuard.sourceStep runtime folded (drainState s0 pending w') = .next eventsD s'D ∧
        eraseInternalEvents eventsD ≠ [])
    (hstop : ∀ {pending w' s0 atEnd},
      (∀ events s', LiftGuard.sourceStep runtime folded s0 ≠ .next events s') →
      LiftResumable.StopMatch (resumableSyncOf prefixSteps quiet covered)
        (LiftGuard.sourceStep runtime folded s0)
        (LiftSsaExt.step runtime lifted atEnd) →
      (∀ events s',
        LiftGuard.sourceStep runtime folded (drainState s0 pending w') ≠ .next events s') ∧
      (∀ ev sw, LiftGuard.sourceStep runtime folded s0 ≠ .blocked ev sw) ∧
      (LiftGuard.sourceStep runtime folded s0 = .stuck →
        LiftGuard.sourceStep runtime folded (drainState s0 pending w') = .stuck) ∧
      (LiftSsaExt.step runtime lifted atEnd = .stuck →
        LiftSsaExt.step runtime lifted (drainState atEnd pending w') = .stuck) ∧
      (∀ ev f, LiftGuard.sourceStep runtime folded s0 = .done ev f →
        LiftGuard.sourceStep runtime folded (drainState s0 pending w') = .done ev f) ∧
      (∀ ev f, LiftSsaExt.step runtime lifted atEnd = .done ev f →
        LiftSsaExt.step runtime lifted (drainState atEnd pending w') = .done ev f) ∧
      atEnd.process.pid = s0.process.pid ∧
      atEnd.process.world = s0.process.world) :
    ResumableHopSyncAt runtime commutes drainPrefix canSyncTgt canSyncSrc
      (LiftSsaExt.step runtime lifted) (LiftGuard.sourceStep runtime folded) booted start :=
  midHopSyncAt_of_quietClose_relR prefixSteps quiet covered
    (fun hrel => by
      obtain ⟨r, hrel'⟩ := hrel
      exact pid_world_of_relR_of_quiet hrel'
        (fun hp => by
          have ⟨_, _, _, _, _, hps⟩ := hp
          rcases hps with ⟨hagree | hwait, _⟩ | ⟨rfl, rfl⟩
          · exact ⟨(statesAgree_pid_eq hagree).symm, (statesAgree_world_eq hagree).symm⟩
          · exact ⟨(waitPair_pid_eq hwait).symm, (waitPair_world_eq hwait).symm⟩
          · have hstepsPW : ∀ {a b : FullMachine.State World} {tr : Trace},
                Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted) a tr b →
                b.process.pid = a.process.pid ∧ b.process.world = a.process.world := by
              intro a b tr hs
              induction hs with
              | refl => exact ⟨rfl, rfl⟩
              | @next x y z head _ h1 _ ih =>
                have ⟨hp1, hw1⟩ := htgtPW x y head h1
                have ⟨hp2, hw2⟩ := ih
                exact ⟨hp2.trans hp1, hw2.trans hw1⟩
            have ⟨hpl, hwl⟩ := hstepsPW prefixSteps
            exact ⟨by rw [← hpl, statesAgree_pid_eq hinitAgree],
                   by rw [← hwl, statesAgree_world_eq hinitAgree]⟩)
        htgtPW hsrcPW
        (fun noNext hmatch =>
          let h := hstop (pending := []) (w' := start.process.world) noNext hmatch
          ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩))
    hcs
    (fun x y ev hnext hq => by
      have hnb := htgtNotBlk x y ev hnext hq
      unfold resumeStep at hnext
      cases hs : LiftSsaExt.step runtime lifted x with
      | next ev' y' =>
        rw [hs] at hnext; simp only [TracedStep.next.injEq] at hnext
        obtain ⟨rfl, rfl⟩ := hnext; exact htgtPW x y' ev' hs
      | blocked ev' y' => exact absurd hs (hnb ev' y')
      | done _ _ => rw [hs] at hnext; cases hnext
      | stuck => rw [hs] at hnext; cases hnext)
    hpairNoBoot
    (fun x y ev hnext hq => by
      have hnb := htgtNotBlk x y ev hnext hq
      unfold resumeStep at hnext ⊢
      cases hs : LiftSsaExt.step runtime lifted x with
      | next ev' y' =>
        rw [hs] at hnext; simp only [TracedStep.next.injEq] at hnext
        obtain ⟨rfl, rfl⟩ := hnext
        obtain ⟨hD, hp, hw⟩ := liftSsaExt_step_drain_of_quiet_closed (htgtBlock x y' ev' hs hq) hq hs
        rw [hD]; exact ⟨rfl, hp, hw⟩
      | blocked ev' y' => exact absurd hs (hnb ev' y')
      | done _ _ => rw [hs] at hnext; cases hnext
      | stuck => rw [hs] at hnext; cases hnext)
    (fun x y ev hnext hq =>
      liftSsaExt_step_drain_of_quiet_closed (htgtBlock x y ev hnext hq) hq hnext)
    (fun x y ev hnext hq =>
      liftGuard_sourceStep_drain_of_quiet
        (by have h := hsrcBlock x y ev hnext hq; cases folded <;> exact h) hq hnext)
    hsrcNQ hstop

/-- **`pid`/`world` agreement across ALL 4 `RelR` constructors using ONLY quiet target steps**
(zero `hsrcPW`, zero non-quiet `htgtPW`!). In `RelR.post`, `span.after` gives that the suffix
`post' : t → t'` is quiet, connecting `t` directly to `ih`. -/
theorem pid_world_of_relR_quiet_only
    {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {rc : LiftResumable.ResumableCoverage core runtime folded lifted}
    {r : Nat} {t s : FullMachine.State World}
    (hrel : LiftResumable.RelR rc r t s)
    (hpairPW : ∀ {a b}, LiftResumable.Pair rc a b →
      b.process.pid = a.process.pid ∧ b.process.world = a.process.world)
    (htgtQPW : ∀ x y ev, LiftSsaExt.step runtime lifted x = .next ev y →
      eraseInternalEvents ev = [] →
      y.process.pid = x.process.pid ∧ y.process.world = x.process.world)
    (hstopPW : ∀ {s0 atEnd},
      (∀ events s', LiftGuard.sourceStep runtime folded s0 ≠ .next events s') →
      LiftResumable.StopMatch rc
        (LiftGuard.sourceStep runtime folded s0)
        (LiftSsaExt.step runtime lifted atEnd) →
      atEnd.process.pid = s0.process.pid ∧ atEnd.process.world = s0.process.world) :
    t.process.pid = s.process.pid ∧ t.process.world = s.process.world := by
  induction hrel with
  | @pre s0 t0 s' t' _ events raw pre n j k pair0 _ span hk pref =>
    have ⟨hp0, hw0⟩ := hpairPW pair0
    have hpreQ : eraseInternalEvents pre = [] := span.before hk pref
    have ⟨hpt, hwt⟩ := pid_world_of_quiet_segment pref hpreQ htgtQPW
    exact ⟨hpt.trans hp0, hwt.trans hw0⟩
  | @post s0 t0 s' t' t events raw pre n j k r0 span hjk hk pref _ ih =>
    obtain ⟨pre', m, post', hbef, haft, heq⟩ := segment_split' span.segment (Nat.le_of_lt hk)
    obtain ⟨hpeq, hm⟩ := segment_unique' pref hbef
    subst hm
    have hpostQ : eraseInternalEvents post' = [] := by
      have hpreEq := span.after hjk (Nat.le_of_lt hk) pref
      rw [heq, eraseInternalEvents_append, ← hpeq] at hpreEq
      have hlen := congrArg List.length hpreEq
      simp only [List.length_append] at hlen
      exact List.eq_nil_of_length_eq_zero (by omega)
    have ⟨hpostP, hpostW⟩ := pid_world_of_quiet_segment haft hpostQ htgtQPW
    exact ⟨hpostP.symm.trans ih.1, hpostW.symm.trans ih.2⟩
  | @stop s0 _ atEnd setup r0 noNext prelude quietP hmatch =>
    have ⟨hpt, hwt⟩ := pid_world_of_quiet_segment prelude quietP htgtQPW
    have ⟨hpEnd, hwEnd⟩ := hstopPW noNext hmatch
    exact ⟨hpt.symm.trans hpEnd, hwt.symm.trans hwEnd⟩
  | @erased _ _ _ _ pair _ _ _ _ =>
    exact hpairPW pair

/-- **Refined `midHopSyncAt_of_quietClose_closed` requiring ZERO `hsrcPW` and ZERO non-quiet
`htgtPW`** (uses `pid_world_of_relR_quiet_only` so non-quiet `BifRequest` world transitions in
`RelR.post` are handled directly via the quiet suffix `span.after`). -/
noncomputable def midHopSyncAt_of_quietClose_quiet_pw
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {start booted landed : FullMachine.State World}
    {prefixEvents : Trace}
    (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted)
      booted prefixEvents landed)
    (quiet : eraseInternalEvents prefixEvents = [])
    (covered : JoinedCoveredSync runtime commutes drainPrefix core folded lifted start landed
      (fun a b => LiftMixed.StatesAgree core lifted a b ∨
        LiftReceiveWait.WaitPair runtime folded lifted core a b))
    {canSyncTgt canSyncSrc : FullMachine.State World → Prop}
    (hinitAgree : LiftMixed.StatesAgree core lifted start landed)
    (hcs : ∀ {t s},
      QuietCloseRel (resumeStep (LiftSsaExt.step runtime lifted))
        (resumableSyncOf prefixSteps quiet covered).simulation.related t s →
      canSyncTgt t → canSyncSrc s)
    (hpairNoBoot : ∀ {a b},
      LiftResumable.Pair (resumableSyncOf prefixSteps quiet covered) a b →
      ¬ (a = start ∧ b = booted))
    (htgtBlock : ∀ x y ev, LiftSsaExt.step runtime lifted x = .next ev y →
      eraseInternalEvents ev = [] →
      match lifted.fetch x.frame.point with
      | some (.reference (.prim pb)) => isNonMailboxPrim pb.op
      | some (.reference (.control (.recvWait _ _)))
      | some (.reference (.control (.recvWaitForever _))) => False
      | some (.reference (.control _)) => True
      | some (.reference (.ext _)) => False
      | some (.primitive op _ _ _) => isNonMailboxLiftPrim op
      | some (.caughtPrimitive op _ _ _) => isNonMailboxLiftPrim op
      | some (.caughtCall (.recvWait _ _) _)
      | some (.caughtCall (.recvWaitForever _) _) => False
      | some (.caughtCall _ _) => True
      | some (.select _ _ _ _) => True
      | some (.landing _ _) => True
      | _ => False)
    (htgtNotBlk : ∀ x y ev, resumeStep (LiftSsaExt.step runtime lifted) x = .next ev y →
      eraseInternalEvents ev = [] →
      ∀ ev' y', LiftSsaExt.step runtime lifted x ≠ .blocked ev' y')
    (hsrcBlock : ∀ x y ev, LiftGuard.sourceStep runtime folded x = .next ev y →
      eraseInternalEvents ev = [] →
      match folded with
      | .reference code =>
        match (code.code x.currentModule)[x.frame.point.pc]? with
        | some ins =>
          match ins with
          | .waitTimeout _ _ | .wait _ | .nifStart _ _ _ => False
          | .exec op _ _ _ => isNonMailboxPrim op
          | _ => True
        | none => False
      | .extended _ code =>
        match (code x.currentModule)[x.frame.point.pc]? with
        | some (.reference ins) =>
          match ins with
          | .waitTimeout _ _ | .wait _ | .nifStart _ _ _ => False
          | .exec op _ _ _ => isNonMailboxPrim op
          | _ => True
        | some (.missingClosure) | none => False
        | some _ => True)
    (hsrcNQ : ∀ {pending w' s0 s' events},
      LiftGuard.sourceStep runtime folded s0 = .next events s' →
      eraseInternalEvents events ≠ [] →
      ∃ eventsD s'D,
        LiftGuard.sourceStep runtime folded (drainState s0 pending w') = .next eventsD s'D ∧
        eraseInternalEvents eventsD ≠ [])
    (hstop : ∀ {pending w' s0 atEnd},
      (∀ events s', LiftGuard.sourceStep runtime folded s0 ≠ .next events s') →
      LiftResumable.StopMatch (resumableSyncOf prefixSteps quiet covered)
        (LiftGuard.sourceStep runtime folded s0)
        (LiftSsaExt.step runtime lifted atEnd) →
      (∀ events s',
        LiftGuard.sourceStep runtime folded (drainState s0 pending w') ≠ .next events s') ∧
      (∀ ev sw, LiftGuard.sourceStep runtime folded s0 ≠ .blocked ev sw) ∧
      (LiftGuard.sourceStep runtime folded s0 = .stuck →
        LiftGuard.sourceStep runtime folded (drainState s0 pending w') = .stuck) ∧
      (LiftSsaExt.step runtime lifted atEnd = .stuck →
        LiftSsaExt.step runtime lifted (drainState atEnd pending w') = .stuck) ∧
      (∀ ev f, LiftGuard.sourceStep runtime folded s0 = .done ev f →
        LiftGuard.sourceStep runtime folded (drainState s0 pending w') = .done ev f) ∧
      (∀ ev f, LiftSsaExt.step runtime lifted atEnd = .done ev f →
        LiftSsaExt.step runtime lifted (drainState atEnd pending w') = .done ev f) ∧
      atEnd.process.pid = s0.process.pid ∧
      atEnd.process.world = s0.process.world) :
    ResumableHopSyncAt runtime commutes drainPrefix canSyncTgt canSyncSrc
      (LiftSsaExt.step runtime lifted) (LiftGuard.sourceStep runtime folded) booted start :=
  let htgtQPW : ∀ x y ev, LiftSsaExt.step runtime lifted x = .next ev y →
      eraseInternalEvents ev = [] →
      y.process.pid = x.process.pid ∧ y.process.world = x.process.world :=
    fun x y ev hnext hq => by
      have h := liftSsaExt_step_drain_of_quiet_closed (pending := []) (w' := x.process.world)
        (htgtBlock x y ev hnext hq) hq hnext
      exact ⟨h.2.1, h.2.2⟩
  midHopSyncAt_of_quietClose_relR prefixSteps quiet covered
    (fun hrel => by
      obtain ⟨r, hrel'⟩ := hrel
      exact pid_world_of_relR_quiet_only hrel'
        (fun hp => by
          have ⟨_, _, _, _, _, hps⟩ := hp
          rcases hps with ⟨hagree | hwait, _⟩ | ⟨rfl, rfl⟩
          · exact ⟨(statesAgree_pid_eq hagree).symm, (statesAgree_world_eq hagree).symm⟩
          · exact ⟨(waitPair_pid_eq hwait).symm, (waitPair_world_eq hwait).symm⟩
          · have hstepsPW : ∀ {a b : FullMachine.State World} {tr : Trace},
                Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted) a tr b →
                eraseInternalEvents tr = [] →
                b.process.pid = a.process.pid ∧ b.process.world = a.process.world := by
              intro a b tr hs hqtr
              induction hs with
              | refl => exact ⟨rfl, rfl⟩
              | @next x y z head _ h1 _ ih =>
                rw [eraseInternalEvents_append] at hqtr
                obtain ⟨h1q, h2q⟩ := List.append_eq_nil_iff.mp hqtr
                have ⟨hp1, hw1⟩ := htgtQPW x y head h1 h1q
                have ⟨hp2, hw2⟩ := ih h2q
                exact ⟨hp2.trans hp1, hw2.trans hw1⟩
            have ⟨hpl, hwl⟩ := hstepsPW prefixSteps quiet
            exact ⟨by rw [← hpl, statesAgree_pid_eq hinitAgree],
                   by rw [← hwl, statesAgree_world_eq hinitAgree]⟩)
        htgtQPW
        (fun noNext hmatch =>
          let h := hstop (pending := []) (w' := start.process.world) noNext hmatch
          ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩))
    hcs
    (fun x y ev hnext hq => by
      have hnb := htgtNotBlk x y ev hnext hq
      unfold resumeStep at hnext
      cases hs : LiftSsaExt.step runtime lifted x with
      | next ev' y' =>
        rw [hs] at hnext; simp only [TracedStep.next.injEq] at hnext
        obtain ⟨rfl, rfl⟩ := hnext; exact htgtQPW x y' ev' hs hq
      | blocked ev' y' => exact absurd hs (hnb ev' y')
      | done _ _ => rw [hs] at hnext; cases hnext
      | stuck => rw [hs] at hnext; cases hnext)
    hpairNoBoot
    (fun x y ev hnext hq => by
      have hnb := htgtNotBlk x y ev hnext hq
      unfold resumeStep at hnext ⊢
      cases hs : LiftSsaExt.step runtime lifted x with
      | next ev' y' =>
        rw [hs] at hnext; simp only [TracedStep.next.injEq] at hnext
        obtain ⟨rfl, rfl⟩ := hnext
        obtain ⟨hD, hp, hw⟩ := liftSsaExt_step_drain_of_quiet_closed (htgtBlock x y' ev' hs hq) hq hs
        rw [hD]; exact ⟨rfl, hp, hw⟩
      | blocked ev' y' => exact absurd hs (hnb ev' y')
      | done _ _ => rw [hs] at hnext; cases hnext
      | stuck => rw [hs] at hnext; cases hnext)
    (fun x y ev hnext hq =>
      liftSsaExt_step_drain_of_quiet_closed (htgtBlock x y ev hnext hq) hq hnext)
    (fun x y ev hnext hq =>
      liftGuard_sourceStep_drain_of_quiet
        (by have h := hsrcBlock x y ev hnext hq; cases folded <;> exact h) hq hnext)
    hsrcNQ hstop

/-- **Non-quiet `LiftGuard.sourceStep` drain preservation with `.exec` wired directly to
`fullBeam_exec_bif_nonquiet_drain`** (covers all 8/8 `LiftGuard.SourceInstruction` constructors
and `.callBif` / `.callSizeBif` primitive instructions). -/
theorem liftGuard_sourceStep_nonquiet_drain_bif
    {runtime : Runtime World} {p : LiftGuard.SourceProgram}
    {s s' : FullMachine.State World} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hstep : match p with
      | .reference code =>
        match (code.code s.currentModule)[s.frame.point.pc]? with
        | some (.waitTimeout _ _) | some (.wait _) | some (.nifStart _ _ _) | none => False
        | some _ => True
      | .extended _ code =>
        match (code s.currentModule)[s.frame.point.pc]? with
        | some (.reference (.waitTimeout _ _))
        | some (.reference (.wait _))
        | some (.reference (.nifStart _ _ _))
        | some (.missingClosure) | none => False
        | some _ => True)
    (hne : eraseInternalEvents ev ≠ [])
    (hcont : ∀ m f xs (next : FullMachine.State World) (mode : FullMachine.CallMode),
      (match p with
        | .reference code => code.exports m f xs.length = .builtin
        | .extended tables _ => tables.exports m f xs.length = .builtin) →
      ∀ outD procD trD,
        runtime.callBif (drainProc next.process pending w') next.currentModule m f xs =
          (outD, procD, trD) →
        match outD with
        | .returned _ => ∃ dst, mode = .keep dst ∨ mode = .keepMany [dst]
        | .raised _ => next.frame.handlers ≠ [])
    (hbifExec : ∀ op args dsts (fail : Option Nat),
      match p with
      | .reference code => (code.code s.currentModule)[s.frame.point.pc]? = some (.exec op args dsts fail) →
        (match op with | .callBif _ _ | .callSizeBif _ _ => True | _ => False) ∧
        dsts.length = 1 ∧ (fail.isSome ∨ s.frame.handlers ≠ [])
      | .extended _ code => (code s.currentModule)[s.frame.point.pc]? = some (.reference (.exec op args dsts fail)) →
        (match op with | .callBif _ _ | .callSizeBif _ _ => True | _ => False) ∧
        dsts.length = 1 ∧ (fail.isSome ∨ s.frame.handlers ≠ []))
    (hnext : LiftGuard.sourceStep runtime p s = .next ev s') :
    ∃ evD s'D,
      LiftGuard.sourceStep runtime p (drainState s pending w') = .next evD s'D ∧
      eraseInternalEvents evD ≠ [] := by
  cases p with
  | reference code =>
    dsimp only at hstep hbifExec
    dsimp only [LiftGuard.sourceStep, FullBeam.step] at hnext ⊢
    cases hfetch : (code.code s.currentModule)[s.frame.point.pc]? with
    | none => rw [hfetch] at hstep; exact hstep.elim
    | some ins =>
      rw [hfetch] at hstep hnext
      rw [show (drainState s pending w').currentModule = s.currentModule from rfl,
        show (drainState s pending w').frame.point.pc = s.frame.point.pc from rfl, hfetch]
      exact fullBeam_exec_nonquiet_drain_any (by cases ins <;> first | exact hstep | trivial) hne
        (fun mm ff xs next md _ => hcont mm ff xs next md)
        (fun op args dsts fail h => by
          have ⟨hbo, hdst, hfail⟩ := hbifExec op args dsts fail (by
            cases ins <;> first | (rw [← h]; exact hfetch) | cases h)
          rw [h] at hnext
          exact fun hex => fullBeam_exec_bif_nonquiet_drain (pending := pending) (w' := w') hbo hne hdst hfail hex) hnext
  | extended tables code =>
    dsimp only at hstep hbifExec
    cases hfetch : (code s.currentModule)[s.frame.point.pc]? with
    | none => rw [hfetch] at hstep; exact hstep.elim
    | some si =>
      rw [hfetch] at hstep
      have hfetchD : (code (drainState s pending w').currentModule)[
          (drainState s pending w').frame.point.pc]? = some si := hfetch
      cases si with
      | reference ins =>
        dsimp only [LiftGuard.sourceStep] at hnext ⊢
        rw [hfetch] at hnext; rw [hfetchD]
        exact fullBeam_exec_nonquiet_drain_any (by cases ins <;> first | exact hstep | trivial) hne
          (fun mm ff xs next md _ => hcont mm ff xs next md)
          (fun op args dsts fail h => by
            have ⟨hbo, hdst, hfail⟩ := hbifExec op args dsts fail (by
              cases ins <;> first | (rw [← h]; exact hfetch) | cases h)
            rw [h] at hnext
            exact fun hex => fullBeam_exec_bif_nonquiet_drain (pending := pending) (w' := w') hbo hne hdst hfail hex) hnext
      | guard _ =>
        obtain ⟨hD, _, _⟩ := liftGuard_guard_select_drain (pending := pending) (w' := w')
          (by rw [hfetch]; trivial) hnext
        exact ⟨ev, drainState s' pending w', hD, hne⟩
      | select _ =>
        obtain ⟨hD, _, _⟩ := liftGuard_guard_select_drain (pending := pending) (w' := w')
          (by rw [hfetch]; trivial) hnext
        exact ⟨ev, drainState s' pending w', hD, hne⟩
      | data _ =>
        obtain ⟨hD, _, _⟩ := liftGuard_pure_source_drain (pending := pending) (w' := w')
          (by rw [hfetch]; trivial) hnext
        exact ⟨ev, drainState s' pending w', hD, hne⟩
      | raise _ =>
        obtain ⟨hD, _, _⟩ := liftGuard_pure_source_drain (pending := pending) (w' := w')
          (by rw [hfetch]; trivial) hnext
        exact ⟨ev, drainState s' pending w', hD, hne⟩
      | trim _ =>
        obtain ⟨hD, _, _⟩ := liftGuard_pure_source_drain (pending := pending) (w' := w')
          (by rw [hfetch]; trivial) hnext
        exact ⟨ev, drainState s' pending w', hD, hne⟩
      | tailClosure _ _ =>
        dsimp only [LiftGuard.sourceStep] at hnext ⊢
        rw [hfetch] at hnext; rw [hfetchD]
        exact fullBeam_exec_nonquiet_drain_any trivial hne
          (fun mm ff xs next md _ => hcont mm ff xs next md)
          (fun _ _ _ _ h => by cases h) hnext
      | missingClosure => exact hstep.elim

/-- **Top-level `NativeRefinesCut` wrapper directly combining
`nativeRefinesCut_of_followed_prog_quietClose`, `midHopSyncAt_of_quietClose_quiet_pw`, and
`liftGuard_sourceStep_nonquiet_drain_bif`** (zero `hsrcPW`, zero non-quiet `htgtPW`, zero `hextra`,
zero `hdiv`/`hflush`/`hsusp`/`hcsLow`!). -/
theorem nativeRefinesCut_of_followed_prog_quiet_pw_bif
    {isa : Spec.Mach.LTS} {reds : RedsBackend isa.St}
    {model : NativeModel isa.St World} {obj : Image}
    {i : MachEvInst} {guard : MachEv.State World → Prop}
    (prod : Production) (raw : List (Slice Std.U8)) (target : Target)
    (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img : Image)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (run : CutStmtSync.CertifiedRunCutSync prod raw target witness st img)
    (real : RealLift st.core)
    {lifted : LiftSsaExt.Program} {input lowered : FullSsa.Program}
    (linked : LiftSsaExt.program st.core (linkExternal real.link) real.funTable = some lifted)
    (hlinkEq : real.link = model.link)
    (htableEq : real.funTable = some st.funIndex)
    (atoms : RuntimeAtomsAgree real.link.names model.runtime)
    (shape : LiftFamilySites.ProgramShape real.beam)
    (bifs : LiftVisibleExports.BifFirstExactN real.link real.link.names)
    (inLinks : Opt.Extracted.CoreToFullSsa.programExt st.core (linkExternal real.link)
      real.funTable = some input)
    (hopt : st.optimized = st.core)
    (lowLinks : Opt.Extracted.CoreToFullSsa.programExt (loweredProgram st.optimized st.low)
      (linkExternal model.link) (some st.funIndex) = some lowered)
    (call : Opt.FullPassSound.ExportedCall) (process : Process World) (s t : Point)
    (valid : call.ValidFor input)
    (runtimeLinked : input.RuntimeLinked model.runtime)
    (hs : call.entry input = some s) (ht : call.entry lowered = some t)
    {P : RouteB.Checker.CutWhole.WProg World}
    {row : MachEv.AbiRow} {sigs : SsaSym.Sigs} {cert : Sim.MachRel.Cert}
    (harch : P.arch = i.arch) (hprogP : P.prog = i.prog) (htbl : P.tbl = i.tbl World)
    (hruntime : P.runtime = model.runtime) (hcode : P.code = lowered)
    (hf0Adm : P.prog.f0Adm = CutStmtSync.commutesOf model.link.names)
    (hstat : ∀ cm ma pw, RouteB.Checker.WholeStep.ProgStat
      (RouteB.Checker.CutWholeBootRun.withProph P cm ma pw) i.abi row sigs)
    (ulens : ∀ L ∈ P.ulens, 0 < L) (hne : ∃ L, L ∈ P.ulens)
    (hX : RouteB.Checker.CutWholeBoot.BootX P i.abi cert)
    (hcert : ∀ g fc, cert.funcs g = some fc → g < P.nfun)
    {native : EventState isa.St World} {s0 : MachEv.State World}
    (srcStart : FullMachine.State World)
    (boot : SourceBoot real.canonical call process srcStart)
    (bP : RouteB.Checker.FollowRun.Boot P i.abi cert s0
      (FullMachine.State.initial t process call.args))
    (O : RouteB.Checker.FollowStubCut.RunsOweCut P i.abi drainPrefix row
      (FullMachine.State.initial t process call.args) s0)
    (safeCutW : ∀ τ : Traj (RouteB.Checker.CutWholeRuns.edgeW P i.abi) s0,
      RouteB.Checker.CutWholeSync.SafeFromWCut
        (RouteB.Checker.FollowRun.selfProg τ) i.abi
        (RouteB.Checker.FollowRun.selfRun τ) drainPrefix
        (FullMachine.State.initial t process call.args))
    (ap : RouteB.Checker.RecvTotal.RetApart P.arch)
    (live : ∀ {x}, guard x → RouteB.Checker.CutDead.LiveGuard P.arch i.abi P.prog P.tbl x)
    (outer : FirstHopI isa reds model obj i guard)
    (howedNil : ∀ {t' m owed}, outer.related t' m owed → owed = [])
    (rel0 : outer.related native s0 [])
    (hguard : ∀ {n tr s'}, RelSeg (MachEvStep i.arch i.abi i.prog (i.tbl World) model.runtime) s0 n tr s' → guard s')
    (hprog : ∀ trace reached, EventPath (stripEdge (NativeEdge isa reds model obj)) native trace reached →
      (∃ events next, stripEdge (NativeEdge isa reds model obj) reached events next) ∨
        (∃ last final, EventFinal model.abi.strip reached last final) ∨
        model.abi.strip.failStopAt reached.cpu ∨
        ∃ e, model.abi.strip.envEndAt reached.cpu reached.world e)
    (safeLow : SafeFromCut
      (addSyncEdge model.runtime (CutStmtSync.commutesOf model.link.names) drainPrefix
        (resumeStep (FullSsa.step model.runtime input)))
      (FullSsa.step model.runtime input) (FullMachine.State.initial s process call.args))
    (safe : SafeFromCut (sourceStepCutResumed model.runtime model.link.names drainPrefix real.canonical)
      (LiftGuard.sourceStep model.runtime real.canonical) srcStart)
    (safeCanon : SafeFrom (LiftGuard.sourceStep model.runtime real.canonical) srcStart)
    (safeCutFold : ∀ n tr s'',
      RelSeg (addSyncEdge model.runtime (CutStmtSync.commutesOf model.link.names) drainPrefix
        (resumeStep (LiftGuard.sourceStep model.runtime real.folded))) srcStart n tr s'' →
      LiftGuard.sourceStep model.runtime real.folded s'' ≠ .stuck)
    {canSyncLifted : FullMachine.State World → Prop}
    (hcsProj : ∀ {u v},
      (Classical.choice (LiftProjectStep.projectHopSync
        (commutes := CutStmtSync.commutesOf model.link.names) (drainPrefix := drainPrefix)
        model.runtime
        (show LiftSsaExt.program st.core (linkExternal model.link) (some st.funIndex) = some lifted by
          rwa [← hlinkEq, ← htableEq])
        (show Opt.Extracted.CoreToFullSsa.programExt st.core (linkExternal model.link)
            (some st.funIndex) = some input by
          rwa [← hlinkEq, ← htableEq])
        s process call.args)).hop.sim.related u v →
      AtSyncChain input u.currentModule u.frame.point.pc →
      canSyncLifted v)
    (hmidArgs : ∀ (prefixEvents : Trace) (landed : FullMachine.State World)
      (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step model.runtime lifted)
        (FullMachine.State.initial s process call.args) prefixEvents landed)
      (quiet : eraseInternalEvents prefixEvents = [])
      (covered : @JoinedCoveredSync World model.runtime
        (CutStmtSync.commutesOf model.link.names) drainPrefix st.core real.progOf
        real.folded lifted srcStart landed
        (fun a b => @LiftMixed.StatesAgree World st.core real.progOf lifted a b ∨
          @LiftReceiveWait.WaitPair World model.runtime
            (LiftIndirect.foldClosureTails real.tailSites real.canonical) lifted st.core real.progOf a b)),
      letI : LiftMixed.ProgOf st.core := real.progOf
      let rc := resumableSyncOf prefixSteps quiet covered
      (∀ {a b}, LiftResumable.Pair rc a b →
        ¬ (a = srcStart ∧ b = FullMachine.State.initial s process call.args)) ∧
      (∀ x y ev, LiftSsaExt.step model.runtime lifted x = .next ev y →
        eraseInternalEvents ev = [] →
        match lifted.fetch x.frame.point with
        | some (.reference (.prim pb)) => isNonMailboxPrim pb.op
        | some (.reference (.control (.recvWait _ _)))
        | some (.reference (.control (.recvWaitForever _))) => False
        | some (.reference (.control _)) => True
        | some (.reference (.ext _)) => False
        | some (.primitive op _ _ _) => isNonMailboxLiftPrim op
        | some (.caughtPrimitive op _ _ _) => isNonMailboxLiftPrim op
        | some (.caughtCall (.recvWait _ _) _)
        | some (.caughtCall (.recvWaitForever _) _) => False
        | some (.caughtCall _ _) => True
        | some (.select _ _ _ _) => True
        | some (.landing _ _) => True
        | _ => False) ∧
      (∀ x y ev, resumeStep (LiftSsaExt.step model.runtime lifted) x = .next ev y →
        eraseInternalEvents ev = [] →
        ∀ ev' y', LiftSsaExt.step model.runtime lifted x ≠ .blocked ev' y') ∧
      (∀ x y ev, LiftGuard.sourceStep model.runtime real.folded x = .next ev y →
        eraseInternalEvents ev = [] →
        match real.folded with
        | .reference code =>
          match (code.code x.currentModule)[x.frame.point.pc]? with
          | some ins =>
            match ins with
            | .waitTimeout _ _ | .wait _ | .nifStart _ _ _ => False
            | .exec op _ _ _ => isNonMailboxPrim op
            | _ => True
          | none => False
        | .extended _ code =>
          match (code x.currentModule)[x.frame.point.pc]? with
          | some (.reference ins) =>
            match ins with
            | .waitTimeout _ _ | .wait _ | .nifStart _ _ _ => False
            | .exec op _ _ _ => isNonMailboxPrim op
            | _ => True
          | some (.missingClosure) | none => False
          | some _ => True) ∧
      (∀ {pending w' s0' s' events},
        LiftGuard.sourceStep model.runtime real.folded s0' = .next events s' →
        eraseInternalEvents events ≠ [] →
        (match real.folded with
          | .reference code =>
            match (code.code s0'.currentModule)[s0'.frame.point.pc]? with
            | some (.waitTimeout _ _) | some (.wait _) | some (.nifStart _ _ _) | none => False
            | some _ => True
          | .extended _ code =>
            match (code s0'.currentModule)[s0'.frame.point.pc]? with
            | some (.reference (.waitTimeout _ _))
            | some (.reference (.wait _))
            | some (.reference (.nifStart _ _ _))
            | some (.missingClosure) | none => False
            | some _ => True) ∧
        (∀ m f xs (next : FullMachine.State World) (mode : FullMachine.CallMode),
          (match real.folded with
            | .reference code => code.exports m f xs.length = .builtin
            | .extended tables _ => tables.exports m f xs.length = .builtin) →
          ∀ outD procD trD,
            model.runtime.callBif (drainProc next.process pending w') next.currentModule m f xs =
              (outD, procD, trD) →
            match outD with
            | .returned _ => ∃ dst, mode = .keep dst ∨ mode = .keepMany [dst]
            | .raised _ => next.frame.handlers ≠ []) ∧
        (∀ op args dsts (fail : Option Nat),
          match real.folded with
          | .reference code => (code.code s0'.currentModule)[s0'.frame.point.pc]? = some (.exec op args dsts fail) →
            (match op with | .callBif _ _ | .callSizeBif _ _ => True | _ => False) ∧
            dsts.length = 1 ∧ (fail.isSome ∨ s0'.frame.handlers ≠ [])
          | .extended _ code => (code s0'.currentModule)[s0'.frame.point.pc]? = some (.reference (.exec op args dsts fail)) →
            (match op with | .callBif _ _ | .callSizeBif _ _ => True | _ => False) ∧
            dsts.length = 1 ∧ (fail.isSome ∨ s0'.frame.handlers ≠ []))) ∧
      (∀ {pending w' s0' atEnd},
        (∀ events s', LiftGuard.sourceStep model.runtime real.folded s0' ≠ .next events s') →
        LiftResumable.StopMatch rc
          (LiftGuard.sourceStep model.runtime real.folded s0')
          (LiftSsaExt.step model.runtime lifted atEnd) →
        (∀ events s',
          LiftGuard.sourceStep model.runtime real.folded (drainState s0' pending w') ≠ .next events s') ∧
        (∀ ev sw, LiftGuard.sourceStep model.runtime real.folded s0' ≠ .blocked ev sw) ∧
        (LiftGuard.sourceStep model.runtime real.folded s0' = .stuck →
          LiftGuard.sourceStep model.runtime real.folded (drainState s0' pending w') = .stuck) ∧
        (LiftSsaExt.step model.runtime lifted atEnd = .stuck →
          LiftSsaExt.step model.runtime lifted (drainState atEnd pending w') = .stuck) ∧
        (∀ ev f, LiftGuard.sourceStep model.runtime real.folded s0' = .done ev f →
          LiftGuard.sourceStep model.runtime real.folded (drainState s0' pending w') = .done ev f) ∧
        (∀ ev f, LiftSsaExt.step model.runtime lifted atEnd = .done ev f →
          LiftSsaExt.step model.runtime lifted (drainState atEnd pending w') = .done ev f) ∧
        atEnd.process.pid = s0'.process.pid ∧
        atEnd.process.world = s0'.process.world)) :
    NativeRefinesCut
      (stripEdge (NativeEdge isa reds model obj))
      model.abi.strip
      native
      (sourceStepCutResumed model.runtime model.link.names drainPrefix real.canonical)
      (sourceDoneCut model.runtime real.canonical)
      (fun x tr x' => stripStep (LiftGuard.sourceStep model.runtime real.canonical) x = .blocked tr x')
      srcStart :=
  nativeRefinesCut_of_followed_prog_quietClose prod raw target witness st img drainPrefix
    run real linked hlinkEq htableEq atoms shape bifs inLinks hopt lowLinks call process s t
    valid runtimeLinked hs ht harch hprogP htbl hruntime hcode hf0Adm hstat ulens hne hX hcert
    srcStart boot bP O safeCutW ap live outer howedNil rel0 hguard hprog safeLow safe safeCanon
    safeCutFold hcsProj
    (fun prefixEvents landed prefixSteps quiet covered agreement => by
      letI : LiftMixed.ProgOf st.core := real.progOf
      obtain ⟨hnoBoot, htgtBlock, htgtNotBlk, hsrcBlock, hnqArgs, hstop⟩ :=
        hmidArgs prefixEvents landed prefixSteps quiet covered
      exact ⟨midHopSyncAt_of_quietClose_quiet_pw prefixSteps quiet covered
        agreement (fun _ _ => trivial) hnoBoot
        htgtBlock htgtNotBlk hsrcBlock
        (fun hnext hneEv => by
          obtain ⟨hs, hc, hb⟩ := hnqArgs hnext hneEv
          exact liftGuard_sourceStep_nonquiet_drain_bif hs hneEv hc hb hnext)
        hstop⟩)

/-- **Any non-wait, non-NIF `FullBeam.exec` `.done` step stays `.done` with the same trace and
final value under `drainState`.** -/
theorem fullBeam_exec_done_drain
    {runtime : Runtime World} {p : FullBeam.Program}
    {s : FullMachine.State World} {ins : FullBeam.Instr}
    {ev : Trace} {final : Final}
    {pending : List (Bool × FullVal)} {w' : World}
    (hnw : match ins with
      | .waitTimeout _ _ | .wait _ | .nifStart _ _ _ => False
      | _ => True)
    (heval : match ins with
      | .exec op _ _ _ =>
        ∀ args,
          match op.eval runtime s.currentModule s.process args with
          | .values defs proc tr =>
            op.eval runtime s.currentModule (drainState s pending w').process args =
              .values defs (drainProc proc pending w') tr
          | .failed exc proc tr =>
            op.eval runtime s.currentModule (drainState s pending w').process args =
              .failed exc (drainProc proc pending w') tr
          | .malformed =>
            op.eval runtime s.currentModule (drainState s pending w').process args = .malformed
      | _ => True)
    (hcallDone : ∀ m f xs mode,
      FullMachine.callExt runtime p.exports p.funs s m f xs mode = .done ev final →
      FullMachine.callExt runtime p.exports p.funs (drainState s pending w') m f xs mode =
        .done ev final)
    (hfunDone : ∀ fn xs mode,
      FullMachine.callFun runtime p.exports p.funs s fn xs mode = .done ev final →
      FullMachine.callFun runtime p.exports p.funs (drainState s pending w') fn xs mode =
        .done ev final)
    (happlyDone : ∀ m f xs mode,
      FullMachine.apply runtime p.exports p.funs s m f xs mode = .done ev final →
      FullMachine.apply runtime p.exports p.funs (drainState s pending w') m f xs mode =
        .done ev final)
    (hdone : FullBeam.exec runtime p s ins = .done ev final) :
    FullBeam.exec runtime p (drainState s pending w') ins = .done ev final := by
  cases ins with
  | exec op args dsts fail =>
    dsimp only [FullBeam.exec] at hdone ⊢
    cases hargs : args.mapM (FullBeam.Src.read s.frame.regs) with
    | none => rw [hargs] at hdone; cases hdone
    | some vs =>
      have hargsD : args.mapM (FullBeam.Src.read (drainState s pending w').frame.regs) = some vs := hargs
      rw [hargs] at hdone; rw [hargsD]; dsimp only at hdone ⊢
      have hev := heval vs
      cases ho : op.eval runtime s.currentModule s.process vs with
      | malformed => rw [ho] at hdone; cases hdone
      | values defs proc tr =>
        rw [ho] at hdone; dsimp only at hdone
        cases hwr : s.frame.regs.writeMany dsts defs <;> rw [hwr] at hdone <;> cases hdone
      | failed exc proc tr =>
        rw [ho] at hdone hev; dsimp only at hdone ⊢
        rw [show (drainState s pending w').currentModule = s.currentModule from rfl, hev]
        dsimp only
        cases fail with
        | some pc =>
          unfold FullMachine.jump at hdone
          by_cases hle : pc ≤ s.frame.point.pc <;> simp [hle, TracedStep.prepend] at hdone
        | none =>
          simp only [FullMachine.State.raise] at hdone ⊢
          cases hu : FullMachine.unwind proc exc s.frame s.stack with
          | next _ _ => simp [hu, TracedStep.prepend] at hdone
          | blocked _ _ => simp [hu, TracedStep.prepend] at hdone
          | stuck => simp [hu, TracedStep.prepend] at hdone
          | done e f =>
            simp only [hu, TracedStep.prepend, TracedStep.done.injEq] at hdone
            obtain ⟨rfl, rfl⟩ := hdone
            have huD := unwind_done_drain (pending := pending) (w' := w') hu
            rw [show (drainState s pending w').frame = s.frame from rfl,
                show (drainState s pending w').stack = s.stack from rfl]
            simpa only [drainProc, TracedStep.prepend] using congrArg (TracedStep.prepend tr) huD
  | jump pc =>
    dsimp only [FullBeam.exec] at hdone
    unfold FullMachine.jump at hdone
    by_cases hle : pc ≤ s.frame.point.pc <;> simp [hle] at hdone
  | tryEnter _ _ =>
    dsimp only [FullBeam.exec, FullMachine.pushHandler] at hdone
    cases h : s.frame.handlers <;> simp [h] at hdone
  | tryEnd _ =>
    dsimp only [FullBeam.exec, FullMachine.tryEnd, FullMachine.popHandler] at hdone
    cases h : s.frame.handlers with
    | nil => simp [h] at hdone
    | cons hd tl => simp [h] at hdone; split at hdone <;> cases hdone
  | tryCase _ =>
    dsimp only [FullBeam.exec, FullMachine.tryCase] at hdone
    cases h : s.frame.caught with
    | none => simp [h] at hdone
    | some p =>
      rcases p with ⟨hd, exc⟩
      simp only [h] at hdone
      split at hdone <;> cases hdone
  | tryCaseEnd arg =>
    dsimp only [FullBeam.exec] at hdone ⊢
    cases harg : arg.read s.frame.regs with
    | none => rw [harg] at hdone; cases hdone
    | some val =>
      have hargD : arg.read (drainState s pending w').frame.regs = some val := harg
      rw [harg] at hdone; rw [hargD]; dsimp only at hdone ⊢
      unfold FullMachine.tryCaseEnd at hdone ⊢
      simp only [FullMachine.State.raise] at hdone ⊢
      exact unwind_done_drain (pending := pending) (w' := w') hdone
  | catchEnter _ _ =>
    dsimp only [FullBeam.exec, FullMachine.pushHandler] at hdone
    cases h : s.frame.handlers <;> simp [h] at hdone
  | catchEnd _ =>
    dsimp only [FullBeam.exec, FullMachine.catchEnd] at hdone
    cases h : s.frame.caught with
    | none =>
      simp only [h, FullMachine.popHandler] at hdone
      cases hh : s.frame.handlers with
      | nil => simp [hh] at hdone
      | cons hd tl => simp [hh] at hdone; split at hdone <;> cases hdone
    | some p =>
      rcases p with ⟨hd, exc⟩
      simp only [h] at hdone
      split at hdone <;> cases hdone
  | raise cls reason stacktrace =>
    dsimp only [FullBeam.exec] at hdone ⊢
    cases hr : reason.read s.frame.regs with
    | none => rw [hr] at hdone; cases hdone
    | some rval =>
      cases hs' : stacktrace.read s.frame.regs with
      | none => rw [hr, hs'] at hdone; cases hdone
      | some sval =>
        have hrD : reason.read (drainState s pending w').frame.regs = some rval := hr
        have hsD : stacktrace.read (drainState s pending w').frame.regs = some sval := hs'
        rw [hr, hs'] at hdone; rw [hrD, hsD]; dsimp only at hdone ⊢
        exact unwind_done_drain (pending := pending) (w' := w') hdone
  | callLocal target args mode =>
    dsimp only [FullBeam.exec] at hdone
    cases hargs : args.mapM (FullBeam.Src.read s.frame.regs) with
    | none => rw [hargs] at hdone; cases hdone
    | some vs =>
      rw [hargs] at hdone; dsimp only at hdone
      unfold FullMachine.callLocal FullMachine.enterCall at hdone
      cases mode <;> simp [TracedStep.prepend] at hdone
      all_goals
        cases hst : s.frame.regs.writeMany _ _ <;> simp [hst] at hdone
  | callExt m f args mode =>
    dsimp only [FullBeam.exec] at hdone ⊢
    cases hargs : args.mapM (FullBeam.Src.read s.frame.regs) with
    | none => rw [hargs] at hdone; cases hdone
    | some vs =>
      have hargsD : args.mapM (FullBeam.Src.read (drainState s pending w').frame.regs) = some vs := hargs
      rw [hargs] at hdone; rw [hargsD]; dsimp only at hdone ⊢
      exact hcallDone m f vs mode hdone
  | callFun funArg args mode =>
    dsimp only [FullBeam.exec] at hdone ⊢
    cases hf : funArg.read s.frame.regs with
    | none => rw [hf] at hdone; cases hdone
    | some fn =>
      cases hargs : args.mapM (FullBeam.Src.read s.frame.regs) with
      | none => rw [hf, hargs] at hdone; cases hdone
      | some vs =>
        have hfD : funArg.read (drainState s pending w').frame.regs = some fn := hf
        have hargsD : args.mapM (FullBeam.Src.read (drainState s pending w').frame.regs) = some vs := hargs
        rw [hf, hargs] at hdone; rw [hfD, hargsD]; dsimp only at hdone ⊢
        exact hfunDone fn vs mode hdone
  | apply modArg funArg args mode =>
    dsimp only [FullBeam.exec] at hdone ⊢
    cases hm : modArg.read s.frame.regs with
    | none => rw [hm] at hdone; cases hdone
    | some mv =>
      cases hf : funArg.read s.frame.regs with
      | none => rw [hm, hf] at hdone; cases hdone
      | some fv =>
        cases hargs : args.mapM (FullBeam.Src.read s.frame.regs) with
        | none => rw [hm, hf, hargs] at hdone; cases hdone
        | some vs =>
          have hmD : modArg.read (drainState s pending w').frame.regs = some mv := hm
          have hfD : funArg.read (drainState s pending w').frame.regs = some fv := hf
          have hargsD : args.mapM (FullBeam.Src.read (drainState s pending w').frame.regs) = some vs := hargs
          rw [hm, hf, hargs] at hdone; rw [hmD, hfD, hargsD]; dsimp only at hdone ⊢
          exact happlyDone mv fv vs mode hdone
  | waitTimeout _ _ | wait _ | nifStart _ _ _ => exact hnw.elim
  | redsCheck _ => simp [FullBeam.exec] at hdone
  | ret arg =>
    dsimp only [FullBeam.exec] at hdone ⊢
    cases ha : arg.read s.frame.regs with
    | none => rw [ha] at hdone; cases hdone
    | some val =>
      have haD : arg.read (drainState s pending w').frame.regs = some val := ha
      rw [ha] at hdone; rw [haD]; dsimp only at hdone ⊢
      exact returnValues_done_drain (pending := pending) (w' := w') hdone

/-- **Any non-wait, non-NIF `FullBeam.exec` `.stuck` step stays `.stuck` under `drainState`.** -/
theorem fullBeam_exec_stuck_drain
    {runtime : Runtime World} {p : FullBeam.Program}
    {s : FullMachine.State World} {ins : FullBeam.Instr}
    {pending : List (Bool × FullVal)} {w' : World}
    (hnw : match ins with
      | .waitTimeout _ _ | .wait _ | .nifStart _ _ _ => False
      | _ => True)
    (heval : match ins with
      | .exec op _ _ _ =>
        ∀ args,
          match op.eval runtime s.currentModule s.process args with
          | .values defs proc tr =>
            op.eval runtime s.currentModule (drainState s pending w').process args =
              .values defs (drainProc proc pending w') tr
          | .failed exc proc tr =>
            op.eval runtime s.currentModule (drainState s pending w').process args =
              .failed exc (drainProc proc pending w') tr
          | .malformed =>
            op.eval runtime s.currentModule (drainState s pending w').process args = .malformed
      | _ => True)
    (hcallStuck : ∀ m f xs mode,
      FullMachine.callExt runtime p.exports p.funs s m f xs mode = .stuck →
      FullMachine.callExt runtime p.exports p.funs (drainState s pending w') m f xs mode = .stuck)
    (hfunStuck : ∀ fn xs mode,
      FullMachine.callFun runtime p.exports p.funs s fn xs mode = .stuck →
      FullMachine.callFun runtime p.exports p.funs (drainState s pending w') fn xs mode = .stuck)
    (happlyStuck : ∀ m f xs mode,
      FullMachine.apply runtime p.exports p.funs s m f xs mode = .stuck →
      FullMachine.apply runtime p.exports p.funs (drainState s pending w') m f xs mode = .stuck)
    (hstuck : FullBeam.exec runtime p s ins = .stuck) :
    FullBeam.exec runtime p (drainState s pending w') ins = .stuck := by
  cases ins with
  | exec op args dsts fail =>
    dsimp only [FullBeam.exec] at hstuck ⊢
    cases hargs : args.mapM (FullBeam.Src.read s.frame.regs) with
    | none =>
      have hargsD : args.mapM (FullBeam.Src.read (drainState s pending w').frame.regs) = none := hargs
      rw [hargsD]
    | some vs =>
      have hargsD : args.mapM (FullBeam.Src.read (drainState s pending w').frame.regs) = some vs := hargs
      rw [hargs] at hstuck; rw [hargsD]; dsimp only at hstuck ⊢
      have hev := heval vs
      cases ho : op.eval runtime s.currentModule s.process vs with
      | malformed =>
        rw [ho] at hev
        rw [show (drainState s pending w').currentModule = s.currentModule from rfl, hev]
      | values defs proc tr =>
        rw [ho] at hstuck hev; dsimp only at hstuck ⊢
        rw [show (drainState s pending w').currentModule = s.currentModule from rfl, hev]
        dsimp only
        cases hwr : s.frame.regs.writeMany dsts defs with
        | none =>
          rw [show (drainState s pending w').frame.regs = s.frame.regs from rfl, hwr]
        | some regs => rw [hwr] at hstuck; cases hstuck
      | failed exc proc tr =>
        rw [ho] at hstuck hev; dsimp only at hstuck ⊢
        rw [show (drainState s pending w').currentModule = s.currentModule from rfl, hev]
        dsimp only
        cases fail with
        | some pc =>
          unfold FullMachine.jump at hstuck
          by_cases hle : pc ≤ s.frame.point.pc <;> simp [hle, TracedStep.prepend] at hstuck
        | none =>
          simp only [FullMachine.State.raise] at hstuck ⊢
          cases hu : FullMachine.unwind proc exc s.frame s.stack with
          | next _ _ => simp [hu, TracedStep.prepend] at hstuck
          | blocked _ _ => simp [hu, TracedStep.prepend] at hstuck
          | done _ _ => simp [hu, TracedStep.prepend] at hstuck
          | stuck =>
            have huD := unwind_stuck_drain (pending := pending) (w' := w') hu
            rw [show (drainState s pending w').frame = s.frame from rfl,
                show (drainState s pending w').stack = s.stack from rfl]
            simpa only [drainProc, TracedStep.prepend] using congrArg (TracedStep.prepend tr) huD
  | jump pc =>
    dsimp only [FullBeam.exec] at hstuck
    unfold FullMachine.jump at hstuck
    by_cases hle : pc ≤ s.frame.point.pc <;> simp [hle] at hstuck
  | tryEnter _ _ =>
    dsimp only [FullBeam.exec, FullMachine.pushHandler] at hstuck ⊢
    cases h : s.frame.handlers <;> simp [h] at hstuck ⊢
  | tryEnd _ =>
    dsimp only [FullBeam.exec, FullMachine.tryEnd, FullMachine.popHandler] at hstuck ⊢
    rw [show (drainState s pending w').frame.handlers = s.frame.handlers from rfl]
    cases h : s.frame.handlers with
    | nil => simp [h] at hstuck ⊢
    | cons hd tl => simp only [h] at hstuck ⊢; split at hstuck <;> simp_all
  | tryCase _ =>
    dsimp only [FullBeam.exec, FullMachine.tryCase] at hstuck ⊢
    rw [show (drainState s pending w').frame.caught = s.frame.caught from rfl]
    cases h : s.frame.caught with
    | none => simp [h] at hstuck ⊢
    | some p =>
      rcases p with ⟨hd, exc⟩
      simp only [h] at hstuck ⊢
      split at hstuck <;> simp_all
  | tryCaseEnd arg =>
    dsimp only [FullBeam.exec] at hstuck ⊢
    cases harg : arg.read s.frame.regs with
    | none =>
      have hargD : arg.read (drainState s pending w').frame.regs = none := harg
      rw [hargD]
    | some val =>
      have hargD : arg.read (drainState s pending w').frame.regs = some val := harg
      rw [harg] at hstuck; rw [hargD]; dsimp only at hstuck ⊢
      unfold FullMachine.tryCaseEnd at hstuck ⊢
      simp only [FullMachine.State.raise] at hstuck ⊢
      exact unwind_stuck_drain (pending := pending) (w' := w') hstuck
  | catchEnter _ _ =>
    dsimp only [FullBeam.exec, FullMachine.pushHandler] at hstuck ⊢
    cases h : s.frame.handlers <;> simp [h] at hstuck ⊢
  | catchEnd _ =>
    dsimp only [FullBeam.exec, FullMachine.catchEnd] at hstuck ⊢
    cases h : s.frame.caught with
    | none =>
      simp only [show (drainState s pending w').frame.caught = s.frame.caught from rfl, h,
                 FullMachine.popHandler,
                 show (drainState s pending w').frame.handlers = s.frame.handlers from rfl] at hstuck ⊢
      cases hh : s.frame.handlers with
      | nil => simp [hh] at hstuck ⊢
      | cons hd tl => simp only [hh] at hstuck ⊢; split at hstuck <;> simp_all
    | some p =>
      rcases p with ⟨hd, exc⟩
      simp only [show (drainState s pending w').frame.caught = s.frame.caught from rfl, h] at hstuck ⊢
      split at hstuck <;> simp_all
  | raise cls reason stacktrace =>
    dsimp only [FullBeam.exec] at hstuck ⊢
    cases hr : reason.read s.frame.regs with
    | none =>
      have hrD : reason.read (drainState s pending w').frame.regs = none := hr
      rw [hrD]
    | some rval =>
      cases hs' : stacktrace.read s.frame.regs with
      | none =>
        have hrD : reason.read (drainState s pending w').frame.regs = some rval := hr
        have hsD : stacktrace.read (drainState s pending w').frame.regs = none := hs'
        rw [hrD, hsD]
      | some sval =>
        have hrD : reason.read (drainState s pending w').frame.regs = some rval := hr
        have hsD : stacktrace.read (drainState s pending w').frame.regs = some sval := hs'
        rw [hr, hs'] at hstuck; rw [hrD, hsD]; dsimp only at hstuck ⊢
        exact unwind_stuck_drain (pending := pending) (w' := w') hstuck
  | callLocal target args mode =>
    dsimp only [FullBeam.exec] at hstuck ⊢
    cases hargs : args.mapM (FullBeam.Src.read s.frame.regs) with
    | none =>
      have hargsD : args.mapM (FullBeam.Src.read (drainState s pending w').frame.regs) = none := hargs
      rw [hargsD]
    | some vs =>
      have hargsD : args.mapM (FullBeam.Src.read (drainState s pending w').frame.regs) = some vs := hargs
      rw [hargs] at hstuck; dsimp only at hstuck
      unfold FullMachine.callLocal FullMachine.enterCall at hstuck
      simp [TracedStep.prepend] at hstuck
  | callExt m f args mode =>
    dsimp only [FullBeam.exec] at hstuck ⊢
    cases hargs : args.mapM (FullBeam.Src.read s.frame.regs) with
    | none =>
      have hargsD : args.mapM (FullBeam.Src.read (drainState s pending w').frame.regs) = none := hargs
      rw [hargsD]
    | some vs =>
      have hargsD : args.mapM (FullBeam.Src.read (drainState s pending w').frame.regs) = some vs := hargs
      rw [hargs] at hstuck; rw [hargsD]; dsimp only at hstuck ⊢
      exact hcallStuck m f vs mode hstuck
  | callFun funArg args mode =>
    dsimp only [FullBeam.exec] at hstuck ⊢
    cases hf : funArg.read s.frame.regs with
    | none =>
      have hfD : funArg.read (drainState s pending w').frame.regs = none := hf
      rw [hfD]
    | some fn =>
      cases hargs : args.mapM (FullBeam.Src.read s.frame.regs) with
      | none =>
        have hfD : funArg.read (drainState s pending w').frame.regs = some fn := hf
        have hargsD : args.mapM (FullBeam.Src.read (drainState s pending w').frame.regs) = none := hargs
        rw [hfD, hargsD]
      | some vs =>
        have hfD : funArg.read (drainState s pending w').frame.regs = some fn := hf
        have hargsD : args.mapM (FullBeam.Src.read (drainState s pending w').frame.regs) = some vs := hargs
        rw [hf, hargs] at hstuck; rw [hfD, hargsD]; dsimp only at hstuck ⊢
        exact hfunStuck fn vs mode hstuck
  | apply modArg funArg args mode =>
    dsimp only [FullBeam.exec] at hstuck ⊢
    cases hm : modArg.read s.frame.regs with
    | none =>
      have hmD : modArg.read (drainState s pending w').frame.regs = none := hm
      rw [hmD]
    | some mv =>
      cases hf : funArg.read s.frame.regs with
      | none =>
        have hmD : modArg.read (drainState s pending w').frame.regs = some mv := hm
        have hfD : funArg.read (drainState s pending w').frame.regs = none := hf
        rw [hmD, hfD]
      | some fv =>
        cases hargs : args.mapM (FullBeam.Src.read s.frame.regs) with
        | none =>
          have hmD : modArg.read (drainState s pending w').frame.regs = some mv := hm
          have hfD : funArg.read (drainState s pending w').frame.regs = some fv := hf
          have hargsD : args.mapM (FullBeam.Src.read (drainState s pending w').frame.regs) = none := hargs
          rw [hmD, hfD, hargsD]
        | some vs =>
          have hmD : modArg.read (drainState s pending w').frame.regs = some mv := hm
          have hfD : funArg.read (drainState s pending w').frame.regs = some fv := hf
          have hargsD : args.mapM (FullBeam.Src.read (drainState s pending w').frame.regs) = some vs := hargs
          rw [hm, hf, hargs] at hstuck; rw [hmD, hfD, hargsD]; dsimp only at hstuck ⊢
          exact happlyStuck mv fv vs mode hstuck
  | waitTimeout _ _ | wait _ | nifStart _ _ _ => exact hnw.elim
  | redsCheck _ => simp [FullBeam.exec] at hstuck
  | ret arg =>
    dsimp only [FullBeam.exec] at hstuck ⊢
    cases ha : arg.read s.frame.regs with
    | none =>
      have haD : arg.read (drainState s pending w').frame.regs = none := ha
      rw [haD]
    | some val =>
      have haD : arg.read (drainState s pending w').frame.regs = some val := ha
      rw [ha] at hstuck; rw [haD]; dsimp only at hstuck ⊢
      exact returnValues_stuck_drain (pending := pending) (w' := w') hstuck

private theorem raise_done_drain
    {s : FullMachine.State World} {exc : Exception}
    {ev : Trace} {final : Final}
    {pending : List (Bool × FullVal)} {w' : World}
    (h : s.raise exc = .done ev final) :
    (drainState s pending w').raise exc = .done ev final := by
  simp only [FullMachine.State.raise] at h ⊢
  exact unwind_done_drain (pending := pending) (w' := w') h

private theorem raise_stuck_drain
    {s : FullMachine.State World} {exc : Exception}
    {pending : List (Bool × FullVal)} {w' : World}
    (h : s.raise exc = .stuck) :
    (drainState s pending w').raise exc = .stuck := by
  simp only [FullMachine.State.raise] at h ⊢
  exact unwind_stuck_drain (pending := pending) (w' := w') h

private theorem prepend_done_drain
    {tr : Trace} {x y : TracedStep (FullMachine.State World)}
    {ev : Trace} {final : Final}
    (h : ∀ {ev' fin'}, x = .done ev' fin' → y = .done ev' fin')
    (hx : x.prepend tr = .done ev final) :
    y.prepend tr = .done ev final := by
  cases x with
  | next _ _ => simp [TracedStep.prepend] at hx
  | blocked _ _ => simp [TracedStep.prepend] at hx
  | stuck => simp [TracedStep.prepend] at hx
  | done ev' fin' =>
    simp only [TracedStep.prepend, TracedStep.done.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    exact congrArg (TracedStep.prepend tr) (h rfl)

private theorem prepend_stuck_drain
    {tr : Trace} {x y : TracedStep (FullMachine.State World)}
    (h : x = .stuck → y = .stuck)
    (hx : x.prepend tr = .stuck) :
    y.prepend tr = .stuck := by
  cases x with
  | next _ _ => simp [TracedStep.prepend] at hx
  | blocked _ _ => simp [TracedStep.prepend] at hx
  | done _ _ => simp [TracedStep.prepend] at hx
  | stuck => exact congrArg (TracedStep.prepend tr) (h rfl)

/-- `FullMachine.apply` returning `.done` is preserved identically under `drainState`
whenever any resolved `.builtin` `callBif` commutes with `drainProc`. -/
theorem apply_done_drain_of_bif
    {runtime : Runtime World} {exports : FullMachine.Exports} {funs : FullMachine.FunEntries}
    {s : FullMachine.State World} {modVal funVal : FullVal}
    {args : List FullVal} {mode : FullMachine.CallMode} {ev : Trace} {final : Final}
    {pending : List (Bool × FullVal)} {w' : World}
    (hbif : ∀ (s1 : FullMachine.State World) (m f : Nat) (xs : List FullVal)
      (out : Spec.BifOutcome) (proc : Process World) (tr : Trace),
      s1.currentModule = s.currentModule →
      s1.process.pid = s.process.pid →
      s1.process.world = s.process.world →
      s1.process.mailbox = s.process.mailbox →
      exports m f xs.length = .builtin →
      runtime.callBif s1.process s1.currentModule m f xs = (out, proc, tr) →
      runtime.callBif (drainState s1 pending w').process s1.currentModule m f xs =
        (out, { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending }, tr))
    (hdone : FullMachine.apply runtime exports funs s modVal funVal args mode = .done ev final) :
    FullMachine.apply runtime exports funs (drainState s pending w')
      modVal funVal args mode = .done ev final := by
  have hcd1 : ((drainState s pending w').charge runtime 1).1 = (s.charge runtime 1).1 := rfl
  have hcd2 : ((drainState s pending w').charge runtime 1).2 =
      drainState (s.charge runtime 1).2 pending w' := by
    simp [FullMachine.State.charge, drainState, drainProc]
  unfold FullMachine.apply at hdone ⊢
  dsimp only at hdone ⊢
  rw [hcd1, hcd2]
  refine prepend_done_drain (fun h => ?_) hdone
  cases modVal <;> cases funVal <;> dsimp only at h ⊢
  all_goals first
    | exact raise_done_drain h
    | exact prepend_done_drain (fun hi =>
        invokeExport_done_drain_of_bif
          (fun s1 m f xs out proc tr hmod hpid hworld hmb hexp hc =>
            hbif s1 m f xs out proc tr
              (hmod.trans (by simp [FullMachine.State.charge]))
              (hpid.trans (by simp [FullMachine.State.charge]))
              (hworld.trans (by simp [FullMachine.State.charge]))
              (hmb.trans (by simp [FullMachine.State.charge]))
              hexp hc) hi) h

/-- `FullMachine.apply` returning `.stuck` is preserved identically under `drainState`
whenever any resolved `.builtin` `callBif` commutes with `drainProc`. -/
theorem apply_stuck_drain_of_bif
    {runtime : Runtime World} {exports : FullMachine.Exports} {funs : FullMachine.FunEntries}
    {s : FullMachine.State World} {modVal funVal : FullVal}
    {args : List FullVal} {mode : FullMachine.CallMode}
    {pending : List (Bool × FullVal)} {w' : World}
    (hbif : ∀ (s1 : FullMachine.State World) (m f : Nat) (xs : List FullVal)
      (out : Spec.BifOutcome) (proc : Process World) (tr : Trace),
      s1.currentModule = s.currentModule →
      s1.process.pid = s.process.pid →
      s1.process.world = s.process.world →
      s1.process.mailbox = s.process.mailbox →
      exports m f xs.length = .builtin →
      runtime.callBif s1.process s1.currentModule m f xs = (out, proc, tr) →
      runtime.callBif (drainState s1 pending w').process s1.currentModule m f xs =
        (out, { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending }, tr))
    (hstuck : FullMachine.apply runtime exports funs s modVal funVal args mode = .stuck) :
    FullMachine.apply runtime exports funs (drainState s pending w')
      modVal funVal args mode = .stuck := by
  have hcd1 : ((drainState s pending w').charge runtime 1).1 = (s.charge runtime 1).1 := rfl
  have hcd2 : ((drainState s pending w').charge runtime 1).2 =
      drainState (s.charge runtime 1).2 pending w' := by
    simp [FullMachine.State.charge, drainState, drainProc]
  unfold FullMachine.apply at hstuck ⊢
  dsimp only at hstuck ⊢
  rw [hcd1, hcd2]
  refine prepend_stuck_drain (fun h => ?_) hstuck
  cases modVal <;> cases funVal <;> dsimp only at h ⊢
  all_goals first
    | exact raise_stuck_drain h
    | exact prepend_stuck_drain (fun hi =>
        invokeExport_stuck_drain_of_bif
          (fun s1 m f xs out proc tr hmod hpid hworld hmb hexp hc =>
            hbif s1 m f xs out proc tr
              (hmod.trans (by simp [FullMachine.State.charge]))
              (hpid.trans (by simp [FullMachine.State.charge]))
              (hworld.trans (by simp [FullMachine.State.charge]))
              (hmb.trans (by simp [FullMachine.State.charge]))
              hexp hc) hi) h

/-- `FullMachine.callFun` returning `.done` is preserved identically under `drainState`
whenever any resolved `.builtin` `callBif` commutes with `drainProc`. -/
theorem callFun_done_drain_of_bif
    {runtime : Runtime World} {exports : FullMachine.Exports} {funs : FullMachine.FunEntries}
    {s : FullMachine.State World} {funVal : FullVal}
    {args : List FullVal} {mode : FullMachine.CallMode} {ev : Trace} {final : Final}
    {pending : List (Bool × FullVal)} {w' : World}
    (hbif : ∀ (s1 : FullMachine.State World) (m f : Nat) (xs : List FullVal)
      (out : Spec.BifOutcome) (proc : Process World) (tr : Trace),
      s1.currentModule = s.currentModule →
      s1.process.pid = s.process.pid →
      s1.process.world = s.process.world →
      s1.process.mailbox = s.process.mailbox →
      exports m f xs.length = .builtin →
      runtime.callBif s1.process s1.currentModule m f xs = (out, proc, tr) →
      runtime.callBif (drainState s1 pending w').process s1.currentModule m f xs =
        (out, { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending }, tr))
    (hdone : FullMachine.callFun runtime exports funs s funVal args mode = .done ev final) :
    FullMachine.callFun runtime exports funs (drainState s pending w')
      funVal args mode = .done ev final := by
  have hcd1 : ((drainState s pending w').charge runtime 1).1 = (s.charge runtime 1).1 := rfl
  have hcd2 : ((drainState s pending w').charge runtime 1).2 =
      drainState (s.charge runtime 1).2 pending w' := by
    simp [FullMachine.State.charge, drainState, drainProc]
  unfold FullMachine.callFun at hdone ⊢
  dsimp only at hdone ⊢
  rw [hcd1, hcd2]
  refine prepend_done_drain (fun h => ?_) hdone
  cases funVal with
  | fn target captures =>
    dsimp only at h ⊢
    refine prepend_done_drain (fun ht => ?_) h
    cases target with
    | «local» modAtom index arity =>
      dsimp only at ht ⊢
      by_cases har : args.length ≠ arity
      · rw [ite_eq_left har] at ht ⊢; exact raise_done_drain ht
      · rw [ite_eq_right har] at ht ⊢
        cases hfe : funs modAtom index with
        | none => simp only [hfe] at ht ⊢; exact raise_done_drain ht
        | some entry =>
          by_cases hsig : entry.signature = ⟨arity, captures.length⟩
          · simp only [hfe, hsig, ↓reduceIte, FullMachine.enterCall] at ht; cases ht
          · simp only [hfe, hsig, ↓reduceIte] at ht ⊢; exact raise_done_drain ht
    | exported modAtom funAtom arity =>
      dsimp only at ht ⊢
      by_cases har : args.length = arity
      · simp only [har, ↓reduceIte] at ht ⊢
        exact invokeExport_done_drain_of_bif
          (fun s1 m f xs out proc tr hmod hpid hworld hmb hexp hc =>
            hbif s1 m f xs out proc tr
              (hmod.trans (by simp [FullMachine.State.charge]))
              (hpid.trans (by simp [FullMachine.State.charge]))
              (hworld.trans (by simp [FullMachine.State.charge]))
              (hmb.trans (by simp [FullMachine.State.charge]))
              hexp hc) ht
      · simp only [har, ↓reduceIte] at ht ⊢; exact raise_done_drain ht
    | legacy _ => dsimp only at ht ⊢; exact raise_done_drain ht
  | _ => exact raise_done_drain h

/-- `FullMachine.callFun` returning `.stuck` is preserved identically under `drainState`
whenever any resolved `.builtin` `callBif` commutes with `drainProc`. -/
theorem callFun_stuck_drain_of_bif
    {runtime : Runtime World} {exports : FullMachine.Exports} {funs : FullMachine.FunEntries}
    {s : FullMachine.State World} {funVal : FullVal}
    {args : List FullVal} {mode : FullMachine.CallMode}
    {pending : List (Bool × FullVal)} {w' : World}
    (hbif : ∀ (s1 : FullMachine.State World) (m f : Nat) (xs : List FullVal)
      (out : Spec.BifOutcome) (proc : Process World) (tr : Trace),
      s1.currentModule = s.currentModule →
      s1.process.pid = s.process.pid →
      s1.process.world = s.process.world →
      s1.process.mailbox = s.process.mailbox →
      exports m f xs.length = .builtin →
      runtime.callBif s1.process s1.currentModule m f xs = (out, proc, tr) →
      runtime.callBif (drainState s1 pending w').process s1.currentModule m f xs =
        (out, { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending }, tr))
    (hstuck : FullMachine.callFun runtime exports funs s funVal args mode = .stuck) :
    FullMachine.callFun runtime exports funs (drainState s pending w')
      funVal args mode = .stuck := by
  have hcd1 : ((drainState s pending w').charge runtime 1).1 = (s.charge runtime 1).1 := rfl
  have hcd2 : ((drainState s pending w').charge runtime 1).2 =
      drainState (s.charge runtime 1).2 pending w' := by
    simp [FullMachine.State.charge, drainState, drainProc]
  unfold FullMachine.callFun at hstuck ⊢
  dsimp only at hstuck ⊢
  rw [hcd1, hcd2]
  refine prepend_stuck_drain (fun h => ?_) hstuck
  cases funVal with
  | fn target captures =>
    dsimp only at h ⊢
    refine prepend_stuck_drain (fun ht => ?_) h
    cases target with
    | «local» modAtom index arity =>
      dsimp only at ht ⊢
      by_cases har : args.length ≠ arity
      · rw [ite_eq_left har] at ht ⊢; exact raise_stuck_drain ht
      · rw [ite_eq_right har] at ht ⊢
        cases hfe : funs modAtom index with
        | none => simp only [hfe] at ht ⊢; exact raise_stuck_drain ht
        | some entry =>
          by_cases hsig : entry.signature = ⟨arity, captures.length⟩
          · simp only [hfe, hsig, ↓reduceIte, FullMachine.enterCall] at ht; cases ht
          · simp only [hfe, hsig, ↓reduceIte] at ht ⊢; exact raise_stuck_drain ht
    | exported modAtom funAtom arity =>
      dsimp only at ht ⊢
      by_cases har : args.length = arity
      · simp only [har, ↓reduceIte] at ht ⊢
        exact invokeExport_stuck_drain_of_bif
          (fun s1 m f xs out proc tr hmod hpid hworld hmb hexp hc =>
            hbif s1 m f xs out proc tr
              (hmod.trans (by simp [FullMachine.State.charge]))
              (hpid.trans (by simp [FullMachine.State.charge]))
              (hworld.trans (by simp [FullMachine.State.charge]))
              (hmb.trans (by simp [FullMachine.State.charge]))
              hexp hc) ht
      · simp only [har, ↓reduceIte] at ht ⊢; exact raise_stuck_drain ht
    | legacy _ => dsimp only at ht ⊢; exact raise_stuck_drain ht
  | _ => exact raise_stuck_drain h

/-- **`LiftGuard.sourceStep` returning `.done` is preserved identically under `drainState`**
across both `.reference` and `.extended` programs (all non-wait/non-NIF instructions). -/
theorem liftGuard_sourceStep_done_drain
    {runtime : Runtime World} {p : LiftGuard.SourceProgram}
    {s : FullMachine.State World} {ev : Trace} {final : Final}
    {pending : List (Bool × FullVal)} {w' : World}
    (hstep : match p with
      | .reference code =>
        ∃ ins, (code.code s.currentModule)[s.frame.point.pc]? = some ins ∧
          (match ins with | .waitTimeout _ _ | .wait _ | .nifStart _ _ _ => False | _ => True) ∧
          (match ins with
            | .exec op _ _ _ => ∀ vs,
              match op.eval runtime s.currentModule s.process vs with
              | .values defs proc tr =>
                op.eval runtime s.currentModule (drainState s pending w').process vs =
                  .values defs (drainProc proc pending w') tr
              | .failed exc proc tr =>
                op.eval runtime s.currentModule (drainState s pending w').process vs =
                  .failed exc (drainProc proc pending w') tr
              | .malformed =>
                op.eval runtime s.currentModule (drainState s pending w').process vs = .malformed
            | _ => True) ∧
          (∀ (s1 : FullMachine.State World) (m f : Nat) (xs : List FullVal)
            (out : Spec.BifOutcome) (proc : Process World) (tr : Trace),
            s1.currentModule = s.currentModule →
            s1.process.pid = s.process.pid →
            s1.process.world = s.process.world →
            s1.process.mailbox = s.process.mailbox →
            code.exports m f xs.length = .builtin →
            runtime.callBif s1.process s1.currentModule m f xs = (out, proc, tr) →
            runtime.callBif (drainState s1 pending w').process s1.currentModule m f xs =
              (out, { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending }, tr))
      | .extended tables code =>
        ∃ si, (code s.currentModule)[s.frame.point.pc]? = some si ∧
          (match si with
            | .reference ins =>
              (match ins with | .waitTimeout _ _ | .wait _ | .nifStart _ _ _ => False | _ => True) ∧
              (match ins with
                | .exec op _ _ _ => ∀ vs,
                  match op.eval runtime s.currentModule s.process vs with
                  | .values defs proc tr =>
                    op.eval runtime s.currentModule (drainState s pending w').process vs =
                      .values defs (drainProc proc pending w') tr
                  | .failed exc proc tr =>
                    op.eval runtime s.currentModule (drainState s pending w').process vs =
                      .failed exc (drainProc proc pending w') tr
                  | .malformed =>
                    op.eval runtime s.currentModule (drainState s pending w').process vs = .malformed
                | _ => True)
            | _ => True) ∧
          (∀ (s1 : FullMachine.State World) (m f : Nat) (xs : List FullVal)
            (out : Spec.BifOutcome) (proc : Process World) (tr : Trace),
            s1.currentModule = s.currentModule →
            s1.process.pid = s.process.pid →
            s1.process.world = s.process.world →
            s1.process.mailbox = s.process.mailbox →
            tables.exports m f xs.length = .builtin →
            runtime.callBif s1.process s1.currentModule m f xs = (out, proc, tr) →
            runtime.callBif (drainState s1 pending w').process s1.currentModule m f xs =
              (out, { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending }, tr)))
    (hdone : LiftGuard.sourceStep runtime p s = .done ev final) :
    LiftGuard.sourceStep runtime p (drainState s pending w') = .done ev final := by
  cases p with
  | reference code =>
    obtain ⟨ins, hfetch, hnw, heval, hbif⟩ := hstep
    dsimp only [LiftGuard.sourceStep, FullBeam.step] at hdone ⊢
    rw [hfetch] at hdone
    rw [show (drainState s pending w').currentModule = s.currentModule from rfl,
        show (drainState s pending w').frame.point.pc = s.frame.point.pc from rfl, hfetch]
    exact fullBeam_exec_done_drain hnw (by cases ins <;> first | exact heval | trivial)
      (fun m f xs mode hd => callExt_done_drain_of_bif hbif hd)
      (fun fn xs mode hd => callFun_done_drain_of_bif hbif hd)
      (fun m f xs mode hd => apply_done_drain_of_bif hbif hd)
      hdone
  | extended tables code =>
    obtain ⟨si, hfetch, hsi, hbif⟩ := hstep
    dsimp only [LiftGuard.sourceStep] at hdone ⊢
    rw [hfetch] at hdone
    rw [show (drainState s pending w').currentModule = s.currentModule from rfl,
        show (drainState s pending w').frame.point.pc = s.frame.point.pc from rfl, hfetch]
    cases si with
    | reference ins =>
      exact fullBeam_exec_done_drain hsi.1 (by cases ins <;> first | exact hsi.2 | trivial)
        (fun m f xs mode hd => callExt_done_drain_of_bif hbif hd)
        (fun fn xs mode hd => callFun_done_drain_of_bif hbif hd)
        (fun m f xs mode hd => apply_done_drain_of_bif hbif hd)
        hdone
    | guard g =>
      dsimp only [LiftGuard.SourceGuard.step] at hdone
      cases hs : g.subject.read s.frame.regs with
      | none => simp [hs] at hdone
      | some v =>
        simp only [hs] at hdone
        split at hdone
        · split at hdone
          · cases hdone
          · unfold FullMachine.jump at hdone; split at hdone <;> cases hdone
        · cases hdone
    | data d =>
      dsimp only [LiftGuard.SourceData.step] at hdone
      split at hdone <;> cases hdone
    | select sel =>
      dsimp only [LiftGuard.SourceSelect.step] at hdone
      cases h1 : sel.operand.read s.frame.regs with
      | none => rw [h1] at hdone; cases hdone
      | some val =>
        cases h2 : sel.readCases s.frame.regs with
        | none => rw [h1, h2] at hdone; cases hdone
        | some cs =>
          rw [h1, h2] at hdone; dsimp only at hdone
          unfold FullMachine.jump at hdone
          by_cases hle : LiftSsaExt.selectDestination sel.kind val cs sel.fallback ≤ s.frame.point.pc <;>
            simp [hle] at hdone
    | raise r =>
      dsimp only [LiftGuard.SourceRaise.step] at hdone ⊢
      cases hr : r.reason s.frame.regs with
      | none => simp [hr] at hdone
      | some reason =>
        have hrD : r.reason (drainState s pending w').frame.regs = some reason := hr
        rw [hr] at hdone; rw [hrD]; dsimp only at hdone ⊢
        exact unwind_done_drain (pending := pending) (w' := w') hdone
    | tailClosure fn args =>
      exact fullBeam_exec_done_drain trivial trivial
        (fun m f xs mode hd => callExt_done_drain_of_bif hbif hd)
        (fun fn' xs mode hd => callFun_done_drain_of_bif hbif hd)
        (fun m f xs mode hd => apply_done_drain_of_bif hbif hd)
        hdone
    | trim _ => dsimp only [LiftGuard.SourceTrim.step] at hdone; cases hdone
    | missingClosure => cases hdone

/-- **`LiftGuard.sourceStep` returning `.stuck` is preserved identically under `drainState`**
across both `.reference` and `.extended` programs (all non-wait/non-NIF instructions). -/
theorem liftGuard_sourceStep_stuck_drain
    {runtime : Runtime World} {p : LiftGuard.SourceProgram}
    {s : FullMachine.State World}
    {pending : List (Bool × FullVal)} {w' : World}
    (hstep : match p with
      | .reference code =>
        ∃ ins, (code.code s.currentModule)[s.frame.point.pc]? = some ins ∧
          (match ins with | .waitTimeout _ _ | .wait _ | .nifStart _ _ _ => False | _ => True) ∧
          (match ins with
            | .exec op _ _ _ => ∀ vs,
              match op.eval runtime s.currentModule s.process vs with
              | .values defs proc tr =>
                op.eval runtime s.currentModule (drainState s pending w').process vs =
                  .values defs (drainProc proc pending w') tr
              | .failed exc proc tr =>
                op.eval runtime s.currentModule (drainState s pending w').process vs =
                  .failed exc (drainProc proc pending w') tr
              | .malformed =>
                op.eval runtime s.currentModule (drainState s pending w').process vs = .malformed
            | _ => True) ∧
          (∀ (s1 : FullMachine.State World) (m f : Nat) (xs : List FullVal)
            (out : Spec.BifOutcome) (proc : Process World) (tr : Trace),
            s1.currentModule = s.currentModule →
            s1.process.pid = s.process.pid →
            s1.process.world = s.process.world →
            s1.process.mailbox = s.process.mailbox →
            code.exports m f xs.length = .builtin →
            runtime.callBif s1.process s1.currentModule m f xs = (out, proc, tr) →
            runtime.callBif (drainState s1 pending w').process s1.currentModule m f xs =
              (out, { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending }, tr))
      | .extended tables code =>
        ∃ si, (code s.currentModule)[s.frame.point.pc]? = some si ∧
          (match si with
            | .reference ins =>
              (match ins with | .waitTimeout _ _ | .wait _ | .nifStart _ _ _ => False | _ => True) ∧
              (match ins with
                | .exec op _ _ _ => ∀ vs,
                  match op.eval runtime s.currentModule s.process vs with
                  | .values defs proc tr =>
                    op.eval runtime s.currentModule (drainState s pending w').process vs =
                      .values defs (drainProc proc pending w') tr
                  | .failed exc proc tr =>
                    op.eval runtime s.currentModule (drainState s pending w').process vs =
                      .failed exc (drainProc proc pending w') tr
                  | .malformed =>
                    op.eval runtime s.currentModule (drainState s pending w').process vs = .malformed
                | _ => True)
            | _ => True) ∧
          (∀ (s1 : FullMachine.State World) (m f : Nat) (xs : List FullVal)
            (out : Spec.BifOutcome) (proc : Process World) (tr : Trace),
            s1.currentModule = s.currentModule →
            s1.process.pid = s.process.pid →
            s1.process.world = s.process.world →
            s1.process.mailbox = s.process.mailbox →
            tables.exports m f xs.length = .builtin →
            runtime.callBif s1.process s1.currentModule m f xs = (out, proc, tr) →
            runtime.callBif (drainState s1 pending w').process s1.currentModule m f xs =
              (out, { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending }, tr)))
    (hstuck : LiftGuard.sourceStep runtime p s = .stuck) :
    LiftGuard.sourceStep runtime p (drainState s pending w') = .stuck := by
  cases p with
  | reference code =>
    obtain ⟨ins, hfetch, hnw, heval, hbif⟩ := hstep
    dsimp only [LiftGuard.sourceStep, FullBeam.step] at hstuck ⊢
    rw [hfetch] at hstuck
    rw [show (drainState s pending w').currentModule = s.currentModule from rfl,
        show (drainState s pending w').frame.point.pc = s.frame.point.pc from rfl, hfetch]
    exact fullBeam_exec_stuck_drain hnw (by cases ins <;> first | exact heval | trivial)
      (fun m f xs mode hs => callExt_stuck_drain_of_bif hbif hs)
      (fun fn xs mode hs => callFun_stuck_drain_of_bif hbif hs)
      (fun m f xs mode hs => apply_stuck_drain_of_bif hbif hs)
      hstuck
  | extended tables code =>
    obtain ⟨si, hfetch, hsi, hbif⟩ := hstep
    dsimp only [LiftGuard.sourceStep] at hstuck ⊢
    rw [hfetch] at hstuck
    rw [show (drainState s pending w').currentModule = s.currentModule from rfl,
        show (drainState s pending w').frame.point.pc = s.frame.point.pc from rfl, hfetch]
    cases si with
    | reference ins =>
      exact fullBeam_exec_stuck_drain hsi.1 (by cases ins <;> first | exact hsi.2 | trivial)
        (fun m f xs mode hs => callExt_stuck_drain_of_bif hbif hs)
        (fun fn xs mode hs => callFun_stuck_drain_of_bif hbif hs)
        (fun m f xs mode hs => apply_stuck_drain_of_bif hbif hs)
        hstuck
    | guard g =>
      dsimp only [LiftGuard.SourceGuard.step] at hstuck ⊢
      rw [show (drainState s pending w').frame.regs = s.frame.regs from rfl]
      cases hs : g.subject.read s.frame.regs with
      | none => rfl
      | some v =>
        simp only [hs] at hstuck ⊢
        split at hstuck
        · split at hstuck
          · cases hstuck
          · unfold FullMachine.jump at hstuck; split at hstuck <;> cases hstuck
        · simp_all
    | data d =>
      dsimp only [LiftGuard.SourceData.step] at hstuck ⊢
      rw [show (drainState s pending w').frame.regs = s.frame.regs from rfl]
      split at hstuck <;> simp_all
    | select sel =>
      dsimp only [LiftGuard.SourceSelect.step] at hstuck ⊢
      rw [show (drainState s pending w').frame.regs = s.frame.regs from rfl]
      cases h1 : sel.operand.read s.frame.regs with
      | none => rfl
      | some val =>
        cases h2 : sel.readCases s.frame.regs with
        | none => rfl
        | some cs =>
          rw [h1, h2] at hstuck; dsimp only at hstuck ⊢
          unfold FullMachine.jump at hstuck
          by_cases hle : LiftSsaExt.selectDestination sel.kind val cs sel.fallback ≤ s.frame.point.pc <;>
            simp [hle] at hstuck
    | raise r =>
      dsimp only [LiftGuard.SourceRaise.step] at hstuck ⊢
      rw [show (drainState s pending w').frame.regs = s.frame.regs from rfl]
      cases hr : r.reason s.frame.regs with
      | none => rfl
      | some reason =>
        rw [hr] at hstuck; dsimp only at hstuck ⊢
        exact unwind_stuck_drain (pending := pending) (w' := w') hstuck
    | tailClosure fn args =>
      exact fullBeam_exec_stuck_drain trivial trivial
        (fun m f xs mode hs => callExt_stuck_drain_of_bif hbif hs)
        (fun fn' xs mode hs => callFun_stuck_drain_of_bif hbif hs)
        (fun m f xs mode hs => apply_stuck_drain_of_bif hbif hs)
        hstuck
    | trim _ => dsimp only [LiftGuard.SourceTrim.step] at hstuck; cases hstuck
    | missingClosure => rfl

/-- Helper: `Program.finishTailCall` is the identity on `.done`. -/
private theorem finishTailCall_eq_done {p : LiftSsaExt.Program} {s : FullMachine.State World}
    {returns : Bool} {res : TracedStep (FullMachine.State World)} {ev : Trace} {final : Final} :
    p.finishTailCall s returns res = .done ev final ↔ res = .done ev final := by
  cases res <;> simp [LiftSsaExt.Program.finishTailCall]
  cases returns <;> cases s.stack <;> simp
  split <;> simp

/-- Helper: `Program.finishTailCall` is the identity on `.stuck`. -/
private theorem finishTailCall_eq_stuck {p : LiftSsaExt.Program} {s : FullMachine.State World}
    {returns : Bool} {res : TracedStep (FullMachine.State World)} :
    p.finishTailCall s returns res = .stuck ↔ res = .stuck := by
  cases res <;> simp [LiftSsaExt.Program.finishTailCall]
  cases returns <;> cases s.stack <;> simp
  split <;> simp

/-- **`LiftSsaExt.step` returning `.done` is preserved identically under `drainState`**
across both `.reference` and `.extended` programs (all non-wait, non-ext blocks). -/
theorem liftSsaExt_step_done_drain
    {runtime : Runtime World} {p : LiftSsaExt.Program}
    {s : FullMachine.State World} {ev : Trace} {final : Final}
    {pending : List (Bool × FullVal)} {w' : World}
    (hstep : match p with
      | .reference code =>
        ∃ blk, (code.blocks s.currentModule)[s.frame.point.pc]? = some blk ∧
          (match blk with
            | .prim pb => ∀ args,
              match pb.op.eval runtime s.currentModule s.process args with
              | .values defs proc tr =>
                pb.op.eval runtime s.currentModule (drainState s pending w').process args =
                  .values defs (drainProc proc pending w') tr
              | .failed exc proc tr =>
                pb.op.eval runtime s.currentModule (drainState s pending w').process args =
                  .failed exc (drainProc proc pending w') tr
              | .malformed =>
                pb.op.eval runtime s.currentModule (drainState s pending w').process args = .malformed
            | .control (.recvWait _ _) | .control (.recvWaitForever _) => False
            | .control _ => True
            | .ext _ => False) ∧
          (∀ (s1 : FullMachine.State World) (m f : Nat) (xs : List FullVal)
            (out : Spec.BifOutcome) (proc : Process World) (tr : Trace),
            s1.currentModule = s.currentModule →
            s1.process.pid = s.process.pid →
            s1.process.world = s.process.world →
            s1.process.mailbox = s.process.mailbox →
            code.exports m f xs.length = .builtin →
            runtime.callBif s1.process s1.currentModule m f xs = (out, proc, tr) →
            runtime.callBif (drainState s1 pending w').process s1.currentModule m f xs =
              (out, { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending }, tr))
      | .extended tables blocks =>
        ∃ blk, (blocks s.currentModule)[s.frame.point.pc]? = some blk ∧
          (match blk with
            | .reference (.prim pb) => ∀ args,
              match pb.op.eval runtime s.currentModule s.process args with
              | .values defs proc tr =>
                pb.op.eval runtime s.currentModule (drainState s pending w').process args =
                  .values defs (drainProc proc pending w') tr
              | .failed exc proc tr =>
                pb.op.eval runtime s.currentModule (drainState s pending w').process args =
                  .failed exc (drainProc proc pending w') tr
              | .malformed =>
                pb.op.eval runtime s.currentModule (drainState s pending w').process args = .malformed
            | .reference (.control (.recvWait _ _)) | .reference (.control (.recvWaitForever _)) => False
            | .reference (.control _) => True
            | .reference (.ext _) => False
            | .primitive op _ _ _ | .caughtPrimitive op _ _ _ => ∀ args,
              match op.eval runtime s.currentModule s.process args with
              | .values defs proc tr =>
                op.eval runtime s.currentModule (drainState s pending w').process args =
                  .values defs (drainProc proc pending w') tr
              | .failed exc proc tr =>
                op.eval runtime s.currentModule (drainState s pending w').process args =
                  .failed exc (drainProc proc pending w') tr
              | .malformed =>
                op.eval runtime s.currentModule (drainState s pending w').process args = .malformed
            | .caughtCall (.recvWait _ _) _ | .caughtCall (.recvWaitForever _) _ => False
            | .caughtCall _ _ => True
            | .select _ _ _ _ => True
            | .landing _ _ => True
            | .recvPeek _ _ | .recvWait _ _ | .recvWaitForever => False) ∧
          (∀ (s1 : FullMachine.State World) (m f : Nat) (xs : List FullVal)
            (out : Spec.BifOutcome) (proc : Process World) (tr : Trace),
            s1.currentModule = s.currentModule →
            s1.process.pid = s.process.pid →
            s1.process.world = s.process.world →
            s1.process.mailbox = s.process.mailbox →
            tables.exports m f xs.length = .builtin →
            runtime.callBif s1.process s1.currentModule m f xs = (out, proc, tr) →
            runtime.callBif (drainState s1 pending w').process s1.currentModule m f xs =
              (out, { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending }, tr)))
    (hdone : LiftSsaExt.step runtime p s = .done ev final) :
    LiftSsaExt.step runtime p (drainState s pending w') = .done ev final := by
  cases p with
  | reference code =>
    obtain ⟨blk, hfetch, hblk, hbif⟩ := hstep
    exact fullSsa_step_done_drain hfetch
      (by cases blk with
        | prim _ => exact hblk
        | control term => cases term <;> first | exact hblk | trivial
        | ext _ => exact hblk.elim)
      (fun m f xs mode hd => callExt_done_drain_of_bif hbif hd)
      (fun fn xs mode hd => callFun_done_drain_of_bif hbif hd)
      (fun m f xs mode hd => apply_done_drain_of_bif hbif hd)
      hdone
  | extended tables blocks =>
    obtain ⟨blk, hfetch, hblk, hbif⟩ := hstep
    have hfetchD : (blocks (drainState s pending w').currentModule)[
        (drainState s pending w').frame.point.pc]? = some blk := hfetch
    dsimp only [LiftSsaExt.step] at hdone ⊢
    rw [hfetch] at hdone
    rw [hfetchD]
    dsimp only at hdone ⊢
    cases blk with
    | reference rb =>
      cases rb with
      | prim pb =>
        exact fullSsa_execPrim_done_drain_of_eval hblk hdone
      | ext _ => exact hblk.elim
      | control term =>
        cases term with
        | recvWait _ _ | recvWaitForever _ => exact hblk.elim
        | callImport m f args mode =>
          cases mode <;>
          · dsimp only [LiftSsaExt.exec, LiftSsaExt.Program.tables, FullSsa.exec, FullSsa.execTerm] at hdone ⊢
            try rw [finishTailCall_eq_done] at hdone ⊢
            cases hargs : args.mapM (FullSsa.Operand.read s.frame.regs) with
            | none => rw [hargs] at hdone; cases hdone
            | some vs =>
              have hargsD : args.mapM (FullSsa.Operand.read (drainState s pending w').frame.regs) = some vs := hargs
              rw [hargs] at hdone; rw [hargsD]; dsimp only at hdone ⊢
              exact callExt_done_drain_of_bif hbif hdone
        | callApply m f args mode =>
          cases mode <;>
          · dsimp only [LiftSsaExt.exec, LiftSsaExt.Program.tables, FullSsa.exec, FullSsa.execTerm] at hdone ⊢
            try rw [finishTailCall_eq_done] at hdone ⊢
            cases hm : m.read s.frame.regs with
            | none => rw [hm] at hdone; cases hdone
            | some mv =>
              cases hf : f.read s.frame.regs with
              | none => rw [hm, hf] at hdone; cases hdone
              | some fv =>
                cases hargs : args.mapM (FullSsa.Operand.read s.frame.regs) with
                | none => rw [hm, hf, hargs] at hdone; cases hdone
                | some vs =>
                  have hmD : m.read (drainState s pending w').frame.regs = some mv := hm
                  have hfD : f.read (drainState s pending w').frame.regs = some fv := hf
                  have hargsD : args.mapM (FullSsa.Operand.read (drainState s pending w').frame.regs) = some vs := hargs
                  rw [hm, hf, hargs] at hdone; rw [hmD, hfD, hargsD]; dsimp only at hdone ⊢
                  exact apply_done_drain_of_bif hbif hdone
        | callClosure fn args mode =>
          cases mode <;>
          · dsimp only [LiftSsaExt.exec, LiftSsaExt.Program.tables, FullSsa.exec, FullSsa.execTerm] at hdone ⊢
            try rw [finishTailCall_eq_done] at hdone ⊢
            cases hf : fn.read s.frame.regs with
            | none => rw [hf] at hdone; cases hdone
            | some fv =>
              cases hargs : args.mapM (FullSsa.Operand.read s.frame.regs) with
              | none => rw [hf, hargs] at hdone; cases hdone
              | some vs =>
                have hfD : fn.read (drainState s pending w').frame.regs = some fv := hf
                have hargsD : args.mapM (FullSsa.Operand.read (drainState s pending w').frame.regs) = some vs := hargs
                rw [hf, hargs] at hdone; rw [hfD, hargsD]; dsimp only at hdone ⊢
                exact callFun_done_drain_of_bif hbif hdone
        | ret arg =>
          dsimp only [LiftSsaExt.exec, LiftSsaExt.Program.tables, FullSsa.exec, FullSsa.execTerm] at hdone ⊢
          rw [liftSsaExt_returnInput_drain]
          cases ha : arg.read ((LiftSsaExt.Program.extended tables blocks).returnInput s).frame.regs with
          | none => rw [ha] at hdone; cases hdone
          | some val =>
            have haD : arg.read (drainState ((LiftSsaExt.Program.extended tables blocks).returnInput s) pending w').frame.regs = some val := ha
            rw [ha] at hdone; rw [haD]; dsimp only at hdone ⊢
            exact returnValues_done_drain (pending := pending) (w' := w') hdone
        | retMany args =>
          dsimp only [LiftSsaExt.exec, LiftSsaExt.Program.tables, FullSsa.exec, FullSsa.execTerm] at hdone ⊢
          rw [liftSsaExt_returnInput_drain]
          cases ha : args.mapM (FullSsa.Operand.read ((LiftSsaExt.Program.extended tables blocks).returnInput s).frame.regs) with
          | none => rw [ha] at hdone; cases hdone
          | some vs =>
            have haD : args.mapM (FullSsa.Operand.read (drainState ((LiftSsaExt.Program.extended tables blocks).returnInput s) pending w').frame.regs) = some vs := ha
            rw [ha] at hdone; rw [haD]; dsimp only at hdone ⊢
            exact returnValues_done_drain (pending := pending) (w' := w') hdone
        | _ =>
          dsimp only [LiftSsaExt.exec, LiftSsaExt.Program.tables, FullSsa.exec] at hdone ⊢
          exact fullSsa_execTerm_done_drain trivial
            (fun m f xs mode hd => callExt_done_drain_of_bif hbif hd)
            (fun fn xs mode hd => callFun_done_drain_of_bif hbif hd)
            (fun m f xs mode hd => apply_done_drain_of_bif hbif hd)
            hdone
    | primitive op args writes failure =>
      rw [LiftSsaExt.exec_primitive_eq] at hdone ⊢
      cases hargs : args.mapM (FullSsa.Operand.read s.frame.regs) with
      | none => rw [hargs] at hdone; cases hdone
      | some vs =>
        have hargsD : args.mapM (FullSsa.Operand.read (drainState s pending w').frame.regs) = some vs := hargs
        rw [hargs] at hdone; rw [hargsD]; dsimp only at hdone ⊢
        have hev := hblk vs
        cases ho : op.eval runtime s.currentModule s.process vs with
        | malformed => rw [ho] at hdone; cases hdone
        | values defs proc tr =>
          rw [ho] at hdone; dsimp only at hdone
          cases hwr : FullSsa.bindResults s.frame.regs writes defs <;> simp [hwr, TracedStep.prepend] at hdone
        | failed exc proc tr =>
          rw [ho] at hdone hev; dsimp only at hdone ⊢
          rw [show (drainState s pending w').currentModule = s.currentModule from rfl, hev]
          dsimp only
          cases failure with
          | some target =>
            unfold FullMachine.jump at hdone
            by_cases hle : target ≤ s.frame.point.pc <;> simp [hle, TracedStep.prepend] at hdone
          | none =>
            simp only [FullMachine.State.raise] at hdone ⊢
            exact prepend_done_drain (fun hu => unwind_done_drain (pending := pending) (w' := w') hu) hdone
    | caughtPrimitive op args writes handler =>
      rw [LiftSsaExt.exec_caughtPrimitive_eq] at hdone
      cases hargs : args.mapM (FullSsa.Operand.read s.frame.regs) with
      | none => rw [hargs] at hdone; cases hdone
      | some vs =>
        rw [hargs] at hdone; dsimp only at hdone
        cases ho : op.eval runtime s.currentModule s.process vs with
        | malformed => rw [ho] at hdone; cases hdone
        | values defs proc tr =>
          rw [ho] at hdone; dsimp only at hdone
          cases hwr : FullSsa.bindResults s.frame.regs writes defs <;> simp [hwr, TracedStep.prepend] at hdone
        | failed exc proc tr =>
          rw [ho] at hdone; simp [LiftSsaExt.exceptionEdge, TracedStep.prepend] at hdone
    | caughtCall call handler =>
      rw [LiftSsaExt.exec_caughtCall_eq] at hdone ⊢
      by_cases hcond : (!s.frame.handlers.isEmpty) = true
      · simp [hcond] at hdone
      · simp only [show (drainState s pending w').frame.handlers = s.frame.handlers from rfl,
          hcond, Bool.false_eq_true, ↓reduceIte] at hdone ⊢
        let sInst : FullMachine.State World :=
          { s with frame := { s.frame with handlers := [handler.handler] }, stack := [] }
        have hinstD :
            { drainState s pending w' with
              frame := { (drainState s pending w').frame with handlers := [handler.handler] },
              stack := [] } = drainState sInst pending w' := rfl
        rw [hinstD]
        dsimp only [LiftSsaExt.Program.tables] at hdone ⊢
        cases ht : FullSsa.execTerm runtime tables sInst call with
        | next _ _ => rw [ht] at hdone; cases hdone
        | blocked _ _ => rw [ht] at hdone; cases hdone
        | stuck => rw [ht] at hdone; cases hdone
        | done ev' fin' =>
          rw [ht] at hdone; simp only [TracedStep.done.injEq] at hdone
          obtain ⟨rfl, rfl⟩ := hdone
          have htD := fullSsa_execTerm_done_drain (p := tables) (s := sInst)
            (pending := pending) (w' := w') (by cases call <;> first | exact hblk | trivial)
            (fun m f xs mode hd => callExt_done_drain_of_bif hbif hd)
            (fun fn xs mode hd => callFun_done_drain_of_bif hbif hd)
            (fun m f xs mode hd => apply_done_drain_of_bif hbif hd)
            ht
          rw [htD]
    | select kind value cs fallback =>
      dsimp only [LiftSsaExt.exec] at hdone
      cases hval : value.read s.frame.regs with
      | none => rw [hval] at hdone; cases hdone
      | some val =>
        rw [hval] at hdone; dsimp only at hdone
        unfold FullSsa.execEdge at hdone
        cases hma : (LiftSsaExt.selectDestination kind val cs fallback).arguments.mapM
            (fun (dst, operand) => (operand.read s.frame.regs).map (dst, ·)) with
        | none => rw [hma] at hdone; cases hdone
        | some args =>
          rw [hma] at hdone; dsimp only at hdone
          unfold FullMachine.jump at hdone
          dsimp only [FullMachine.State.withRegs] at hdone
          by_cases hle : (LiftSsaExt.selectDestination kind val cs fallback).target ≤ s.frame.point.pc <;>
            simp [hle] at hdone
    | landing kind writes =>
      dsimp only [LiftSsaExt.exec] at hdone
      cases hc : s.frame.caught with
      | none => rw [hc] at hdone; cases hdone
      | some p =>
        rcases p with ⟨hd, exc⟩
        rw [hc] at hdone; dsimp only at hdone
        by_cases hk : hd.kind = kind
        · simp only [hk, ↓reduceIte] at hdone
          cases hbr : FullSsa.bindResults s.frame.regs writes (LiftSsaExt.landingValues runtime kind exc) with
          | none => rw [hbr] at hdone; cases hdone
          | some regs => rw [hbr] at hdone; cases hdone
        · simp only [hk, ↓reduceIte] at hdone; cases hdone
    | recvPeek _ _ | recvWait _ _ | recvWaitForever => exact hblk.elim

/-- **`LiftSsaExt.step` returning `.stuck` is preserved identically under `drainState`**
across both `.reference` and `.extended` programs (all non-wait, non-ext blocks). -/
theorem liftSsaExt_step_stuck_drain
    {runtime : Runtime World} {p : LiftSsaExt.Program}
    {s : FullMachine.State World}
    {pending : List (Bool × FullVal)} {w' : World}
    (hstep : match p with
      | .reference code =>
        ∃ blk, (code.blocks s.currentModule)[s.frame.point.pc]? = some blk ∧
          (match blk with
            | .prim pb => ∀ args,
              match pb.op.eval runtime s.currentModule s.process args with
              | .values defs proc tr =>
                pb.op.eval runtime s.currentModule (drainState s pending w').process args =
                  .values defs (drainProc proc pending w') tr
              | .failed exc proc tr =>
                pb.op.eval runtime s.currentModule (drainState s pending w').process args =
                  .failed exc (drainProc proc pending w') tr
              | .malformed =>
                pb.op.eval runtime s.currentModule (drainState s pending w').process args = .malformed
            | .control (.recvWait _ _) | .control (.recvWaitForever _) => False
            | .control _ => True
            | .ext _ => False) ∧
          (∀ (s1 : FullMachine.State World) (m f : Nat) (xs : List FullVal)
            (out : Spec.BifOutcome) (proc : Process World) (tr : Trace),
            s1.currentModule = s.currentModule →
            s1.process.pid = s.process.pid →
            s1.process.world = s.process.world →
            s1.process.mailbox = s.process.mailbox →
            code.exports m f xs.length = .builtin →
            runtime.callBif s1.process s1.currentModule m f xs = (out, proc, tr) →
            runtime.callBif (drainState s1 pending w').process s1.currentModule m f xs =
              (out, { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending }, tr))
      | .extended tables blocks =>
        ∃ blk, (blocks s.currentModule)[s.frame.point.pc]? = some blk ∧
          (match blk with
            | .reference (.prim pb) => ∀ args,
              match pb.op.eval runtime s.currentModule s.process args with
              | .values defs proc tr =>
                pb.op.eval runtime s.currentModule (drainState s pending w').process args =
                  .values defs (drainProc proc pending w') tr
              | .failed exc proc tr =>
                pb.op.eval runtime s.currentModule (drainState s pending w').process args =
                  .failed exc (drainProc proc pending w') tr
              | .malformed =>
                pb.op.eval runtime s.currentModule (drainState s pending w').process args = .malformed
            | .reference (.control (.recvWait _ _)) | .reference (.control (.recvWaitForever _)) => False
            | .reference (.control _) => True
            | .reference (.ext _) => False
            | .primitive op _ _ _ | .caughtPrimitive op _ _ _ => ∀ args,
              match op.eval runtime s.currentModule s.process args with
              | .values defs proc tr =>
                op.eval runtime s.currentModule (drainState s pending w').process args =
                  .values defs (drainProc proc pending w') tr
              | .failed exc proc tr =>
                op.eval runtime s.currentModule (drainState s pending w').process args =
                  .failed exc (drainProc proc pending w') tr
              | .malformed =>
                op.eval runtime s.currentModule (drainState s pending w').process args = .malformed
            | .caughtCall (.recvWait _ _) _ | .caughtCall (.recvWaitForever _) _ => False
            | .caughtCall _ _ => True
            | .select _ _ _ _ => True
            | .landing _ _ => True
            | .recvPeek _ _ | .recvWait _ _ | .recvWaitForever => False) ∧
          (∀ (s1 : FullMachine.State World) (m f : Nat) (xs : List FullVal)
            (out : Spec.BifOutcome) (proc : Process World) (tr : Trace),
            s1.currentModule = s.currentModule →
            s1.process.pid = s.process.pid →
            s1.process.world = s.process.world →
            s1.process.mailbox = s.process.mailbox →
            tables.exports m f xs.length = .builtin →
            runtime.callBif s1.process s1.currentModule m f xs = (out, proc, tr) →
            runtime.callBif (drainState s1 pending w').process s1.currentModule m f xs =
              (out, { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending }, tr)))
    (hstuck : LiftSsaExt.step runtime p s = .stuck) :
    LiftSsaExt.step runtime p (drainState s pending w') = .stuck := by
  cases p with
  | reference code =>
    obtain ⟨blk, hfetch, hblk, hbif⟩ := hstep
    exact fullSsa_step_stuck_drain hfetch
      (by cases blk with
        | prim _ => exact hblk
        | control term => cases term <;> first | exact hblk | trivial
        | ext _ => exact hblk.elim)
      (fun m f xs mode hs => callExt_stuck_drain_of_bif hbif hs)
      (fun fn xs mode hs => callFun_stuck_drain_of_bif hbif hs)
      (fun m f xs mode hs => apply_stuck_drain_of_bif hbif hs)
      hstuck
  | extended tables blocks =>
    obtain ⟨blk, hfetch, hblk, hbif⟩ := hstep
    have hfetchD : (blocks (drainState s pending w').currentModule)[
        (drainState s pending w').frame.point.pc]? = some blk := hfetch
    dsimp only [LiftSsaExt.step] at hstuck ⊢
    rw [hfetch] at hstuck
    rw [hfetchD]
    dsimp only at hstuck ⊢
    cases blk with
    | reference rb =>
      cases rb with
      | prim pb =>
        exact fullSsa_execPrim_stuck_drain_of_eval hblk hstuck
      | ext _ => exact hblk.elim
      | control term =>
        cases term with
        | recvWait _ _ | recvWaitForever _ => exact hblk.elim
        | callImport m f args mode =>
          cases mode <;>
          · dsimp only [LiftSsaExt.exec, LiftSsaExt.Program.tables, FullSsa.exec, FullSsa.execTerm] at hstuck ⊢
            try rw [finishTailCall_eq_stuck] at hstuck ⊢
            cases hargs : args.mapM (FullSsa.Operand.read s.frame.regs) with
            | none =>
              have hargsD : args.mapM (FullSsa.Operand.read (drainState s pending w').frame.regs) = none := hargs
              rw [hargsD]
            | some vs =>
              have hargsD : args.mapM (FullSsa.Operand.read (drainState s pending w').frame.regs) = some vs := hargs
              rw [hargs] at hstuck; rw [hargsD]; dsimp only at hstuck ⊢
              exact callExt_stuck_drain_of_bif hbif hstuck
        | callApply m f args mode =>
          cases mode <;>
          · dsimp only [LiftSsaExt.exec, LiftSsaExt.Program.tables, FullSsa.exec, FullSsa.execTerm] at hstuck ⊢
            try rw [finishTailCall_eq_stuck] at hstuck ⊢
            cases hm : m.read s.frame.regs with
            | none =>
              have hmD : m.read (drainState s pending w').frame.regs = none := hm
              rw [hmD]
            | some mv =>
              cases hf : f.read s.frame.regs with
              | none =>
                have hmD : m.read (drainState s pending w').frame.regs = some mv := hm
                have hfD : f.read (drainState s pending w').frame.regs = none := hf
                rw [hmD, hfD]
              | some fv =>
                cases hargs : args.mapM (FullSsa.Operand.read s.frame.regs) with
                | none =>
                  have hmD : m.read (drainState s pending w').frame.regs = some mv := hm
                  have hfD : f.read (drainState s pending w').frame.regs = some fv := hf
                  have hargsD : args.mapM (FullSsa.Operand.read (drainState s pending w').frame.regs) = none := hargs
                  rw [hmD, hfD, hargsD]
                | some vs =>
                  have hmD : m.read (drainState s pending w').frame.regs = some mv := hm
                  have hfD : f.read (drainState s pending w').frame.regs = some fv := hf
                  have hargsD : args.mapM (FullSsa.Operand.read (drainState s pending w').frame.regs) = some vs := hargs
                  rw [hm, hf, hargs] at hstuck; rw [hmD, hfD, hargsD]; dsimp only at hstuck ⊢
                  exact apply_stuck_drain_of_bif hbif hstuck
        | callClosure fn args mode =>
          cases mode <;>
          · dsimp only [LiftSsaExt.exec, LiftSsaExt.Program.tables, FullSsa.exec, FullSsa.execTerm] at hstuck ⊢
            try rw [finishTailCall_eq_stuck] at hstuck ⊢
            cases hf : fn.read s.frame.regs with
            | none =>
              have hfD : fn.read (drainState s pending w').frame.regs = none := hf
              rw [hfD]
            | some fv =>
              cases hargs : args.mapM (FullSsa.Operand.read s.frame.regs) with
              | none =>
                have hfD : fn.read (drainState s pending w').frame.regs = some fv := hf
                have hargsD : args.mapM (FullSsa.Operand.read (drainState s pending w').frame.regs) = none := hargs
                rw [hfD, hargsD]
              | some vs =>
                have hfD : fn.read (drainState s pending w').frame.regs = some fv := hf
                have hargsD : args.mapM (FullSsa.Operand.read (drainState s pending w').frame.regs) = some vs := hargs
                rw [hf, hargs] at hstuck; rw [hfD, hargsD]; dsimp only at hstuck ⊢
                exact callFun_stuck_drain_of_bif hbif hstuck
        | ret arg =>
          dsimp only [LiftSsaExt.exec, LiftSsaExt.Program.tables, FullSsa.exec, FullSsa.execTerm] at hstuck ⊢
          rw [liftSsaExt_returnInput_drain]
          cases ha : arg.read ((LiftSsaExt.Program.extended tables blocks).returnInput s).frame.regs with
          | none =>
            have haD : arg.read (drainState ((LiftSsaExt.Program.extended tables blocks).returnInput s) pending w').frame.regs = none := ha
            rw [haD]
          | some val =>
            have haD : arg.read (drainState ((LiftSsaExt.Program.extended tables blocks).returnInput s) pending w').frame.regs = some val := ha
            rw [ha] at hstuck; rw [haD]; dsimp only at hstuck ⊢
            exact returnValues_stuck_drain (pending := pending) (w' := w') hstuck
        | retMany args =>
          dsimp only [LiftSsaExt.exec, LiftSsaExt.Program.tables, FullSsa.exec, FullSsa.execTerm] at hstuck ⊢
          rw [liftSsaExt_returnInput_drain]
          cases ha : args.mapM (FullSsa.Operand.read ((LiftSsaExt.Program.extended tables blocks).returnInput s).frame.regs) with
          | none =>
            have haD : args.mapM (FullSsa.Operand.read (drainState ((LiftSsaExt.Program.extended tables blocks).returnInput s) pending w').frame.regs) = none := ha
            rw [haD]
          | some vs =>
            have haD : args.mapM (FullSsa.Operand.read (drainState ((LiftSsaExt.Program.extended tables blocks).returnInput s) pending w').frame.regs) = some vs := ha
            rw [ha] at hstuck; rw [haD]; dsimp only at hstuck ⊢
            exact returnValues_stuck_drain (pending := pending) (w' := w') hstuck
        | _ =>
          dsimp only [LiftSsaExt.exec, LiftSsaExt.Program.tables, FullSsa.exec] at hstuck ⊢
          exact fullSsa_execTerm_stuck_drain trivial
            (fun m f xs mode hs => callExt_stuck_drain_of_bif hbif hs)
            (fun fn xs mode hs => callFun_stuck_drain_of_bif hbif hs)
            (fun m f xs mode hs => apply_stuck_drain_of_bif hbif hs)
            hstuck
    | primitive op args writes failure =>
      rw [LiftSsaExt.exec_primitive_eq] at hstuck ⊢
      cases hargs : args.mapM (FullSsa.Operand.read s.frame.regs) with
      | none =>
        have hargsD : args.mapM (FullSsa.Operand.read (drainState s pending w').frame.regs) = none := hargs
        rw [hargsD]
      | some vs =>
        have hargsD : args.mapM (FullSsa.Operand.read (drainState s pending w').frame.regs) = some vs := hargs
        rw [hargs] at hstuck; rw [hargsD]; dsimp only at hstuck ⊢
        have hev := hblk vs
        cases ho : op.eval runtime s.currentModule s.process vs with
        | malformed =>
          rw [ho] at hev
          rw [show (drainState s pending w').currentModule = s.currentModule from rfl, hev]
        | values defs proc tr =>
          rw [ho] at hstuck hev; dsimp only at hstuck ⊢
          rw [show (drainState s pending w').currentModule = s.currentModule from rfl, hev]
          dsimp only
          cases hwr : FullSsa.bindResults s.frame.regs writes defs with
          | none =>
            rw [show (drainState s pending w').frame.regs = s.frame.regs from rfl, hwr]
          | some regs => rw [hwr] at hstuck; cases hstuck
        | failed exc proc tr =>
          rw [ho] at hstuck hev; dsimp only at hstuck ⊢
          rw [show (drainState s pending w').currentModule = s.currentModule from rfl, hev]
          dsimp only
          cases failure with
          | some target =>
            unfold FullMachine.jump at hstuck
            by_cases hle : target ≤ s.frame.point.pc <;> simp [hle, TracedStep.prepend] at hstuck
          | none =>
            simp only [FullMachine.State.raise] at hstuck ⊢
            exact prepend_stuck_drain (fun hu => unwind_stuck_drain (pending := pending) (w' := w') hu) hstuck
    | caughtPrimitive op args writes handler =>
      rw [LiftSsaExt.exec_caughtPrimitive_eq] at hstuck ⊢
      cases hargs : args.mapM (FullSsa.Operand.read s.frame.regs) with
      | none =>
        have hargsD : args.mapM (FullSsa.Operand.read (drainState s pending w').frame.regs) = none := hargs
        rw [hargsD]
      | some vs =>
        have hargsD : args.mapM (FullSsa.Operand.read (drainState s pending w').frame.regs) = some vs := hargs
        rw [hargs] at hstuck; rw [hargsD]; dsimp only at hstuck ⊢
        have hev := hblk vs
        cases ho : op.eval runtime s.currentModule s.process vs with
        | malformed =>
          rw [ho] at hev
          rw [show (drainState s pending w').currentModule = s.currentModule from rfl, hev]
        | values defs proc tr =>
          rw [ho] at hstuck hev; dsimp only at hstuck ⊢
          rw [show (drainState s pending w').currentModule = s.currentModule from rfl, hev]
          dsimp only
          cases hwr : FullSsa.bindResults s.frame.regs writes defs with
          | none =>
            rw [show (drainState s pending w').frame.regs = s.frame.regs from rfl, hwr]
          | some regs => rw [hwr] at hstuck; cases hstuck
        | failed exc proc tr =>
          rw [ho] at hstuck; simp [LiftSsaExt.exceptionEdge, TracedStep.prepend] at hstuck
    | caughtCall call handler =>
      rw [LiftSsaExt.exec_caughtCall_eq] at hstuck ⊢
      by_cases hcond : (!s.frame.handlers.isEmpty) = true
      · simp only [show (drainState s pending w').frame.handlers = s.frame.handlers from rfl,
          hcond, ↓reduceIte]
      · simp only [show (drainState s pending w').frame.handlers = s.frame.handlers from rfl,
          hcond, Bool.false_eq_true, ↓reduceIte] at hstuck ⊢
        let sInst : FullMachine.State World :=
          { s with frame := { s.frame with handlers := [handler.handler] }, stack := [] }
        have hinstD :
            { drainState s pending w' with
              frame := { (drainState s pending w').frame with handlers := [handler.handler] },
              stack := [] } = drainState sInst pending w' := rfl
        rw [hinstD]
        dsimp only [LiftSsaExt.Program.tables] at hstuck ⊢
        cases ht : FullSsa.execTerm runtime tables sInst call with
        | next _ _ => rw [ht] at hstuck; cases hstuck
        | blocked _ _ => rw [ht] at hstuck; cases hstuck
        | done _ _ => rw [ht] at hstuck; cases hstuck
        | stuck =>
          have htD := fullSsa_execTerm_stuck_drain (p := tables) (s := sInst)
            (pending := pending) (w' := w') (by cases call <;> first | exact hblk | trivial)
            (fun m f xs mode hs => callExt_stuck_drain_of_bif hbif hs)
            (fun fn xs mode hs => callFun_stuck_drain_of_bif hbif hs)
            (fun m f xs mode hs => apply_stuck_drain_of_bif hbif hs)
            ht
          rw [htD]
    | select kind value cs fallback =>
      dsimp only [LiftSsaExt.exec] at hstuck ⊢
      rw [show (drainState s pending w').frame.regs = s.frame.regs from rfl]
      cases hval : value.read s.frame.regs with
      | none => rfl
      | some val =>
        rw [hval] at hstuck; dsimp only at hstuck ⊢
        unfold FullSsa.execEdge at hstuck ⊢
        rw [show (drainState s pending w').frame.regs = s.frame.regs from rfl]
        cases hma : (LiftSsaExt.selectDestination kind val cs fallback).arguments.mapM
            (fun (dst, operand) => (operand.read s.frame.regs).map (dst, ·)) with
        | none => rfl
        | some args =>
          rw [hma] at hstuck; dsimp only at hstuck ⊢
          unfold FullMachine.jump at hstuck
          dsimp only [FullMachine.State.withRegs] at hstuck
          by_cases hle : (LiftSsaExt.selectDestination kind val cs fallback).target ≤ s.frame.point.pc <;>
            simp [hle] at hstuck
    | landing kind writes =>
      dsimp only [LiftSsaExt.exec] at hstuck ⊢
      rw [show (drainState s pending w').frame.caught = s.frame.caught from rfl,
          show (drainState s pending w').frame.regs = s.frame.regs from rfl]
      cases hc : s.frame.caught with
      | none => rfl
      | some p =>
        rcases p with ⟨hd, exc⟩
        rw [hc] at hstuck; dsimp only at hstuck ⊢
        by_cases hk : hd.kind = kind
        · simp only [hk, ↓reduceIte] at hstuck ⊢
          cases hb : FullSsa.bindResults s.frame.regs writes (LiftSsaExt.landingValues runtime kind exc) with
          | none => rfl
          | some regs => rw [hb] at hstuck; cases hstuck
        · simp only [hk, ↓reduceIte]
    | recvPeek _ _ | recvWait _ _ | recvWaitForever => exact hblk.elim

/-- **Unified `hstop` closure helper for `nativeRefinesCut_of_followed_prog_quiet_pw_bif`**,
composing `liftGuard_sourceStep_{done,stuck}_drain` and `liftSsaExt_step_{done,stuck}_drain`. -/
theorem hstop_of_drain_steps
    {runtime : Runtime World}
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {s0' atEnd : FullMachine.State World}
    {pending : List (Bool × FullVal)} {w' : World}
    (noNext : ∀ events s', LiftGuard.sourceStep runtime folded s0' ≠ .next events s')
    (hnotBlk : ∀ ev sw, LiftGuard.sourceStep runtime folded s0' ≠ .blocked ev sw)
    (hsrcStep : match folded with
      | .reference code =>
        ∃ ins, (code.code s0'.currentModule)[s0'.frame.point.pc]? = some ins ∧
          (match ins with | .waitTimeout _ _ | .wait _ | .nifStart _ _ _ => False | _ => True) ∧
          (match ins with
            | .exec op _ _ _ => ∀ vs,
              match op.eval runtime s0'.currentModule s0'.process vs with
              | .values defs proc tr =>
                op.eval runtime s0'.currentModule (drainState s0' pending w').process vs =
                  .values defs (drainProc proc pending w') tr
              | .failed exc proc tr =>
                op.eval runtime s0'.currentModule (drainState s0' pending w').process vs =
                  .failed exc (drainProc proc pending w') tr
              | .malformed =>
                op.eval runtime s0'.currentModule (drainState s0' pending w').process vs = .malformed
            | _ => True) ∧
          (∀ (s1 : FullMachine.State World) (m f : Nat) (xs : List FullVal)
            (out : Spec.BifOutcome) (proc : Process World) (tr : Trace),
            s1.currentModule = s0'.currentModule →
            s1.process.pid = s0'.process.pid →
            s1.process.world = s0'.process.world →
            s1.process.mailbox = s0'.process.mailbox →
            code.exports m f xs.length = .builtin →
            runtime.callBif s1.process s1.currentModule m f xs = (out, proc, tr) →
            runtime.callBif (drainState s1 pending w').process s1.currentModule m f xs =
              (out, { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending }, tr))
      | .extended tables code =>
        ∃ si, (code s0'.currentModule)[s0'.frame.point.pc]? = some si ∧
          (match si with
            | .reference ins =>
              (match ins with | .waitTimeout _ _ | .wait _ | .nifStart _ _ _ => False | _ => True) ∧
              (match ins with
                | .exec op _ _ _ => ∀ vs,
                  match op.eval runtime s0'.currentModule s0'.process vs with
                  | .values defs proc tr =>
                    op.eval runtime s0'.currentModule (drainState s0' pending w').process vs =
                      .values defs (drainProc proc pending w') tr
                  | .failed exc proc tr =>
                    op.eval runtime s0'.currentModule (drainState s0' pending w').process vs =
                      .failed exc (drainProc proc pending w') tr
                  | .malformed =>
                    op.eval runtime s0'.currentModule (drainState s0' pending w').process vs = .malformed
                | _ => True)
            | _ => True) ∧
          (∀ (s1 : FullMachine.State World) (m f : Nat) (xs : List FullVal)
            (out : Spec.BifOutcome) (proc : Process World) (tr : Trace),
            s1.currentModule = s0'.currentModule →
            s1.process.pid = s0'.process.pid →
            s1.process.world = s0'.process.world →
            s1.process.mailbox = s0'.process.mailbox →
            tables.exports m f xs.length = .builtin →
            runtime.callBif s1.process s1.currentModule m f xs = (out, proc, tr) →
            runtime.callBif (drainState s1 pending w').process s1.currentModule m f xs =
              (out, { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending }, tr)))
    (htgtStep : match lifted with
      | .reference code =>
        ∃ blk, (code.blocks atEnd.currentModule)[atEnd.frame.point.pc]? = some blk ∧
          (match blk with
            | .prim pb => ∀ args,
              match pb.op.eval runtime atEnd.currentModule atEnd.process args with
              | .values defs proc tr =>
                pb.op.eval runtime atEnd.currentModule (drainState atEnd pending w').process args =
                  .values defs (drainProc proc pending w') tr
              | .failed exc proc tr =>
                pb.op.eval runtime atEnd.currentModule (drainState atEnd pending w').process args =
                  .failed exc (drainProc proc pending w') tr
              | .malformed =>
                pb.op.eval runtime atEnd.currentModule (drainState atEnd pending w').process args = .malformed
            | .control (.recvWait _ _) | .control (.recvWaitForever _) => False
            | .control _ => True
            | .ext _ => False) ∧
          (∀ (s1 : FullMachine.State World) (m f : Nat) (xs : List FullVal)
            (out : Spec.BifOutcome) (proc : Process World) (tr : Trace),
            s1.currentModule = atEnd.currentModule →
            s1.process.pid = atEnd.process.pid →
            s1.process.world = atEnd.process.world →
            s1.process.mailbox = atEnd.process.mailbox →
            code.exports m f xs.length = .builtin →
            runtime.callBif s1.process s1.currentModule m f xs = (out, proc, tr) →
            runtime.callBif (drainState s1 pending w').process s1.currentModule m f xs =
              (out, { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending }, tr))
      | .extended tables blocks =>
        ∃ blk, (blocks atEnd.currentModule)[atEnd.frame.point.pc]? = some blk ∧
          (match blk with
            | .reference (.prim pb) => ∀ args,
              match pb.op.eval runtime atEnd.currentModule atEnd.process args with
              | .values defs proc tr =>
                pb.op.eval runtime atEnd.currentModule (drainState atEnd pending w').process args =
                  .values defs (drainProc proc pending w') tr
              | .failed exc proc tr =>
                pb.op.eval runtime atEnd.currentModule (drainState atEnd pending w').process args =
                  .failed exc (drainProc proc pending w') tr
              | .malformed =>
                pb.op.eval runtime atEnd.currentModule (drainState atEnd pending w').process args = .malformed
            | .reference (.control (.recvWait _ _)) | .reference (.control (.recvWaitForever _)) => False
            | .reference (.control _) => True
            | .reference (.ext _) => False
            | .primitive op _ _ _ | .caughtPrimitive op _ _ _ => ∀ args,
              match op.eval runtime atEnd.currentModule atEnd.process args with
              | .values defs proc tr =>
                op.eval runtime atEnd.currentModule (drainState atEnd pending w').process args =
                  .values defs (drainProc proc pending w') tr
              | .failed exc proc tr =>
                op.eval runtime atEnd.currentModule (drainState atEnd pending w').process args =
                  .failed exc (drainProc proc pending w') tr
              | .malformed =>
                op.eval runtime atEnd.currentModule (drainState atEnd pending w').process args = .malformed
            | .caughtCall (.recvWait _ _) _ | .caughtCall (.recvWaitForever _) _ => False
            | .caughtCall _ _ => True
            | .select _ _ _ _ => True
            | .landing _ _ => True
            | .recvPeek _ _ | .recvWait _ _ | .recvWaitForever => False) ∧
          (∀ (s1 : FullMachine.State World) (m f : Nat) (xs : List FullVal)
            (out : Spec.BifOutcome) (proc : Process World) (tr : Trace),
            s1.currentModule = atEnd.currentModule →
            s1.process.pid = atEnd.process.pid →
            s1.process.world = atEnd.process.world →
            s1.process.mailbox = atEnd.process.mailbox →
            tables.exports m f xs.length = .builtin →
            runtime.callBif s1.process s1.currentModule m f xs = (out, proc, tr) →
            runtime.callBif (drainState s1 pending w').process s1.currentModule m f xs =
              (out, { proc with world := w', mailbox := CertCheck.WorldAhead.enqueueAll proc.mailbox pending }, tr)))
    (hpidEnd : atEnd.process.pid = s0'.process.pid)
    (hworldEnd : atEnd.process.world = s0'.process.world) :
    (∀ events s',
      LiftGuard.sourceStep runtime folded (drainState s0' pending w') ≠ .next events s') ∧
    (∀ ev sw, LiftGuard.sourceStep runtime folded s0' ≠ .blocked ev sw) ∧
    (LiftGuard.sourceStep runtime folded s0' = .stuck →
      LiftGuard.sourceStep runtime folded (drainState s0' pending w') = .stuck) ∧
    (LiftSsaExt.step runtime lifted atEnd = .stuck →
      LiftSsaExt.step runtime lifted (drainState atEnd pending w') = .stuck) ∧
    (∀ ev f, LiftGuard.sourceStep runtime folded s0' = .done ev f →
      LiftGuard.sourceStep runtime folded (drainState s0' pending w') = .done ev f) ∧
    (∀ ev f, LiftSsaExt.step runtime lifted atEnd = .done ev f →
      LiftSsaExt.step runtime lifted (drainState atEnd pending w') = .done ev f) ∧
    atEnd.process.pid = s0'.process.pid ∧
    atEnd.process.world = s0'.process.world := by
  have hnoNextD : ∀ events s',
      LiftGuard.sourceStep runtime folded (drainState s0' pending w') ≠ .next events s' := by
    cases hs : LiftGuard.sourceStep runtime folded s0' with
    | next ev s' => exact absurd hs (noNext ev s')
    | blocked ev sw => exact absurd hs (hnotBlk ev sw)
    | stuck =>
      intro ev s' hn
      rw [liftGuard_sourceStep_stuck_drain (by cases folded <;> exact hsrcStep) hs] at hn
      cases hn
    | done ev f =>
      intro ev' s' hn
      rw [liftGuard_sourceStep_done_drain (by cases folded <;> exact hsrcStep) hs] at hn
      cases hn
  exact ⟨hnoNextD, hnotBlk,
    fun hs => liftGuard_sourceStep_stuck_drain (by cases folded <;> exact hsrcStep) hs,
    fun ht => liftSsaExt_step_stuck_drain (by cases lifted <;> exact htgtStep) ht,
    fun ev f hs => liftGuard_sourceStep_done_drain (by cases folded <;> exact hsrcStep) hs,
    fun ev f ht => liftSsaExt_step_done_drain (by cases lifted <;> exact htgtStep) ht,
    hpidEnd, hworldEnd⟩

theorem enqueueAll_advance : ∀ (msgs : List (Bool × FullVal)) (mb : Mailbox),
    (CertCheck.WorldAhead.enqueueAll mb msgs).advance =
      CertCheck.WorldAhead.enqueueAll mb.advance msgs
  | [], _ => rfl
  | (p, v) :: msgs, mb => by
    change (CertCheck.WorldAhead.enqueueAll (mb.enqueue p v) msgs).advance = _
    rw [enqueueAll_advance msgs (mb.enqueue p v), Mailbox.enqueue_advance]; rfl

theorem enqueueAll_bind (id : Nat) (ref : EntityId) :
    ∀ (msgs : List (Bool × FullVal)) (mb : Mailbox),
      (CertCheck.WorldAhead.enqueueAll mb msgs).bind id ref =
        CertCheck.WorldAhead.enqueueAll (mb.bind id ref) msgs
  | [], _ => rfl
  | (p, v) :: msgs, mb => by
    change (CertCheck.WorldAhead.enqueueAll (mb.enqueue p v) msgs).bind id ref = _
    rw [enqueueAll_bind id ref msgs (mb.enqueue p v), Mailbox.enqueue_bind]; rfl

theorem enqueueAll_useMarker (ref : EntityId) :
    ∀ (msgs : List (Bool × FullVal)) (mb : Mailbox),
      (CertCheck.WorldAhead.enqueueAll mb msgs).useMarker ref =
        CertCheck.WorldAhead.enqueueAll (mb.useMarker ref) msgs
  | [], _ => rfl
  | (p, v) :: msgs, mb => by
    change (CertCheck.WorldAhead.enqueueAll (mb.enqueue p v) msgs).useMarker ref = _
    rw [enqueueAll_useMarker ref msgs (mb.enqueue p v), Mailbox.enqueue_useMarker]; rfl

theorem enqueueAll_clearMarker (ref : EntityId) :
    ∀ (msgs : List (Bool × FullVal)) (mb : Mailbox),
      (CertCheck.WorldAhead.enqueueAll mb msgs).clearMarker ref =
        CertCheck.WorldAhead.enqueueAll (mb.clearMarker ref) msgs
  | [], _ => rfl
  | (p, v) :: msgs, mb => by
    change (CertCheck.WorldAhead.enqueueAll (mb.enqueue p v) msgs).clearMarker ref = _
    rw [enqueueAll_clearMarker ref msgs (mb.enqueue p v), Mailbox.enqueue_clearMarker]; rfl

theorem enqueueAll_reset : ∀ (msgs : List (Bool × FullVal)) (mb : Mailbox),
    (CertCheck.WorldAhead.enqueueAll mb msgs).reset =
      CertCheck.WorldAhead.enqueueAll mb.reset msgs
  | [], _ => rfl
  | (p, v) :: msgs, mb => by
    change (CertCheck.WorldAhead.enqueueAll (mb.enqueue p v) msgs).reset = _
    rw [enqueueAll_reset msgs (mb.enqueue p v), Mailbox.enqueue_reset]; rfl

/-- **Unconditional `drainProc` commutation for the 5 non-look mailbox primitives**
(`.recvMarkerBind`, `.recvMarkerUse`, `.recvMarkerClear`, `.recvNext`, `.recvTimeout`). -/
theorem prim_eval_mailbox_quiet_drain
    {runtime : Runtime World} {caller : Nat} {proc proc' : Process World}
    {op : Prim} {args : List FullVal} {defs : List FullVal} {tr : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hop : op = .recvMarkerBind ∨ op = .recvMarkerUse ∨ op = .recvMarkerClear ∨
      op = .recvNext ∨ op = .recvTimeout)
    (h : Prim.eval runtime caller proc op args = .values defs proc' tr) :
    Prim.eval runtime caller (drainProc proc pending w') op args =
      .values defs (drainProc proc' pending w') tr ∧
    proc'.pid = proc.pid ∧ proc'.world = proc.world := by
  rcases hop with rfl | rfl | rfl | rfl | rfl
  · cases args with
    | nil => simp [Prim.eval] at h
    | cons a rest =>
      cases rest with
      | nil => simp [Prim.eval] at h
      | cons b rest' =>
        cases rest' with
        | cons _ _ => simp [Prim.eval] at h
        | nil =>
          cases a <;> cases b <;>
            simp [Prim.eval, drainProc] at h ⊢
          all_goals
            obtain ⟨rfl, rfl, rfl⟩ := h
            first
            | (split_ifs <;> simp [enqueueAll_bind])
            | simp
  · cases args with
    | nil => simp [Prim.eval] at h
    | cons a rest =>
      cases rest with
      | cons _ _ => simp [Prim.eval] at h
      | nil =>
        cases a <;> simp [Prim.eval, drainProc] at h ⊢
        all_goals
          obtain ⟨rfl, rfl, rfl⟩ := h
          simp [enqueueAll_useMarker]
  · cases args with
    | nil => simp [Prim.eval] at h
    | cons a rest =>
      cases rest with
      | cons _ _ => simp [Prim.eval] at h
      | nil =>
        cases a <;> simp [Prim.eval, drainProc] at h ⊢
        all_goals
          obtain ⟨rfl, rfl, rfl⟩ := h
          simp [enqueueAll_clearMarker]
  · cases args with
    | nil =>
      simp [Prim.eval, drainProc] at h ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp [enqueueAll_advance]
    | cons _ _ => simp [Prim.eval] at h
  · cases args with
    | nil =>
      simp [Prim.eval, drainProc] at h ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp [enqueueAll_reset]
    | cons _ _ => simp [Prim.eval] at h

/-- If `LiftVertical.project p` has an `ErasableCheck` block at `(m, pc)`, then `p` itself holds
`some (.reference blk)` (for `.extended`) or `some blk` (for `.reference`). -/
theorem erasableCheck_of_project
    {p : LiftSsaExt.Program} {m pc : Nat} {blk : FullSsa.Block}
    (her : Sim.SsaToMach.LowerRtReductionTrace.ErasableCheck blk)
    (hblk : ((LiftVertical.project p).blocks m)[pc]? = some blk) :
    match p with
    | .reference code => (code.blocks m)[pc]? = some blk
    | .extended _ blocks =>
      (blocks m)[pc]? = some (.reference blk) ∨
      ∃ words, blk = .prim { op := .gcSafepoint words, args := [], replacements := [], failBlock := none } ∧
        (blocks m)[pc]? = some (.primitive (.reference (.gcSafepoint words)) [] [] none) := by
  cases p with
  | reference code => exact hblk
  | extended tables blocks =>
    dsimp only
    simp only [LiftVertical.project, Array.getElem?_mapIdx] at hblk
    cases hb : (blocks m)[pc]? with
    | none => simp [hb] at hblk
    | some raw =>
      simp only [hb, Option.map_some, Option.some.injEq] at hblk
      dsimp only [LiftVertical.projectRow, LiftVertical.rowOf] at hblk
      cases raw with
      | reference r =>
        simp [LiftVertical.lowerBlock] at hblk
        subst hblk; exact Or.inl rfl
      | primitive op args writes fail =>
        cases her with
        | reductions cost =>
          cases op <;>
            simp only [LiftVertical.lowerBlock, CoreToFullSsa.lowerPrimitive, CoreToFullSsa.toExt,
              Option.some.injEq] at hblk
          all_goals
            first
            | (split at hblk <;> simp_all)
            | simp at hblk
        | heap words =>
          cases op with
          | reference old =>
            simp [LiftVertical.lowerBlock, CoreToFullSsa.lowerPrimitive, CoreToFullSsa.toExt] at hblk
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hblk
            exact Or.inr ⟨words, rfl, rfl⟩
          | _ =>
            simp only [LiftVertical.lowerBlock, CoreToFullSsa.lowerPrimitive, CoreToFullSsa.toExt,
              Option.some.injEq] at hblk
            first
            | (split at hblk <;> simp_all)
            | simp at hblk
      | caughtPrimitive op args writes handler =>
        cases her <;>
          simp [LiftVertical.lowerBlock, LiftVertical.extRow] at hblk
      | caughtCall call handler =>
        cases her <;>
          simp [LiftVertical.lowerBlock, LiftVertical.extRow] at hblk
      | select kind operand cases fallback =>
        simp only [LiftVertical.lowerBlock, CoreToFullSsa.lowerSelect, Option.some.injEq] at hblk
        cases her <;>
          (split at hblk <;> (try simp_all) <;> (repeat (first | split at hblk | simp_all)))
      | landing _ _ =>
        cases her <;>
          simp [LiftVertical.lowerBlock, LiftVertical.extRow] at hblk
      | recvPeek _ _ =>
        cases her <;>
          simp [LiftVertical.lowerBlock, LiftVertical.extRow] at hblk
      | recvWait _ _ =>
        cases her <;>
          cases hres : LiftVertical.resumeOf (blocks m)[pc + 1]? <;>
          simp [LiftVertical.lowerBlock, LiftVertical.extRow, hres] at hblk
      | recvWaitForever =>
        cases her <;>
          cases hres : LiftVertical.resumeOf (blocks m)[pc + 1]? <;>
          simp [LiftVertical.lowerBlock, LiftVertical.extRow, hres] at hblk

/-- **Along any `AtSyncChain` of `LiftVertical.project p`, `LiftSsaExt.step` takes a finite quiet
`Segment` directly to `isSyncCallSite (LiftVertical.project p)`, commuting identically with
`drainState` and preserving `process.pid` and `process.world`.** -/
theorem atSyncChain_liftSsaExt_to_call_drain
    {runtime : Runtime World} {p : LiftSsaExt.Program}
    {m pc : Nat} (hc : AtSyncChain (LiftVertical.project p) m pc) :
    ∀ (s : FullMachine.State World),
      s.currentModule = m → s.frame.point.pc = pc →
      ∃ n tr s',
        Opt.FullPassSound.Segment (LiftSsaExt.step runtime p) s n tr s' ∧
        (∀ pending w',
          Opt.FullPassSound.Segment (LiftSsaExt.step runtime p)
            (drainState s pending w') n tr (drainState s' pending w')) ∧
        eraseInternalEvents tr = [] ∧
        isSyncCallSite (LiftVertical.project p) s' ∧
        s'.process.pid = s.process.pid ∧
        s'.process.world = s.process.world := by
  induction hc with
  | @call pc hcall =>
    intro s hm hpc
    refine ⟨0, [], s, .nil s, fun _ _ => .nil _, rfl, ?_, rfl, rfl⟩
    unfold RouteB.Checker.CutWhole.isSyncCallSite
    rw [hm, hpc]
    cases hblk : ((LiftVertical.project p).blocks m)[pc]? with
    | none => rw [hblk] at hcall; exact absurd hcall id
    | some blk =>
      rw [hblk] at hcall
      cases blk with
      | prim pb => cases pb with | mk op _ _ _ => cases op <;> exact hcall
      | control c => cases c <;> exact hcall
      | ext e => cases e <;> exact hcall
  | @check pc blk hblk her _ ih =>
    intro s hm hpc
    have h0 := erasableCheck_of_project her hblk
    have step0 : ∀ pending w', ∃ tr0 s1,
        LiftSsaExt.step runtime p s = .next tr0 s1 ∧
        LiftSsaExt.step runtime p (drainState s pending w') = .next tr0 (drainState s1 pending w') ∧
        eraseInternalEvents tr0 = [] ∧
        s1.process.pid = s.process.pid ∧
        s1.process.world = s.process.world ∧
        s1.currentModule = m ∧
        s1.frame.point.pc = pc + 1 := by
      intro pending w'
      cases p with
      | reference code =>
        have hstepS : (code.blocks s.currentModule)[s.frame.point.pc]? = some blk := by rwa [hm, hpc]
        obtain ⟨tr0, s1, hs1, hs1D, hq0, hpid0, hworld0, hmod1, hpc1⟩ :=
          erasableCheck_fullSsa_drain hstepS her pending w'
        exact ⟨tr0, s1, hs1, hs1D, hq0, hpid0, hworld0, hmod1.trans hm, hpc1.trans (congrArg (· + 1) hpc)⟩
      | extended tables blocks =>
        rcases h0 with href | ⟨words, rfl, hprim⟩
        · have hstepS : (blocks s.currentModule)[s.frame.point.pc]? = some (.reference blk) := by rwa [hm, hpc]
          obtain ⟨tr0, s1, hs1, hs1D, hq0, hpid0, hworld0, hmod1, hpc1⟩ :=
            erasableCheck_liftSsaExt_drain (p := .extended tables blocks) (s := s) her hstepS pending w'
          exact ⟨tr0, s1, hs1, hs1D, hq0, hpid0, hworld0, hmod1.trans hm, hpc1.trans (congrArg (· + 1) hpc)⟩
        · have hprimS : (blocks s.currentModule)[s.frame.point.pc]? =
              some (.primitive (.reference (.gcSafepoint words)) [] [] none) := by rwa [hm, hpc]
          refine ⟨[.evGcSafepoint words], s.advance, ?_, ?_, ?_, rfl, rfl, hm, congrArg (· + 1) hpc⟩
          · simp [LiftSsaExt.step, hprimS, LiftSsaExt.exec, LiftSsaExt.Primitive.eval, Spec.Prim.eval]; rfl
          · have hprimD : (blocks (drainState s pending w').currentModule)[
                (drainState s pending w').frame.point.pc]? =
                some (.primitive (.reference (.gcSafepoint words)) [] [] none) := hprimS
            simp [LiftSsaExt.step, hprimD, LiftSsaExt.exec, LiftSsaExt.Primitive.eval, Spec.Prim.eval]; rfl
          · simp [eraseInternalEvents]
    obtain ⟨tr0, s1, hs1, _, hq0, hpid0, hworld0, hmod1', hpc1'⟩ := step0 [] s.process.world
    obtain ⟨n, tr, s', seg, segD, hq, hcall', hpid', hworld'⟩ := ih s1 hmod1' hpc1'
    refine ⟨n + 1, tr0 ++ tr, s', .cons hs1 seg, fun pending w' => ?_, ?_, hcall',
      hpid'.trans hpid0, hworld'.trans hworld0⟩
    · obtain ⟨tr0', s1', hs1', hs1D', _, _, _, _, _⟩ := step0 pending w'
      rw [hs1] at hs1'
      cases hs1'
      exact .cons hs1D' (segD pending w')
    · rw [eraseInternalEvents_append, hq0, hq]; rfl

/-- Any `isSyncCallSite (LiftVertical.project p)` state (excluding degenerate
`caughtCall (.recvWait | .recvWaitForever)`) satisfies the `hblock` precondition of
`liftSsaExt_step_drain_of_quiet_closed`. -/
theorem isSyncCallSite_project_hblock
    {p : LiftSsaExt.Program} {s : FullMachine.State World}
    (hcall : isSyncCallSite (LiftVertical.project p) s)
    (hnoExtCaught : match p.fetch s.frame.point with
      | some (.reference (.ext (.caughtCall _ _))) => False
      | some (.caughtCall (.recvWait _ _) _)
      | some (.caughtCall (.recvWaitForever _) _) => False
      | _ => True) :
    match p.fetch s.frame.point with
    | some (.reference (.prim pb)) => isNonMailboxPrim pb.op
    | some (.reference (.control (.recvWait _ _)))
    | some (.reference (.control (.recvWaitForever _))) => False
    | some (.reference (.control _)) => True
    | some (.reference (.ext _)) => False
    | some (.primitive op _ _ _) => isNonMailboxLiftPrim op
    | some (.caughtPrimitive op _ _ _) => isNonMailboxLiftPrim op
    | some (.caughtCall (.recvWait _ _) _)
    | some (.caughtCall (.recvWaitForever _) _) => False
    | some (.caughtCall _ _) => True
    | some (.select _ _ _ _) => True
    | some (.landing _ _) => True
    | _ => False := by
  unfold RouteB.Checker.CutWhole.isSyncCallSite at hcall
  cases p with
  | reference code =>
    simp only [LiftVertical.project, FullMachine.State.currentModule] at hcall
    simp only [LiftSsaExt.Program.fetch, FullMachine.State.currentModule] at hnoExtCaught ⊢
    cases hb : (code.blocks s.frame.point.modAtom)[s.frame.point.pc]? with
    | none => rw [hb] at hcall; exact absurd hcall id
    | some blk =>
      rw [hb] at hcall hnoExtCaught
      cases blk with
      | prim pb =>
        cases pb with | mk op _ _ _ => cases op <;> simp_all [isNonMailboxPrim]
      | control c =>
        cases c <;> simp_all
      | ext e =>
        cases e <;> simp_all
  | extended tables blocks =>
    simp only [LiftVertical.project, Array.getElem?_mapIdx, FullMachine.State.currentModule] at hcall
    simp only [LiftSsaExt.Program.fetch, FullMachine.State.currentModule] at hnoExtCaught ⊢
    cases hb : (blocks s.frame.point.modAtom)[s.frame.point.pc]? with
    | none => rw [hb] at hcall; exact absurd hcall id
    | some raw =>
      simp only [hb, Option.map_some] at hcall hnoExtCaught ⊢
      dsimp only [LiftVertical.projectRow, LiftVertical.rowOf] at hcall
      cases raw with
      | reference r =>
        simp only [LiftVertical.lowerBlock, Option.getD_some] at hcall
        cases r with
        | prim pb =>
          cases pb with | mk op _ _ _ => cases op <;> simp_all [isNonMailboxPrim]
        | control c =>
          cases c <;> simp_all
        | ext e =>
          cases e <;> simp_all
      | primitive op args writes fail =>
        cases op with
        | reference old =>
          cases old <;>
            simp_all [LiftVertical.lowerBlock, CoreToFullSsa.lowerPrimitive, CoreToFullSsa.toExt,
              isNonMailboxLiftPrim, isNonMailboxPrim]
        | raise kind =>
          simp only [LiftVertical.lowerBlock, CoreToFullSsa.lowerPrimitive, CoreToFullSsa.toExt,
            Option.getD_some] at hcall
          split at hcall <;> simp_all [isNonMailboxLiftPrim]
        | _ =>
          simp_all [LiftVertical.lowerBlock, CoreToFullSsa.lowerPrimitive, CoreToFullSsa.toExt]
      | caughtPrimitive op args writes handler =>
        simp_all [LiftVertical.lowerBlock, LiftVertical.extRow]
      | caughtCall call handler =>
        cases call <;> simp_all
      | select kind operand cases fallback =>
        simp
      | landing _ _ =>
        simp_all [LiftVertical.lowerBlock, LiftVertical.extRow]
      | recvPeek _ _ =>
        simp_all [LiftVertical.lowerBlock, LiftVertical.extRow]
      | recvWait _ _ =>
        cases hres : LiftVertical.resumeOf (blocks s.frame.point.modAtom)[s.frame.point.pc + 1]? <;>
          simp [LiftVertical.lowerBlock, LiftVertical.extRow, hres] at hcall
      | recvWaitForever =>
        cases hres : LiftVertical.resumeOf (blocks s.frame.point.modAtom)[s.frame.point.pc + 1]? <;>
          simp [LiftVertical.lowerBlock, LiftVertical.extRow, hres] at hcall

/-- **Every quiet `LiftSsaExt.step` at `isSyncCallSite (LiftVertical.project p)` commutes
unconditionally with `drainState` and preserves `process.pid` and `process.world`.** -/
theorem isSyncCallSite_project_drain_of_quiet
    {runtime : Runtime World} {p : LiftSsaExt.Program}
    {s s' : FullMachine.State World} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hcall : isSyncCallSite (LiftVertical.project p) s)
    (hnoExtCaught : match p.fetch s.frame.point with
      | some (.reference (.ext (.caughtCall _ _))) => False
      | some (.caughtCall (.recvWait _ _) _)
      | some (.caughtCall (.recvWaitForever _) _) => False
      | _ => True)
    (hq : eraseInternalEvents ev = [])
    (hnext : LiftSsaExt.step runtime p s = .next ev s') :
    LiftSsaExt.step runtime p (drainState s pending w') =
      .next ev (drainState s' pending w') ∧
    s'.process.pid = s.process.pid ∧
    s'.process.world = s.process.world :=
  liftSsaExt_step_drain_of_quiet_closed (isSyncCallSite_project_hblock hcall hnoExtCaught) hq hnext

/-- **Every quiet `LiftSsaExt.step` at any `AtSyncChain (LiftVertical.project p)` state (either an
erasable check block or the terminal `isSyncCallSite`) commutes unconditionally with `drainState`
and preserves `process.pid` and `process.world`.** -/
theorem atSyncChain_liftSsaExt_drain_of_quiet
    {runtime : Runtime World} {p : LiftSsaExt.Program}
    {s s' : FullMachine.State World} {ev : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hc : AtSyncChain (LiftVertical.project p) s.currentModule s.frame.point.pc)
    (hnoExtCaught : match p.fetch s.frame.point with
      | some (.reference (.ext (.caughtCall _ _))) => False
      | some (.caughtCall (.recvWait _ _) _)
      | some (.caughtCall (.recvWaitForever _) _) => False
      | _ => True)
    (hq : eraseInternalEvents ev = [])
    (hnext : LiftSsaExt.step runtime p s = .next ev s') :
    LiftSsaExt.step runtime p (drainState s pending w') =
      .next ev (drainState s' pending w') ∧
    s'.process.pid = s.process.pid ∧
    s'.process.world = s.process.world := by
  cases hc with
  | @call pc hcall =>
    have hcs : isSyncCallSite (LiftVertical.project p) s := by
      unfold RouteB.Checker.CutWhole.isSyncCallSite
      cases hblk : ((LiftVertical.project p).blocks s.currentModule)[s.frame.point.pc]? with
      | none => rw [hblk] at hcall; exact absurd hcall id
      | some blk =>
        rw [hblk] at hcall
        cases blk with
        | prim pb => cases pb with | mk op _ _ _ => cases op <;> exact hcall
        | control c => cases c <;> exact hcall
        | ext e => cases e <;> exact hcall
    exact isSyncCallSite_project_drain_of_quiet hcs hnoExtCaught hq hnext
  | @check pc blk hblk her _ =>
    have h0 := erasableCheck_of_project her hblk
    cases p with
    | reference code =>
      obtain ⟨tr0, s1, hs1, hs1D, _, hpid0, hworld0, _, _⟩ :=
        erasableCheck_fullSsa_drain (s := s) h0 her pending w'
      change FullSsa.step runtime code s = .next ev s' at hnext
      change FullSsa.step runtime code s = .next tr0 s1 at hs1
      rw [hnext] at hs1; cases hs1
      exact ⟨hs1D, hpid0, hworld0⟩
    | extended tables blocks =>
      rcases h0 with href | ⟨words, rfl, hprim⟩
      · obtain ⟨tr0, s1, hs1, hs1D, _, hpid0, hworld0, _, _⟩ :=
          erasableCheck_liftSsaExt_drain (p := .extended tables blocks) (s := s) her href pending w'
        rw [hnext] at hs1; cases hs1
        exact ⟨hs1D, hpid0, hworld0⟩
      · have hs1 : LiftSsaExt.step runtime (.extended tables blocks) s =
            .next [.evGcSafepoint words] s.advance := by
          simp [LiftSsaExt.step, hprim, LiftSsaExt.exec]; rfl
        have hs1D : LiftSsaExt.step runtime (.extended tables blocks) (drainState s pending w') =
            .next [.evGcSafepoint words] (drainState s.advance pending w') := by
          have hprimD : (blocks (drainState s pending w').currentModule)[
              (drainState s pending w').frame.point.pc]? =
              some (.primitive (.reference (.gcSafepoint words)) [] [] none) := hprim
          simp [LiftSsaExt.step, hprimD, LiftSsaExt.exec]; rfl
        rw [hnext] at hs1; cases hs1
        exact ⟨hs1D, rfl, rfl⟩

/-- Stepping an `AtSyncChain.check` block in `LiftSsaExt.step` preserves `AtSyncChain` (moving from
`pc` to `pc + 1` in the same module) and commutes unconditionally with `drainState`. -/
theorem atSyncChain_liftSsaExt_check_step
    {runtime : Runtime World} {p : LiftSsaExt.Program}
    {s s' : FullMachine.State World} {ev : Trace}
    {blk : FullSsa.Block}
    (hblk : ((LiftVertical.project p).blocks s.currentModule)[s.frame.point.pc]? = some blk)
    (her : Sim.SsaToMach.LowerRtReductionTrace.ErasableCheck blk)
    (hnextChain : AtSyncChain (LiftVertical.project p) s.currentModule (s.frame.point.pc + 1))
    (hnext : LiftSsaExt.step runtime p s = .next ev s') :
    AtSyncChain (LiftVertical.project p) s'.currentModule s'.frame.point.pc ∧
    eraseInternalEvents ev = [] ∧
    s'.process.pid = s.process.pid ∧
    s'.process.world = s.process.world ∧
    ∀ pending w',
      LiftSsaExt.step runtime p (drainState s pending w') = .next ev (drainState s' pending w') := by
  have h0 := erasableCheck_of_project her hblk
  cases p with
  | reference code =>
    obtain ⟨tr0, s1, hs1, _, hq0, hpid0, hworld0, hmod1, hpc1⟩ :=
      erasableCheck_fullSsa_drain (s := s) h0 her [] s.process.world
    change FullSsa.step runtime code s = .next ev s' at hnext
    change FullSsa.step runtime code s = .next tr0 s1 at hs1
    rw [hnext] at hs1; cases hs1
    refine ⟨by rwa [hmod1, hpc1], hq0, hpid0, hworld0, fun pending w' => ?_⟩
    obtain ⟨tr1, s2, hs2, hs2D, _, _, _, _, _⟩ :=
      erasableCheck_fullSsa_drain (s := s) h0 her pending w'
    change FullSsa.step runtime code s = .next tr1 s2 at hs2
    rw [hnext] at hs2; cases hs2
    exact hs2D
  | extended tables blocks =>
    rcases h0 with href | ⟨words, rfl, hprim⟩
    · obtain ⟨tr0, s1, hs1, _, hq0, hpid0, hworld0, hmod1, hpc1⟩ :=
        erasableCheck_liftSsaExt_drain (p := .extended tables blocks) (s := s) her href [] s.process.world
      rw [hnext] at hs1; cases hs1
      refine ⟨by rwa [hmod1, hpc1], hq0, hpid0, hworld0, fun pending w' => ?_⟩
      obtain ⟨tr1, s2, hs2, hs2D, _, _, _, _, _⟩ :=
        erasableCheck_liftSsaExt_drain (p := .extended tables blocks) (s := s) her href pending w'
      rw [hnext] at hs2; cases hs2
      exact hs2D
    · have hs1 : LiftSsaExt.step runtime (.extended tables blocks) s =
          .next [.evGcSafepoint words] s.advance := by
        simp [LiftSsaExt.step, hprim, LiftSsaExt.exec]; rfl
      rw [hnext] at hs1; cases hs1
      refine ⟨hnextChain, by simp [eraseInternalEvents], rfl, rfl, fun pending w' => ?_⟩
      have hprimD : (blocks (drainState s pending w').currentModule)[
          (drainState s pending w').frame.point.pc]? =
          some (.primitive (.reference (.gcSafepoint words)) [] [] none) := hprim
      simp [LiftSsaExt.step, hprimD, LiftSsaExt.exec]; rfl

/-- **Any `Segment` of `resumeStep (LiftSsaExt.step runtime p)` starting at an `AtSyncChain`
splits cleanly into a drained quiet check prefix landing either at the end `t'` (still in
`AtSyncChain`) or at an `isSyncCallSite (LiftVertical.project p)` mid-segment** — with ZERO
`htgtBlock` or `htgtNotBlk` hypothesis! -/
theorem atSyncChain_segment_prefix_to_call_drain
    {runtime : Runtime World} {p : LiftSsaExt.Program}
    {t t' : FullMachine.State World} {k : Nat} {raw : Trace}
    (hseg : Opt.FullPassSound.Segment (resumeStep (LiftSsaExt.step runtime p)) t k raw t')
    (hc : AtSyncChain (LiftVertical.project p) t.currentModule t.frame.point.pc) :
    (k = 0 ∧ raw = [] ∧ t' = t ∧ AtSyncChain (LiftVertical.project p) t.currentModule t.frame.point.pc) ∨
    ∃ (k1 k2 : Nat) (tr1 tr2 : Trace) (m : FullMachine.State World),
      k1 + k2 = k ∧
      tr1 ++ tr2 = raw ∧
      eraseInternalEvents tr1 = [] ∧
      Opt.FullPassSound.Segment (resumeStep (LiftSsaExt.step runtime p)) t k1 tr1 m ∧
      (∀ pending w',
        Opt.FullPassSound.Segment (resumeStep (LiftSsaExt.step runtime p))
          (drainState t pending w') k1 tr1 (drainState m pending w')) ∧
      Opt.FullPassSound.Segment (resumeStep (LiftSsaExt.step runtime p)) m k2 tr2 t' ∧
      m.process.pid = t.process.pid ∧
      m.process.world = t.process.world ∧
      (isSyncCallSite (LiftVertical.project p) m ∨
        (k2 = 0 ∧ tr2 = [] ∧ m = t' ∧
          AtSyncChain (LiftVertical.project p) m.currentModule m.frame.point.pc)) := by
  induction hseg with
  | nil t => exact Or.inl ⟨rfl, rfl, rfl, hc⟩
  | @cons a head b n tail t' hstep hrest ih =>
    cases hc with
    | @call pc hcall =>
      have hcs : isSyncCallSite (LiftVertical.project p) a := by
        unfold RouteB.Checker.CutWhole.isSyncCallSite
        cases hblk : ((LiftVertical.project p).blocks a.currentModule)[a.frame.point.pc]? with
        | none => rw [hblk] at hcall; exact absurd hcall id
        | some blk =>
          rw [hblk] at hcall
          cases blk with
          | prim pb => cases pb with | mk op _ _ _ => cases op <;> exact hcall
          | control ct => cases ct <;> exact hcall
          | ext e => cases e <;> exact hcall
      exact Or.inr ⟨0, n + 1, [], head ++ tail, a, by omega, rfl, rfl,
        .nil a, fun _ _ => .nil _, .cons hstep hrest, rfl, rfl, Or.inl hcs⟩
    | @check pc blk hblk her hnextChain =>
      have hrawStep : LiftSsaExt.step runtime p a = .next head b := by
        unfold resumeStep at hstep
        cases hs : LiftSsaExt.step runtime p a with
        | next ev' b' =>
          rw [hs] at hstep; simp only [TracedStep.next.injEq] at hstep
          obtain ⟨rfl, rfl⟩ := hstep; rfl
        | blocked ev' b' =>
          have h0 := erasableCheck_of_project her hblk
          cases p with
          | reference code =>
            obtain ⟨_, _, hs1, _, _, _, _, _, _⟩ :=
              erasableCheck_fullSsa_drain (runtime := runtime) (s := a) h0 her [] a.process.world
            change FullSsa.step runtime code a = .blocked ev' b' at hs
            rw [hs] at hs1; cases hs1
          | extended tables blocks =>
            rcases h0 with href | ⟨words, rfl, hprim⟩
            · obtain ⟨_, _, hs1, _, _, _, _, _, _⟩ :=
                erasableCheck_liftSsaExt_drain (p := .extended tables blocks) (s := a) her href [] a.process.world
              rw [hs] at hs1; cases hs1
            · have hs1 : LiftSsaExt.step runtime (.extended tables blocks) a =
                  .next [.evGcSafepoint words] a.advance := by
                simp [LiftSsaExt.step, hprim, LiftSsaExt.exec]; rfl
              rw [hs] at hs1; cases hs1
        | done _ _ => rw [hs] at hstep; cases hstep
        | stuck => rw [hs] at hstep; cases hstep
      obtain ⟨hcb, hqHead, hpidB, hworldB, hdrainB⟩ :=
        atSyncChain_liftSsaExt_check_step hblk her hnextChain hrawStep
      have hstepD : ∀ pending w',
          resumeStep (LiftSsaExt.step runtime p) (drainState a pending w') =
            .next head (drainState b pending w') := fun pending w' => by
        simp [resumeStep, hdrainB pending w']
      rcases ih hcb with ⟨rfl, rfl, rfl, hcb'⟩ |
        ⟨k1, k2, tr1, tr2, m, hkEq, htrEq, htr1Q, hseg1, hseg1D, hseg2, hpM, hwM, hend⟩
      · exact Or.inr ⟨1, 0, head, [], t', by omega, by simp, by simpa using hqHead,
          by simpa using Opt.FullPassSound.Segment.cons hstep (.nil t'),
          fun pending w' => by simpa using Opt.FullPassSound.Segment.cons (hstepD pending w') (.nil _),
          .nil t', hpidB, hworldB, Or.inr ⟨rfl, rfl, rfl, hcb'⟩⟩
      · exact Or.inr ⟨k1 + 1, k2, head ++ tr1, tr2, m, by omega,
          by rw [List.append_assoc, htrEq],
          by rw [eraseInternalEvents_append, hqHead, htr1Q]; rfl,
          .cons hstep hseg1, fun pending w' => .cons (hstepD pending w') (hseg1D pending w'),
          hseg2, hpM.trans hpidB, hwM.trans hworldB, hend⟩

/-- **A `LandingPrefixAt` commutes identically with `drainState`** (exact same `events` and
`drainState finish pending w'`), proving the boot pair `(start, booted)` drains cleanly to
`(drainState start, drainState landed)`. -/
theorem landingPrefixAt_drain_segment
    {program : LiftSsaExt.Program} {frame final : Frame} {count : Nat}
    (path : LiftMixed.LandingPrefixAt program frame final count)
    (runtime : Runtime World) (state : FullMachine.State World)
    (hframe : state.frame = frame) (pending : List (Bool × FullVal)) (w' : World) :
    ∃ events finish,
      Opt.FullPassSound.Segment (LiftSsaExt.step runtime program) state count events finish ∧
      Opt.FullPassSound.Segment (LiftSsaExt.step runtime program)
        (drainState state pending w') count events (drainState finish pending w') ∧
      eraseInternalEvents events = [] ∧
      finish.frame = final ∧
      finish.stack = state.stack ∧
      finish.process = { state.process with reds := finish.process.reds } := by
  induction path generalizing state with
  | done => exact ⟨[], state, .nil _, .nil _, rfl, hframe, rfl, by cases state; rfl⟩
  | @check frame final cost count fetched rest ih =>
    have atCheck : program.fetch state.frame.point =
        some (.reference (.control (.checkReductions cost))) := by rwa [hframe]
    have atCheckD : program.fetch (drainState state pending w').frame.point =
        some (.reference (.control (.checkReductions cost))) := by
      simpa [drainState] using atCheck
    let arrived := (state.charge runtime cost).2.advance
    have first : LiftSsaExt.step runtime program state =
        .next (state.charge runtime cost).1 arrived := by
      rw [LiftSsaExt.step_of_fetch runtime program state atCheck]; rfl
    have firstD : LiftSsaExt.step runtime program (drainState state pending w') =
        .next (state.charge runtime cost).1 (drainState arrived pending w') := by
      rw [LiftSsaExt.step_of_fetch runtime program (drainState state pending w') atCheckD]
      simp [arrived, LiftSsaExt.exec, FullSsa.exec, FullSsa.execTerm]
      exact ⟨rfl, rfl⟩
    have frameAt : arrived.frame =
        { frame with point := { frame.point with pc := frame.point.pc + 1 } } := by
      change state.advance.frame = _
      rw [FullMachine.State.advance, FullMachine.State.atPc, hframe]
    obtain ⟨tail, finish, steps, stepsD, silent, placed, stack, proc⟩ := ih arrived frameAt
    refine ⟨_, finish, .cons first steps, .cons firstD stepsD, ?_, placed, stack, proc⟩
    rw [eraseInternalEvents_append, silent]
    simp only [FullMachine.State.charge, Spec.charge]
    split <;> rfl
  | @safepoint frame final words count fetched rest ih =>
    have atSp : program.fetch state.frame.point =
        some (.reference (.prim ⟨.gcSafepoint words, [], [], none⟩)) := by rwa [hframe]
    have atSpD : program.fetch (drainState state pending w').frame.point =
        some (.reference (.prim ⟨.gcSafepoint words, [], [], none⟩)) := by
      simpa [drainState] using atSp
    have first : LiftSsaExt.step runtime program state =
        .next [.evGcSafepoint words] state.advance := by
      rw [LiftSsaExt.step_of_fetch runtime program state atSp]
      simp [LiftSsaExt.exec, FullSsa.exec, FullSsa.execPrim, Prim.eval,
        FullSsa.bindResults, FullMachine.State.advance, FullMachine.State.withRegs,
        FullMachine.State.atPc]
    have firstD : LiftSsaExt.step runtime program (drainState state pending w') =
        .next [.evGcSafepoint words] (drainState state.advance pending w') := by
      rw [LiftSsaExt.step_of_fetch runtime program (drainState state pending w') atSpD]
      simp [LiftSsaExt.exec, FullSsa.exec, FullSsa.execPrim, Prim.eval,
        FullSsa.bindResults, drainState, FullMachine.State.advance, FullMachine.State.withRegs,
        FullMachine.State.atPc]
    have frameAt : state.advance.frame =
        { frame with point := { frame.point with pc := frame.point.pc + 1 } } := by
      rw [FullMachine.State.advance, FullMachine.State.atPc, hframe]
    obtain ⟨tail, finish, steps, stepsD, silent, placed, stack, proc⟩ := ih state.advance frameAt
    exact ⟨_, finish, .cons first steps, .cons firstD stepsD,
      by rw [eraseInternalEvents_append, silent]; rfl, placed, stack, proc⟩
  | @jump frame final edge writes count fetched arguments rest ih =>
    have atJump : program.fetch state.frame.point =
        some (.reference (.control (.condBr (.constant (.bool true)) edge edge))) := by
      rwa [hframe]
    have atJumpD : program.fetch (drainState state pending w').frame.point =
        some (.reference (.control (.condBr (.constant (.bool true)) edge edge))) := by
      simpa [drainState] using atJump
    let passed := state.withRegs
      (writes.foldl (fun regs (slot, value) => regs.write slot value) state.frame.regs)
    have read : edge.arguments.mapM (fun (slot, operand) =>
        (operand.read state.frame.regs).map (slot, ·)) = some writes := by rwa [hframe]
    have jumped : LiftSsaExt.step runtime program state = FullMachine.jump runtime passed edge.target := by
      rw [LiftSsaExt.step_of_fetch runtime program state atJump]
      change FullSsa.execEdge runtime state edge = _
      unfold FullSsa.execEdge; rw [read]
    have jumpedD : LiftSsaExt.step runtime program (drainState state pending w') =
        FullMachine.jump runtime (drainState passed pending w') edge.target := by
      rw [LiftSsaExt.step_of_fetch runtime program (drainState state pending w') atJumpD]
      change FullSsa.execEdge runtime (drainState state pending w') edge = _
      unfold FullSsa.execEdge
      have readD : edge.arguments.mapM (fun (slot, operand) =>
          (operand.read (drainState state pending w').frame.regs).map (slot, ·)) = some writes := by
        simpa [drainState] using read
      rw [readD]; rfl
    have hjp : ∃ events arrived,
        FullMachine.jump runtime passed edge.target = .next events arrived ∧
        FullMachine.jump runtime (drainState passed pending w') edge.target =
          .next events (drainState arrived pending w') ∧
        eraseInternalEvents events = [] ∧
        arrived.frame = (passed.atPc edge.target).frame ∧
        arrived.stack = passed.stack ∧
        arrived.process = { passed.process with reds := arrived.process.reds } := by
      unfold FullMachine.jump
      by_cases hle : edge.target ≤ passed.frame.point.pc
      · have hleD : edge.target ≤ (drainState passed pending w').frame.point.pc := by
          simpa [drainState] using hle
        rw [if_pos hle, if_pos hleD]
        exact ⟨(passed.charge runtime 1).1, (passed.charge runtime 1).2.atPc edge.target,
          rfl, rfl, by simp only [FullMachine.State.charge, Spec.charge]; split <;> rfl,
          rfl, rfl, rfl⟩
      · have hleD : ¬ edge.target ≤ (drainState passed pending w').frame.point.pc := by
          simpa [drainState] using hle
        rw [if_neg hle, if_neg hleD]
        exact ⟨[], passed.atPc edge.target, rfl, rfl, rfl, rfl, rfl, by cases passed; rfl⟩
    obtain ⟨events, arrived, ran, ranD, erased, frameAt, stack, proc⟩ := hjp
    have actual : arrived.frame = { frame with
        point := { frame.point with pc := edge.target }
        regs := writes.foldl (fun regs (slot, value) => regs.write slot value) frame.regs } := by
      rw [frameAt]; simp only [passed, FullMachine.State.withRegs, FullMachine.State.atPc, hframe]
    obtain ⟨tail, finish, steps, stepsD, silent, placed, saved, outcome⟩ := ih arrived actual
    refine ⟨events ++ tail, finish, .cons (jumped.trans ran) steps,
      .cons (jumpedD.trans ranD) stepsD,
      by rw [eraseInternalEvents_append, erased, silent, List.nil_append],
      placed, saved.trans stack, by rw [outcome, proc]; rfl⟩

/-- **Callee entry landing prefix that also commutes identically with `drainState`.** -/
theorem agree_of_callee_drain {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram}
    [LiftMixed.ProgOf core] {lifted : LiftSsaExt.Program} {source target : Point}
    {args : List FullVal} (process : Process World)
    (entered : LiftMixed.CalleeEntry core lifted
      ⟨source, fun i => args[i]?, [], none⟩ ⟨target, fun i => args[i]?, [], none⟩) :
    ∃ count events landed,
      Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted)
        (FullMachine.State.initial target process args) count events landed ∧
      (∀ pending w',
        Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted)
          (drainState (FullMachine.State.initial target process args) pending w')
          count events (drainState landed pending w')) ∧
      eraseInternalEvents events = [] ∧
      LiftMixed.StatesAgree core lifted (FullMachine.State.initial source process args) landed := by
  obtain ⟨body, count, path, paired, -⟩ := entered
  obtain ⟨events, landed, steps, stepsD0, quiet, frameEq, stackEq, processEq⟩ :=
    landingPrefixAt_drain_segment path runtime (FullMachine.State.initial target process args) rfl
      [] process.world
  refine ⟨count, events, landed, steps, ?_, quiet, ⟨?_, ?_, ?_⟩⟩
  · intro pending w'
    obtain ⟨events', landed', steps', stepsD, _, _, _, _⟩ :=
      landingPrefixAt_drain_segment path runtime (FullMachine.State.initial target process args) rfl
        pending w'
    obtain ⟨heq, rfl⟩ := segment_unique' steps steps'
    subst heq
    exact stepsD
  · rw [frameEq]
    rcases paired with site | pending
    · exact .inl site
    · exact .inr (.inr (.inl pending))
  · rw [stackEq]; exact .nil
  · rw [processEq]; rfl

/-- **`StatesAgree` boot pair `(start, booted)` drains cleanly into `QuietCloseRel`**
whenever the landing prefix commutes with `drainState`. -/
theorem boot_pair_quietCloseRel_drain
    {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {folded : LiftGuard.SourceProgram} {lifted : LiftSsaExt.Program}
    {start booted landed : FullMachine.State World}
    {count : Nat} {prefixEvents : Trace}
    (prefixSeg : Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted)
      booted count prefixEvents landed)
    (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted)
      booted prefixEvents landed)
    (quiet : eraseInternalEvents prefixEvents = [])
    (covered : JoinedCoveredSync runtime commutes drainPrefix core folded lifted start landed
      (fun a b => LiftMixed.StatesAgree core lifted a b ∨
        LiftReceiveWait.WaitPair runtime folded lifted core a b))
    (hinitAgree : LiftMixed.StatesAgree core lifted start landed)
    {pending : List (Bool × FullVal)} {w' : World}
    (prefixSegD : Opt.FullPassSound.Segment (LiftSsaExt.step runtime lifted)
      (drainState booted pending w') count prefixEvents (drainState landed pending w'))
    (hsync : SyncStep runtime start.process.pid commutes drainPrefix start.process.world pending w') :
    QuietCloseRel (resumeStep (LiftSsaExt.step runtime lifted))
      (resumableSyncOf prefixSteps quiet covered).simulation.related
      (drainState booted pending w') (drainState start pending w') := by
  have hsyncT : SyncStep runtime landed.process.pid commutes drainPrefix landed.process.world pending w' := by
    rw [← statesAgree_pid_eq hinitAgree, ← statesAgree_world_eq hinitAgree]
    exact hsync
  let rc := resumableSyncOf prefixSteps quiet covered
  let entry' : rc.Entry (drainState start pending w') (drainState landed pending w') :=
    ⟨.drain .refl hsync, pairsSync_drain_agree hinitAgree .refl hsyncT⟩
  exact ⟨count, drainState landed pending w', prefixEvents,
    segment_resumeStep_of_segment prefixSegD, quiet, (rc.hop entry').initial⟩

/-- **`.removeMessage` never produces a quiet `.values` or `.failed` result** (it either emits
`[.evRecv pid msg]` or returns `.malformed`). -/
theorem prim_eval_removeMessage_not_quiet
    {runtime : Runtime World} {caller : Nat} {proc proc' : Process World}
    {args : List FullVal} {defs : List FullVal} {exc : Exception} {tr : Trace}
    (hq : eraseInternalEvents tr = []) :
    Prim.eval runtime caller proc .removeMessage args ≠ .values defs proc' tr ∧
    Prim.eval runtime caller proc .removeMessage args ≠ .failed exc proc' tr := by
  constructor
  · intro h
    cases args with
    | nil =>
      simp only [Prim.eval] at h
      cases hrem : proc.mailbox.remove with
      | none => simp [hrem] at h
      | some pair =>
        rcases pair with ⟨msg, mbox⟩
        simp [hrem] at h
        obtain ⟨_, _, rfl⟩ := h
        simp [eraseInternalEvents] at hq
    | cons _ _ => simp [Prim.eval] at h
  · intro h
    cases args with
    | nil =>
      simp only [Prim.eval] at h
      cases hrem : proc.mailbox.remove with
      | none => simp [hrem] at h
      | some pair => rcases pair with ⟨msg, mbox⟩; simp [hrem] at h
    | cons _ _ => simp [Prim.eval] at h

/-- **`.send` never produces a quiet `.values` result** (it always emits `[.evSend pid dst msg]`). -/
theorem prim_eval_send_values_not_quiet
    {runtime : Runtime World} {caller : Nat} {proc proc' : Process World}
    {args : List FullVal} {defs : List FullVal} {tr : Trace}
    (hq : eraseInternalEvents tr = []) :
    Prim.eval runtime caller proc .send args ≠ .values defs proc' tr := by
  intro h
  cases args with
  | nil => simp [Prim.eval] at h
  | cons dst rest =>
    cases rest with
    | nil => simp [Prim.eval] at h
    | cons msg rest' =>
      cases rest' with
      | cons _ _ => simp [Prim.eval] at h
      | nil =>
        simp only [Prim.eval] at h
        cases hs : runtime.send proc.world proc.pid dst msg with
        | mk res w =>
          cases res with
          | returned _ =>
            simp [hs] at h
            obtain ⟨_, _, rfl⟩ := h
            simp [eraseInternalEvents] at hq
          | raised _ => simp [hs] at h

/-- **`.values` quiet `drainProc` commutation for 6 of the 9 mailbox primitives**
(`.recvMarkerBind`, `.recvMarkerUse`, `.recvMarkerClear`, `.recvNext`, `.recvTimeout`,
and `.removeMessage` vacuously). -/
theorem prim_eval_mailbox_quiet_drain_6
    {runtime : Runtime World} {caller : Nat} {proc proc' : Process World}
    {op : Prim} {args : List FullVal} {defs : List FullVal} {tr : Trace}
    {pending : List (Bool × FullVal)} {w' : World}
    (hop : op = .recvMarkerBind ∨ op = .recvMarkerUse ∨ op = .recvMarkerClear ∨
      op = .recvNext ∨ op = .recvTimeout ∨ op = .removeMessage)
    (hq : eraseInternalEvents tr = [])
    (h : Prim.eval runtime caller proc op args = .values defs proc' tr) :
    Prim.eval runtime caller (drainProc proc pending w') op args =
      .values defs (drainProc proc' pending w') tr ∧
    proc'.pid = proc.pid ∧ proc'.world = proc.world := by
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prim_eval_mailbox_quiet_drain (Or.inl rfl) h
  · exact prim_eval_mailbox_quiet_drain (Or.inr (Or.inl rfl)) h
  · exact prim_eval_mailbox_quiet_drain (Or.inr (Or.inr (Or.inl rfl))) h
  · exact prim_eval_mailbox_quiet_drain (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h
  · exact prim_eval_mailbox_quiet_drain (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) h
  · exact absurd h (prim_eval_removeMessage_not_quiet hq).1

end BeamcProofs.Top.CutEndToEndSync
