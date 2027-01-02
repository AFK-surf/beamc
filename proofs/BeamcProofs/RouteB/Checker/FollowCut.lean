import BeamcProofs.RouteB.Checker.FollowStub
import BeamcProofs.RouteB.Checker.StepsOwedCut

/-!
# Every CUT run of the whole program is followed (`Wall 1 A2`, Fable/Lead Option A)

`FollowCut` wraps `CutWholeSync.WholeObligationsCut` and `StepsOwedCut.StepsOweCut` into:
- `lowCut`: the relational source step (`CutCompose.low = .next` or explicit silent `SyncStep`
  with `Trace = []` and explicit `drainPrefix`);
- `FollowedCut`: a CUT run followed by `wholeCheckedCut`;
- `whole_of_cut`: `WholeObligationsCut` at `StackR`;
- `BoundariesCut` and `FollowedCut.boundariesCut`: relational analogue of `Boundaries`,
  connecting `WholeObligationsCut` directly to `lowCut` (`RelSeg lowCut`) without pretending
  `SyncStep` is a deterministic `StepFn`.
-/

namespace BeamcProofs.RouteB.Checker.FollowCut

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeBoot (BootX)
open BeamcProofs.RouteB.Checker.CutWholeBootRun
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.CutWholeSync
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.FollowRun
open BeamcProofs.RouteB.Checker.FollowStub
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.RunProph
open BeamcProofs.RouteB.Checker.StackRun
open BeamcProofs.RouteB.Checker.StepsOwedCut
open BeamcProofs.RouteB.Checker.StubBounds (StubLike)
open BeamcProofs.RouteB.Checker.WalkReach (AbsorbedAt)
open BeamcProofs.RouteB.Checker.WholeRun
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}

/-- **The relational source step for the CUT route**:
identical to `CutCompose.low runtime code s = .next e s'` plus explicit silent `SyncStep`
at `isSyncCallSite` with `Trace = []` and explicit `drainPrefix`. -/
def lowCut (runtime : Runtime World) (f0Adm : Nat → Nat → Nat → Prop)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (code : FullSsa.Program) (s : State World) (e : Trace) (s' : State World) : Prop :=
  CutCompose.low runtime code s = .next e s' ∨
    (isSyncCallSite code s ∧ e = [] ∧ ∃ pending w',
      SyncStep runtime s.process.pid f0Adm drainPrefix s.process.world pending w' ∧
      s' = { s with process := { s.process with
          world := w'
          mailbox := BeamcProofs.CertCheck.WorldAhead.enqueueAll s.process.mailbox pending } })

/-- Convert a `semWCut.SrcSteps` to a relational `RelSeg lowCut`. -/
theorem relSeg_lowCut_of_srcSteps
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {R : WRun P mabi} {s s' : State World} {tr : Trace}
    (h : (semWCut P mabi R drainPrefix).SrcSteps s tr s') :
    ∃ k, RelSeg (lowCut P.runtime P.prog.f0Adm drainPrefix P.code) s k tr s' := by
  let rec go : ∀ {a b : State World} {e : Trace},
      (semWCut P mabi R drainPrefix).SrcSteps a e b →
      ∃ k, RelSeg (lowCut P.runtime P.prog.f0Adm drainPrefix P.code) a k e b
    | _, _, _, .refl s => ⟨0, .nil s⟩
    | _, _, _, .step h1 rest =>
      let ⟨k, hk⟩ := go rest
      ⟨k + 1, .cons h1 hk⟩
  exact go h

/-- **A CUT run followed by `wholeCheckedCut`**, parameterized by explicit `drainPrefix`. -/
structure FollowedCut (P : WProg World) (mabi : MachEv.Abi)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    {s0 : MachEv.State World} (σ0 : State World) (τ : Traj (edgeW P mabi) s0) where
  cm : Nat → Nat → Aeneas.Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm
  ma : Nat → Nat → Aeneas.Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa
  pw : Nat → Nat → Aeneas.Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets
  B : Nat → Prop
  Cut : Nat × Nat → Prop
  E : Nat → Nat
  U : Nat → Prop
  Stack : List (Kont World) → State World → MachEv.State World → Prop
  cutB : ∀ x, Cut x → B x.1 ∧ x.2 ≤ E x.1
  cut0 : Cut (0, 0)
  start : ∃ x, RelI (wholeCheckedCut (withProph P cm ma pw) mabi (runOn P mabi τ cm ma pw B Cut E U) drainPrefix Stack)
    x σ0 (0, 0) ∧ oweW (withProph P cm ma pw) (CutDepth.cutOf x) σ0 (0, 0) = []
  obl : WholeObligationsCut (withProph P cm ma pw) mabi (runOn P mabi τ cm ma pw B Cut E U) drainPrefix
    (wholeCheckedCut (withProph P cm ma pw) mabi (runOn P mabi τ cm ma pw B Cut E U) drainPrefix Stack)

/-- **The whole-program CUT obligations of a run**, at `StackR`. -/
theorem whole_of_cut (R0 : Reads)
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {R : WRun P mabi} {row : MachEv.AbiRow} {sigs : Sigs} (S : ProgStat P mabi row sigs) (r : RunStat R)
    (cutE : ∀ x, R.Cut x → R.B x.1 ∧ x.2 ≤ R.E x.1)
    (start : ∀ g eC pin c σs (k : Nat × Nat), g < P.nfun → R.Cut k → CutStart P g eC pin c σs (R.T.st k.1) →
      StartFacts R g c pin k.1)
    (hW : StepWCut P mabi R drainPrefix (StackR P mabi R row)) (hL : StepL P mabi R (StackR P mabi R row))
    (ulens : ∀ L ∈ P.ulens, 0 < L) (hne : ∃ L, L ∈ P.ulens) :
    WholeObligationsCut P mabi R drainPrefix (wholeCheckedCut P mabi R drainPrefix (StackR P mabi R row)) := by
  refine cutPremises_of_traceCut P mabi R drainPrefix (StackR P mabi R row) S.trace
    (fun g p hg hp => desc_of mabi (S.facts g hg) (R.T.st 0) hp)
    (fun g p q i hg hp hq => det_of S hg (R.T.st 0) hp hq) cutE
    (fun g eC pin c σs k hg hk h π => start_of R0 S hg h (start g eC pin c σs k hg hk h) π)
    (fun g eC pin c σs σt hg h => leave_of S hg h) hW hL
    (unwStep_at_exc S r
      (fun _ _ K _ _ _ _ hstk hch => (hstk.1.2.1.2.2 K List.mem_cons_self).mp hch)
      (fun _ _ K _ _ _ _ hstk hch hl => by
        have := (hstk.1.2.1.2.2 K List.mem_cons_self).mpr hl
        rw [hch] at this; cases this))
    ulens hne ?_
  intro x σs k output final hrel hne he
  have hends := endsAtRunning_stackR (P := P) (mabi := mabi) (R := R) (row := row) fun L j σs' σt h => by
    rw [S.unw] at h
    exact unwW_running h
  have hbase : RelI (wholeChecked P mabi R (StackR P mabi R row)) x σs k := by
    cases x with
    | exit => exact absurd rfl hne
    | atCut c => exact WContractCut.to_base hrel
    | inPath c π i =>
      refine ⟨?_, hrel.2⟩
      have hinv : WInvCut P R drainPrefix (StackR P mabi R row) c π i σs k := hrel.1
      unfold WInvCut at hinv
      change WInv P R (StackR P mabi R row) c π i σs k
      unfold WInv
      revert hinv
      cases dec c with
      | none => exact id
      | some w =>
        cases w with
        | cut g c0 =>
          rintro ⟨k0, eC, pin, ks, h1, h2, h3, h4, h5, hs⟩
          exact ⟨k0, eC, pin, ks, h1, h2, h3, h4, h5, hs.toSafeFrom⟩
        | resume g c0 ch =>
          rintro ⟨k0, eC, pin, ks, h1, h2, h3, h4, h5, hs⟩
          exact ⟨k0, eC, pin, ks, h1, h2, h3, h4, h5, hs.toSafeFrom⟩
        | unwind L =>
          rintro ⟨h1, h2, h3, -⟩
          exact ⟨h1, h2, h3⟩
        | left g c0 ch b =>
          rintro ⟨k0, eC, pin, ks, h1, h2, h3, h4, h5, -⟩
          exact ⟨k0, eC, pin, ks, h1, h2, h3, h4, h5⟩
  obtain ⟨k', before, σs', last, seg, eu, eq⟩ := hends x σs k output final hbase hne he
  have liftSeg : ∀ {m : Nat} {a b : State World} {tr : Trace},
      RelSeg (stepEdge (CutCompose.low P.runtime P.code)) a m tr b →
      RelSeg (semWCut P mabi R drainPrefix).srcStep a m tr b := by
    intro m a b tr hs
    induction hs with
    | nil s => exact .nil s
    | cons h1 _ ih => exact .cons (.inl h1) ih
  exact ⟨k', before, σs', last, liftSeg seg, eu, eq⟩

/-- **What is asked of a CUT run `τ`**. -/
structure RunOwesCut
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (row : MachEv.AbiRow) (τ : Traj (edgeW P mabi) s0) : Prop where
  start : ∀ g, g < P.nfun → ∀ c : Nat, BeamcProofs.CertCheck.PendFreeStart.StartReads (P.X g) c
  smSound : ∀ g, g < P.nfun → ∀ c : Nat, BeamcProofs.CertCheck.CutWalk.SmSound (P.X g) c
  steps : StepsOweCut (selfRun τ) drainPrefix row
  abs : ∀ g, g < P.nfun → ∀ i, InLen τ.len (i + 1) → ¬ MacroBounds.B P τ.st (i + 1) → AbsorbedAt P τ.st g i
  stub : ∀ m, InLen τ.len m → InStub P τ.st m → ∃ op, opOf P (τ.st m) = some op ∧ StubLike op
  mem : ∀ m, InLen τ.len m → MemHere P.arch mabi P.prog (τ.st m)
  xret : ∀ i, InLen τ.len (i + 1) → Resolved P τ.st i → AtPacked P (τ.st i) →
    (τ.st (i + 1)).m.regs P.arch.retReg = P.prog.xret

/-- **Relational `Boundaries` for the CUT route** (against `lowCut` instead of a deterministic `StepFn`). -/
structure BoundariesCut {S World : Type} (edge : S → Trace → S → Prop)
    (ends : S → Trace → Final → Prop)
    (srcEdge : State World → Trace → State World → Prop)
    (srcEnds : State World → Trace → Final → Prop)
    {s0 : S} (σ0 : State World) (τ : Traj edge s0) where
  W : Type
  lt : W → W → Prop
  wf : WellFounded lt
  B : Nat → Prop
  rel : Nat → State World → Trace → W → Prop
  zero : B 0
  start : ∃ w, rel 0 σ0 [] w
  next : ∀ {k k' σ o w}, rel k σ o w → k < k' → B k' → (∀ j, k < j → j < k' → ¬ B j) →
    InLen τ.len k' →
    ∃ K tr σ' o' w', RelSeg srcEdge σ K tr σ' ∧ rel k' σ' o' w' ∧
      eraseInternalEvents (o ++ runEvents (fun i => τ.ev (k + i)) (k' - k)) =
        eraseInternalEvents (tr ++ o') ∧
      (K = 0 → lt w' w) ∧
      (eraseInternalEvents o ≠ [] → 0 < K →
        eraseInternalEvents o <+: eraseInternalEvents tr)
  realize : ∀ {k σ o w}, rel k σ o w →
    ∃ K tr σ', RelSeg srcEdge σ K tr σ' ∧
      (eraseInternalEvents o <+: eraseInternalEvents tr ∨
        ∃ last final, EndsUpTo srcEnds σ' last final ∧ eraseInternalEvents o <+: eraseInternalEvents (tr ++ last))
  endsAt : ∀ {k σ o w output final}, rel k σ o w → ends (τ.st k) output final →
    ∃ K tr σ' last', RelSeg srcEdge σ K tr σ' ∧ EndsUpTo srcEnds σ' last' final ∧
      eraseInternalEvents (tr ++ last') = eraseInternalEvents (o ++ output)

/-- **One hop of the CUT run**, with the source's relational path counted. -/
private theorem hop_path_cut
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {R : WRun P mabi} {C : Checked (semWCut P mabi R drainPrefix)}
    (ob : CutDepth.ObligationsD C (wdepthT R) (oweW P))
    (hlowFirst : ∀ {x : Idx} {σs : State World} {σt σt' : Nat × Nat} {ev : Trace},
      RelI C x σs σt →
      oweW P (CutDepth.cutOf x) σs σt ≠ [] →
      (semWCut P mabi R drainPrefix).tgtStep σt ev σt' →
      ∃ x' σs' evs,
        eraseInternalEvents (oweW P (CutDepth.cutOf x) σs σt ++ ev) =
          eraseInternalEvents (evs ++ oweW P (CutDepth.cutOf x') σs' σt') ∧
        RelI C x' σs' σt' ∧
        ((∃ (s1 : State World) (e es : Trace), CutCompose.low P.runtime P.code σs = .next e s1 ∧
            (semWCut P mabi R drainPrefix).SrcSteps s1 es σs' ∧ evs = List.append e es) ∨
          (σs' = σs ∧ evs = [] ∧
            CutDepth.LexLt (wdepthT R σt', C.μ x') (wdepthT R σt, C.μ x))))
    {x : Idx} {σ : State World}
    {t t' : Nat × Nat} {ev : Trace} (hx : RelI C x σ t) (h : R.T.hop R.B R.E t ev t') :
    ∃ K tr σ' x', RelSeg (lowCut P.runtime P.prog.f0Adm drainPrefix P.code) σ K tr σ' ∧ RelI C x' σ' t' ∧
      eraseInternalEvents (oweW P (CutDepth.cutOf x) σ t ++ ev) =
        eraseInternalEvents (tr ++ oweW P (CutDepth.cutOf x') σ' t') ∧
      (K = 0 → CutDepth.LexLt (wdepthT R t', C.μ x') (wdepthT R t, C.μ x)) ∧
      (eraseInternalEvents (oweW P (CutDepth.cutOf x) σ t) ≠ [] → 0 < K →
        eraseInternalEvents (oweW P (CutDepth.cutOf x) σ t) <+: eraseInternalEvents tr) := by
  by_cases howe : oweW P (CutDepth.cutOf x) σ t = []
  · obtain ⟨x', σ', evs, ho, hx', hm⟩ := CutDepth.certSimMD_of_obligationsD C _ _ ob x σ t ev t' hx h
    rcases hm with ⟨s1, e, es, h1, h2, rfl⟩ | ⟨rfl, rfl, hlt⟩
    · obtain ⟨k, p⟩ := relSeg_lowCut_of_srcSteps h2
      exact ⟨k + 1, e ++ es, σ', x', .cons h1 p, hx', ho, fun h => absurd h (Nat.succ_ne_zero k),
        fun hne _ => by rw [howe] at hne; exact absurd rfl hne⟩
    · exact ⟨0, [], _, x', .nil _, hx', ho, fun _ => hlt, fun _ hk => absurd hk (Nat.lt_irrefl 0)⟩
  · obtain ⟨x', σ', evs, ho, hx', hm⟩ := hlowFirst hx howe h
    rcases hm with ⟨s1, e, es, h1, h2, rfl⟩ | ⟨rfl, rfl, hlt⟩
    · obtain ⟨k, p⟩ := relSeg_lowCut_of_srcSteps h2
      refine ⟨k + 1, e ++ es, σ', x', .cons (.inl h1) p, hx', ho,
        fun h => absurd h (Nat.succ_ne_zero k), fun _ _ => ?_⟩
      have heqO : oweW P (CutDepth.cutOf x) σ t = e := by
        rcases oweW_cases P (CutDepth.cutOf x) σ t with hnil | hpre | howl
        · exact absurd hnil howe
        · rw [hpre]; unfold preOf; rw [h1]
        · rw [howl]; unfold oweL; rw [h1]
      rw [heqO, eraseInternalEvents_append]
      exact ⟨_, rfl⟩
    · exact ⟨0, [], _, x', .nil _, hx', ho, fun _ => hlt, fun _ hk => absurd hk (Nat.lt_irrefl 0)⟩

/-- **From a boundary to the next one on a CUT run**: the empty steps left at `k`, then the macro step. -/
private theorem hopsCut
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {R : WRun P mabi} {C : Checked (semWCut P mabi R drainPrefix)}
    (ob : CutDepth.ObligationsD C (wdepthT R) (oweW P))
    (hlowFirst : ∀ {x : Idx} {σs : State World} {σt σt' : Nat × Nat} {ev : Trace},
      RelI C x σs σt →
      oweW P (CutDepth.cutOf x) σs σt ≠ [] →
      (semWCut P mabi R drainPrefix).tgtStep σt ev σt' →
      ∃ x' σs' evs,
        eraseInternalEvents (oweW P (CutDepth.cutOf x) σs σt ++ ev) =
          eraseInternalEvents (evs ++ oweW P (CutDepth.cutOf x') σs' σt') ∧
        RelI C x' σs' σt' ∧
        ((∃ (s1 : State World) (e es : Trace), CutCompose.low P.runtime P.code σs = .next e s1 ∧
            (semWCut P mabi R drainPrefix).SrcSteps s1 es σs' ∧ evs = List.append e es) ∨
          (σs' = σs ∧ evs = [] ∧
            CutDepth.LexLt (wdepthT R σt', C.μ x') (wdepthT R σt, C.μ x))))
    {k k' : Nat} (hk : k < k') (hB : R.B k')
    (hno : ∀ j, k < j → j < k' → ¬ R.B j) (hin : InLen R.T.len k') :
    ∀ d e, e + d = R.E k → ∀ {x : Idx} {σ : State World}, RelI C x σ (k, e) →
      ∃ K tr σ' x', RelSeg (lowCut P.runtime P.prog.f0Adm drainPrefix P.code) σ K tr σ' ∧
        RelI C x' σ' (k', 0) ∧
        eraseInternalEvents (oweW P (CutDepth.cutOf x) σ (k, e) ++ evsT R.T k (k' - k)) =
          eraseInternalEvents (tr ++ oweW P (CutDepth.cutOf x') σ' (k', 0)) ∧
        (K = 0 → CutDepth.LexLt (wdepthT R (k', 0), C.μ x') (wdepthT R (k, e), C.μ x)) ∧
        (eraseInternalEvents (oweW P (CutDepth.cutOf x) σ (k, e)) ≠ [] → 0 < K →
          eraseInternalEvents (oweW P (CutDepth.cutOf x) σ (k, e)) <+: eraseInternalEvents tr) := by
  intro d
  induction d with
  | zero =>
    intro e he x σ hx
    refine hop_path_cut (t' := (k', 0)) (ev := evsT R.T k (k' - k)) ob hlowFirst hx
      (.inr ⟨by simpa using he, rfl, hk, hB, hno, ?_, rfl⟩)
    intro j hj n hn
    exact Nat.lt_of_lt_of_le hj (hin n hn)
  | succ d ih =>
    intro e he x σ hx
    have running : (R.T.st k).outcome = .running := by
      have s := R.T.step k (fun n hn => Nat.lt_of_lt_of_le hk (hin n hn))
      have run : ∀ {a : MachEv.State World} {ev b}, (semM P mabi).tgtStep a ev b → a.outcome = .running := by
        intro a ev b h
        cases h <;> assumption
      exact run s
    obtain ⟨K1, tr1, σ1, x1, p1, hx1, e1, m1, lf1⟩ :=
      hop_path_cut (t' := (k, e + 1)) (ev := []) ob hlowFirst hx (.inl ⟨by show e < R.E k; omega, rfl, rfl, running,
        fun n hn => Nat.le_of_lt (Nat.lt_of_lt_of_le hk (hin n hn))⟩)
    obtain ⟨K2, tr2, σ2, x2, p2, hx2, e2, m2, lf2⟩ := ih (e + 1) (by omega) hx1
    refine ⟨K1 + K2, tr1 ++ tr2, σ2, x2, p1.append p2, hx2, ?_, fun h => ?_, fun hne hpos => ?_⟩
    · rw [List.append_nil] at e1
      rw [eraseInternalEvents_append, e1, ← eraseInternalEvents_append, List.append_assoc,
        List.append_assoc, eraseInternalEvents_append tr1, eraseInternalEvents_append tr1, e2]
    · exact CutDepth.lexLt_trans (m2 (by omega)) (m1 (by omega))
    · by_cases hK1 : 0 < K1
      · rw [eraseInternalEvents_append]
        exact (lf1 hne hK1).trans ⟨_, rfl⟩
      · have hK1z : K1 = 0 := by omega
        subst hK1z
        cases p1 with
        | nil _ =>
          have hK2 : 0 < K2 := by omega
          rw [List.append_nil] at e1
          simp only [List.nil_append] at e1 ⊢
          rw [e1] at hne ⊢
          exact lf2 hne hK2

/-- **The CUT following read at the walk boundaries.** -/
abbrev FollowedCut.boundariesCut
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {σ0 : State World} {τ : Traj (edgeW P mabi) s0}
    (F : FollowedCut P mabi drainPrefix σ0 τ)
    (endsOk : ∀ {k σ o w output final},
      (∃ x, RelI (wholeCheckedCut (withProph P F.cm F.ma F.pw) mabi
          (runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) drainPrefix F.Stack) x σ (k, 0) ∧
        o = oweW (withProph P F.cm F.ma F.pw) (CutDepth.cutOf x) σ (k, 0) ∧
        w = (wdepthT (runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) (k, 0),
          (wholeCheckedCut (withProph P F.cm F.ma F.pw) mabi
            (runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) drainPrefix F.Stack).μ x)) →
      MachEv.Ends P.arch mabi P.prog P.tbl (τ.st k) output final →
      ∃ K tr σ' last', RelSeg (lowCut P.runtime P.prog.f0Adm drainPrefix P.code) σ K tr σ' ∧
        EndsUpTo (fun s last final => CutCompose.low P.runtime P.code s = .done last final) σ' last' final ∧
        eraseInternalEvents (tr ++ last') = eraseInternalEvents (o ++ output)) :
    BoundariesCut (edgeW P mabi) (MachEv.Ends P.arch mabi P.prog P.tbl)
      (lowCut P.runtime P.prog.f0Adm drainPrefix P.code)
      (fun s last final => CutCompose.low P.runtime P.code s = .done last final) σ0 τ where
  W := Nat × Nat
  lt := CutDepth.LexLt
  wf := (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
  B := F.B
  rel := fun k σ o w => ∃ x,
    RelI (wholeCheckedCut (withProph P F.cm F.ma F.pw) mabi
      (runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) drainPrefix F.Stack) x σ (k, 0) ∧
    o = oweW (withProph P F.cm F.ma F.pw) (CutDepth.cutOf x) σ (k, 0) ∧
    w = (wdepthT (runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) (k, 0),
      (wholeCheckedCut (withProph P F.cm F.ma F.pw) mabi
        (runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) drainPrefix F.Stack).μ x)
  zero := (F.cutB (0, 0) F.cut0).1
  start := by
    obtain ⟨x, hx, ho⟩ := F.start
    exact ⟨_, x, hx, ho.symm, rfl⟩
  next := by
    rintro k k' σ o w ⟨x, hx, rfl, rfl⟩ hk hB hno hin
    obtain ⟨K, tr, σ', x', p, hx', e, m, lf⟩ :=
      hopsCut F.obl.obl F.obl.lowFirst hk hB hno hin (F.E k) 0 (Nat.zero_add _) hx
    refine ⟨K, tr, σ', _, _, p, ⟨x', hx', rfl, rfl⟩, ?_, m, lf⟩
    rw [evs_eq] at e
    exact e
  realize := by
    rintro k σ o w ⟨x, hx, rfl, rfl⟩
    by_cases h : oweW (withProph P F.cm F.ma F.pw) (CutDepth.cutOf x) σ (k, 0) = []
    · rw [h]
      exact ⟨0, [], σ, .nil σ, .inl (List.prefix_refl _)⟩
    · obtain ⟨K, tr, σ', p, hpref | ⟨last, final, eu, hpref⟩⟩ := F.obl.realize x σ (k, 0) hx h
      · exact ⟨K, tr, σ', p, .inl hpref⟩
      · exact ⟨K, tr, σ', p, .inr ⟨last, final, eu, hpref⟩⟩
  endsAt := endsOk

/-- Project `RelI (wholeCheckedCut ...)` down to `RelI (wholeChecked ...)`. -/
theorem relI_cut_to_base
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {R : WRun P mabi} {Stack : List (Kont World) → State World → MachEv.State World → Prop}
    {x : Idx} {σs : State World} {k : Nat × Nat}
    (hrel : RelI (wholeCheckedCut P mabi R drainPrefix Stack) x σs k) :
    RelI (wholeChecked P mabi R Stack) x σs k := by
  cases x with
  | exit => exact hrel
  | atCut c => exact WContractCut.to_base hrel
  | inPath c π i =>
    refine ⟨?_, hrel.2⟩
    have hinv : WInvCut P R drainPrefix Stack c π i σs k := hrel.1
    unfold WInvCut at hinv
    change WInv P R Stack c π i σs k
    unfold WInv
    revert hinv
    cases dec c with
    | none => exact id
    | some w =>
      cases w with
      | cut g c0 =>
        rintro ⟨k0, eC, pin, ks, h1, h2, h3, h4, h5, hs⟩
        exact ⟨k0, eC, pin, ks, h1, h2, h3, h4, h5, hs.toSafeFrom⟩
      | resume g c0 ch =>
        rintro ⟨k0, eC, pin, ks, h1, h2, h3, h4, h5, hs⟩
        exact ⟨k0, eC, pin, ks, h1, h2, h3, h4, h5, hs.toSafeFrom⟩
      | unwind L =>
        rintro ⟨h1, h2, h3, -⟩
        exact ⟨h1, h2, h3⟩
      | left g c0 ch b =>
        rintro ⟨k0, eC, pin, ks, h1, h2, h3, h4, h5, -⟩
        exact ⟨k0, eC, pin, ks, h1, h2, h3, h4, h5⟩

/-- The `boundariesCut` of a `FollowedCut` using `F.obl.ends`. -/
abbrev FollowedCut.boundaries
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {σ0 : State World} {τ : Traj (edgeW P mabi) s0}
    (F : FollowedCut P mabi drainPrefix σ0 τ) :
    BoundariesCut (edgeW P mabi) (MachEv.Ends P.arch mabi P.prog P.tbl)
      (lowCut P.runtime P.prog.f0Adm drainPrefix P.code)
      (fun s last final => CutCompose.low P.runtime P.code s = .done last final) σ0 τ :=
  F.boundariesCut fun {k σ o w output final} ⟨x, hx, ho, _⟩ he => by
    obtain ⟨k', before, σ', last', seg, eu, eq⟩ := F.obl.ends x σ (k, 0) output final hx he
    refine ⟨k', before, σ', last', seg, eu, ?_⟩
    rw [ho]
    exact eq

/-- Last boundary strictly before `k + 1`. -/
def BoundariesCut.Last {S World : Type} {edge : S → Trace → S → Prop}
    {ends : S → Trace → Final → Prop}
    {srcEdge : State World → Trace → State World → Prop}
    {srcEnds : State World → Trace → Final → Prop}
    {s0 : S} {σ0 : State World} {τ : Traj edge s0}
    (D : BoundariesCut edge ends srcEdge srcEnds σ0 τ) (k j : Nat) : Prop :=
  k ≤ j ∧ D.B k ∧ ∀ i, k < i → i < j → ¬ D.B i

/-- The boundary `k` has been reached by a relational source segment emitting `trace` and owing `o`. -/
def BoundariesCut.At {S World : Type} {edge : S → Trace → S → Prop}
    {ends : S → Trace → Final → Prop}
    {srcEdge : State World → Trace → State World → Prop}
    {srcEnds : State World → Trace → Final → Prop}
    {s0 : S} {σ0 : State World} {τ : Traj edge s0}
    (D : BoundariesCut edge ends srcEdge srcEnds σ0 τ) (k K : Nat) (trace : Trace) (σ : State World)
    (o : Trace) (w : D.W) : Prop :=
  RelSeg srcEdge σ0 K trace σ ∧ D.rel k σ o w ∧
    eraseInternalEvents (runEvents τ.ev k) = eraseInternalEvents (trace ++ o)

theorem BoundariesCut.exists_last {S World : Type} {edge : S → Trace → S → Prop}
    {ends : S → Trace → Final → Prop}
    {srcEdge : State World → Trace → State World → Prop}
    {srcEnds : State World → Trace → Final → Prop}
    {s0 : S} {σ0 : State World} {τ : Traj edge s0}
    (D : BoundariesCut edge ends srcEdge srcEnds σ0 τ) (k : Nat) :
    ∃ k0, k0 ≤ k ∧ D.B k0 ∧ ∀ j, k0 < j → j ≤ k → ¬ D.B j := by
  induction k with
  | zero => exact ⟨0, Nat.le_refl 0, D.zero, fun j h1 h2 => by omega⟩
  | succ k ih =>
    by_cases h : D.B (k + 1)
    · exact ⟨k + 1, Nat.le_refl _, h, fun j h1 h2 => by omega⟩
    · obtain ⟨k0, h1, h2, h3⟩ := ih
      refine ⟨k0, Nat.le_succ_of_le h1, h2, fun j hj hj' => ?_⟩
      rcases Nat.lt_or_eq_of_le hj' with hlt | rfl
      · exact h3 j hj (Nat.le_of_lt_succ hlt)
      · exact h

theorem BoundariesCut.At.next {S World : Type} {edge : S → Trace → S → Prop}
    {ends : S → Trace → Final → Prop}
    {srcEdge : State World → Trace → State World → Prop}
    {srcEnds : State World → Trace → Final → Prop}
    {s0 : S} {σ0 : State World} {τ : Traj edge s0}
    {D : BoundariesCut edge ends srcEdge srcEnds σ0 τ}
    {k K : Nat} {trace o : Trace} {σ : State World} {w : D.W}
    (h : D.At k K trace σ o w) {k' : Nat} (hk : k < k') (hB : D.B k')
    (hno : ∀ j, k < j → j < k' → ¬ D.B j) (hin : InLen τ.len k') :
    ∃ K' trace' σ' o' w', D.At k' K' trace' σ' o' w' ∧ (K < K' ∨ K = K' ∧ D.lt w' w) := by
  obtain ⟨p, r, e⟩ := h
  obtain ⟨n, y, σ', o', w', q, r', e', hw, -⟩ := D.next r hk hB hno hin
  refine ⟨K + n, trace ++ y, σ', o', w', ⟨p.append q, r', ?_⟩, ?_⟩
  · have hsplit : runEvents τ.ev k' = runEvents τ.ev k ++ runEvents (fun i => τ.ev (k + i)) (k' - k) := by
      have hk' : k' = k + (k' - k) := by omega
      conv_lhs => rw [hk']
      exact runEvents_add τ.ev k (k' - k)
    rw [hsplit, eraseInternalEvents_append, e, ← eraseInternalEvents_append, List.append_assoc,
      List.append_assoc, eraseInternalEvents_append trace, eraseInternalEvents_append trace, e']
  · by_cases hn : n = 0
    · exact .inr ⟨by omega, hw hn⟩
    · exact .inl (by omega)

theorem BoundariesCut.settled {S World : Type} {edge : S → Trace → S → Prop}
    {ends : S → Trace → Final → Prop}
    {srcEdge : State World → Trace → State World → Prop}
    {srcEnds : State World → Trace → Final → Prop}
    {s0 : S} {σ0 : State World} {τ : Traj edge s0}
    (D : BoundariesCut edge ends srcEdge srcEnds σ0 τ) (k : Nat) (hB : D.B k)
    (hin : InLen τ.len k) : ∃ K trace σ o w, D.At k K trace σ o w := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero =>
      obtain ⟨w, hw⟩ := D.start
      exact ⟨0, [], σ0, [], w, .nil σ0, hw, by rw [runEvents_zero]; rfl⟩
    | succ k =>
      obtain ⟨k0, h1, h2, h3⟩ := D.exists_last k
      obtain ⟨K, trace, σ, o, w, h⟩ := ih k0 (by omega) h2 (hin.le (by omega))
      obtain ⟨K', trace', σ', o', w', h', -⟩ := h.next (by omega : k0 < k + 1) hB
        (fun j hj hj' => h3 j hj (by omega)) hin
      exact ⟨K', trace', σ', o', w', h'⟩

/-- **Past the empty steps of a boundary** of a running state the CUT relation still holds. -/
theorem rel_full_cut
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {R : WRun P mabi} {C : Checked (semWCut P mabi R drainPrefix)}
    (ob : CutDepth.ObligationsD C (wdepthT R) (oweW P)) {k : Nat} (run : (R.T.st k).outcome = .running)
    (hin : InLen R.T.len k) : ∀ d e, e + d = R.E k → ∀ {x : Idx} {σ : State World}, RelI C x σ (k, e) →
      ∃ x' σ', RelI C x' σ' (k, R.E k) := by
  intro d
  induction d with
  | zero =>
    intro e he x σ hx
    obtain rfl : e = R.E k := by omega
    exact ⟨x, σ, hx⟩
  | succ d ih =>
    intro e he x σ hx
    obtain ⟨x1, σ1, -, -, hx1, -⟩ :=
      CutDepth.certSimMD_of_obligationsD C _ _ ob x σ (k, e) [] (k, e + 1) hx
        (.inl ⟨by show e < R.E k; omega, rfl, rfl, run, hin⟩)
    exact ih (e + 1) (by omega) hx1

/-- **The CUT run is followed at `MacroBounds`' boundaries and cut points.** -/
structure FollowedAtCut
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {σ0 : State World} {τ : Traj (edgeW P mabi) s0}
    (F : FollowedCut P mabi drainPrefix σ0 τ) : Prop where
  bounds : F.B = MacroBounds.B P τ.st
  cuts : ∃ arr : Nat → Nat, F.Cut = fun x => MacroBounds.Cut P τ.st x.1 ∧ x.2 = arr x.1
  prop : F.U = MacroBounds.Raising P τ.st
  held : ∀ ks σs σt, F.Stack ks σs σt →
    BeamcProofs.CertCheck.CaughtPos.Held P.arch mabi P.prog P.code σs σt

/-- Position 0 is a boundary. -/
theorem b_zero_cut
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {σ0 : State World} {τ : Traj (edgeW P mabi) s0}
    {F : FollowedCut P mabi drainPrefix σ0 τ} (hF : FollowedAtCut F) : MacroBounds.B P τ.st 0 := by
  rw [← hF.bounds]
  exact (F.cutB (0, 0) F.cut0).1

/-- What a followed CUT run owes at its boundaries up to `n`. -/
structure BoundaryOwesCut
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {σ0 : State World} {τ : Traj (edgeW P mabi) s0}
    (F : FollowedCut P mabi drainPrefix σ0 τ) (n : Nat) : Prop where
  absorbed : ∀ g, g < P.nfun → ∀ i, i < n → ¬ MacroBounds.B P τ.st (i + 1) → AbsorbedAt P τ.st g i
  moved : ∀ k, k ≤ n → MacroBounds.B P τ.st k → ∀ g pin ci y,
    BeamcProofs.RouteB.Checker.WalkPos.OnWalk
      (runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) g pin ci y (k, F.E k) →
    ∀ c, (P.W g).C ci y.2.2.1.step.val = some c → (τ.st k).m.pc = c.pos.val → ∀ l, c.op ≠ .Label l
  notEdge : ∀ k, k ≤ n → MacroBounds.B P τ.st k → ∀ g pin ci y,
    BeamcProofs.RouteB.Checker.WalkPos.OnWalk
      (runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) g pin ci y (k, F.E k) →
    ∀ c d, (P.W g).C ci y.2.2.1.step.val = some c →
      ¬ BeamcProofs.CertCheck.CutWalk.EdgeAt (P.W g) c (τ.st k) d y
  tail : ∀ k, k ≤ n → MacroBounds.B P τ.st k → ∀ g pin ci y,
    BeamcProofs.RouteB.Checker.WalkPos.OnWalk
      (runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) g pin ci y (k, F.E k) →
    ∀ c d, (P.W g).C ci y.2.2.1.step.val = some c →
      BeamcProofs.CertCheck.CutWalk.TailAt (P.W g) c (τ.st k) d y → k < n → MacroBounds.B P τ.st (k + 1)

/-- **`atB_followed` for `FollowedCut`.** -/
theorem atB_followed_cut
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {σ0 : State World} {τ : Traj (edgeW P mabi) s0}
    (F : FollowedCut P mabi drainPrefix σ0 τ) (hF : FollowedAtCut F)
    (fn : ∀ g, g < P.nfun → BeamcProofs.RouteB.Checker.WalkPos.FnFacts P g)
    (len : ∀ g p, p ∈ P.paths g → 0 < p.shape.len)
    (lastNoCall : ∀ g p, p ∈ P.paths g →
      (P.kind g p (p.shape.len - 1) ≠ .call ∧ P.kind g p (p.shape.len - 1) ≠ .rtcall))
    (unw : ∀ L j σs σt, P.unw L j σs σt → CutUnwind.unwW P mabi L j σs σt)
    {n : Nat} (hin : InLen τ.len n) (run : (τ.st n).outcome = .running) (h : BoundaryOwesCut F n) :
    ∀ k, k ≤ n → MacroBounds.B P τ.st k →
      BeamcProofs.RouteB.Checker.NoTrapRun.AtWalk P τ.st n k ∨
        (RunPos.OnProp P (τ.st k) ∧ (k < n → MacroBounds.B P τ.st (k + 1))) := by
  intro k hk hb
  obtain ⟨_, _, σ, _, _, -, ⟨x, hx, -, -⟩, -⟩ :=
    F.boundaries.settled k (show F.B k by rw [hF.bounds]; exact hb) (hin.le hk)
  obtain ⟨x', σ', hx'⟩ := rel_full_cut F.obl.obl (by
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · exact BeamcProofs.RouteB.Checker.WalkPos.running_of_step (hin.le hlt)
    · exact run) (hin.le hk) (F.E k) 0 (Nat.zero_add _) hx
  have hbase : RelI (wholeChecked (withProph P F.cm F.ma F.pw) mabi
      (runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) F.Stack) x' σ' (k, F.E k) :=
    relI_cut_to_base hx'
  have key : ∀ {c : Nat} {π : Nat → Nat} {i : Nat},
      (wholeChecked (withProph P F.cm F.ma F.pw) mabi
        (runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) F.Stack).Inv c π i σ' (k, F.E k) →
      (∃ p ∈ (wholeChecked (withProph P F.cm F.ma F.pw) mabi
        (runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) F.Stack).paths, Extends p c π i) →
      BeamcProofs.RouteB.Checker.NoTrapRun.AtWalk P τ.st n k ∨
        (RunPos.OnProp P (τ.st k) ∧ (k < n → MacroBounds.B P τ.st (k + 1))) := by
    intro c π i hI hex
    rcases BeamcProofs.RouteB.Checker.WalkPos.onWalk_or_prop_stack
        (P := withProph P F.cm F.ma F.pw)
        (R := runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) (Stack := F.Stack)
        (fun g hg => (fn g hg).withProph _ _ _) len lastNoCall hI hex with
      ⟨⟨g, pin, ci, y, hw⟩, _⟩ | ⟨L, j, σ1, hj, hu, hp⟩
    · have hw' := BeamcProofs.RouteB.Checker.WalkPos.atWalk_of
        (R := runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U)
        (fun g hg => (fn g hg).withProph _ _ _) h.absorbed hw.on
        (h.moved k hk hb g pin ci y hw.on) (h.notEdge k hk hb g pin ci y hw.on)
        (h.tail k hk hb g pin ci y hw.on)
      obtain ⟨g', pin', ci', y', hg', hf', hp', hc', hpc', hab', hnt', hcl', hm', hn', ht'⟩ := hw'.walk
      exact .inl ⟨⟨g', pin', ci', y', hg', hf', hp', hc', hpc', hab', hnt', hcl', hm', hn', ht'⟩⟩
    · refine .inr ⟨?_, fun hlt => by
        have h1 : F.B (k + 1) := (hp.2 0 (by omega) fun m e => hin.le (by omega) m e).1
        rw [hF.bounds] at h1
        exact h1⟩
      obtain ⟨_, ops, pcs, hj, -, -, hf, hcode, hp, -⟩ := unw _ _ _ _ hu
      exact ⟨ops, pcs, _, hj, hf, hcode, hp⟩
  cases x' with
  | exit =>
    have hE : WExit (withProph P F.cm F.ma F.pw) mabi
        (runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) σ' (k, F.E k) := hbase
    have runk : (τ.st k).outcome = .running := by
      rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · exact BeamcProofs.RouteB.Checker.WalkPos.running_of_step (hin.le hlt)
      · exact run
    exact absurd runk hE.1
  | atCut c =>
    obtain ⟨hI, hex⟩ := F.obl.obl.start c σ' _ hx'
    let π0 : Nat → Nat := fun _ => 0
    have hrelI : RelI (wholeCheckedCut (withProph P F.cm F.ma F.pw) mabi
        (runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) drainPrefix F.Stack) (.inPath c π0 0) σ' (k, F.E k) :=
      ⟨hI π0, hex⟩
    exact key (relI_cut_to_base hrelI).1 hex
  | inPath c π i => exact key hbase.1 hbase.2

/-- **`pos_followed` for `FollowedCut`.** -/
theorem pos_followed_cut
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {σ0 : State World} {τ : Traj (edgeW P mabi) s0}
    (F : FollowedCut P mabi drainPrefix σ0 τ) (hF : FollowedAtCut F)
    (fn : ∀ g, g < P.nfun → BeamcProofs.RouteB.Checker.WalkPos.FnFacts P g)
    (len : ∀ g p, p ∈ P.paths g → 0 < p.shape.len)
    (lastNoCall : ∀ g p, p ∈ P.paths g →
      (P.kind g p (p.shape.len - 1) ≠ .call ∧ P.kind g p (p.shape.len - 1) ≠ .rtcall))
    (unw : ∀ L j σs σt, P.unw L j σs σt → CutUnwind.unwW P mabi L j σs σt)
    {n : Nat} (hin : InLen τ.len n) (run : (τ.st n).outcome = .running) (h : BoundaryOwesCut F n) :
    ∀ j, j ≤ n → RunPos.Pos P τ.st j :=
  BeamcProofs.RouteB.Checker.RunPos.run_pos (b_zero_cut hF)
    (atB_followed_cut F hF fn len lastNoCall unw hin run h)

/-- **`landing_followed` for `FollowedCut`.** -/
theorem landing_followed_cut
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {σ0 : State World} {τ : Traj (edgeW P mabi) s0}
    (F : FollowedCut P mabi drainPrefix σ0 τ) (hF : FollowedAtCut F)
    (stack : ∀ ks σs σt, F.Stack ks σs σt → σt.outcome = .running ∧ σt.proc.pendingExit = none)
    (unw : ∀ L j σs σt, P.unw L j σs σt → σt.outcome = .running ∧ σt.proc.pendingExit = none)
    {n : Nat} (hin : InLen τ.len n) : MachEv.LandingVal P.arch mabi P.prog (τ.st n) := by
  intro w hw hp
  have hb : F.B n := by
    rw [hF.bounds]
    exact BeamcProofs.RouteB.Checker.GuardLanding.b_returned (b_zero_cut hF) hin hw
  obtain ⟨_, _, σ, _, _, -, ⟨x, hx, -, -⟩, -⟩ := F.boundaries.settled n hb hin
  have hbase := relI_cut_to_base hx
  by_cases hxe : x = .exit
  · subst hxe
    have h : WExit (withProph P F.cm F.ma F.pw) mabi
        (runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) σ (n, 0) := hbase
    exact h.2.1 w hw hp
  · have hr : (τ.st n).outcome = .running :=
      (BeamcProofs.RouteB.Checker.MacroEnds.related_running
        (P := withProph P F.cm F.ma F.pw)
        (R := runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U)
        stack unw x σ (n, 0) hbase hxe).1
    rw [hw] at hr
    cases hr

end BeamcProofs.RouteB.Checker.FollowCut

/-!
# Relational `RunFactsRel` from `BoundariesCut` (`Wall 1 A2`)

Relational analogue of `Refine/RunsOfBoundaries.lean`: derives `RunFactsRel` (against `lowCut`
or any relational `srcEdge`, without assuming determinism) from `BoundariesCut` (`FollowCut.lean`),
`MacroStepsCut`, `ResettlesCut`, `guarded`, and `dead`.
-/

namespace BeamcProofs.RouteB.Checker.FollowCutRuns

open BeamcProofs.Spec FullMachine
open BeamcProofs.Top
open BeamcProofs.RouteB.Checker.FollowCut
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)

/-- Relational analogue of `HopOfRuns.RunFacts` over a non-deterministic `srcEdge`. -/
structure RunFactsRel {T World : Type} (edge : T → Trace → T → Prop)
    (ends : T → Trace → Final → Prop)
    (srcEdge : State World → Trace → State World → Prop)
    (srcEnds : State World → Trace → Final → Prop)
    (srcStuck : State World → Prop)
    (guard halt : T → Prop) (s0 : T) (σ0 : State World) : Prop where
  /-- (a) What the target has emitted, the source emits: in its run, or as it ends. -/
  emits : ∀ {n tr t}, RelSeg edge s0 n tr t →
    Realized srcEdge (EndsUpTo srcEnds) σ0 tr
  /-- (b) On an infinite run that is silent from step `N` on, the source runs for ever, emitting no
  more than the target has. -/
  silent : ∀ (st : Nat → T) (ev : Nat → Trace), st 0 = s0 →
    (∀ k, edge (st k) (ev k) (st (k + 1))) → ∀ N, (∀ k, N ≤ k → eraseInternalEvents (ev k) = []) →
    ∀ n, ∃ tr σ, RelSeg srcEdge σ0 n tr σ ∧
      eraseInternalEvents tr <+: eraseInternalEvents (runEvents ev N)
  /-- (c) An end of the target is matched by the source's, up to stack traces. -/
  finishes : ∀ {n tr t output final}, RelSeg edge s0 n tr t → ends t output final →
    ∃ k before σ last, RelSeg srcEdge σ0 k before σ ∧ EndsUpTo srcEnds σ last final ∧
      eraseInternalEvents (before ++ last) = eraseInternalEvents (tr ++ output)
  /-- (d) Every reached state satisfies the guard. -/
  guarded : ∀ {n tr t}, RelSeg edge s0 n tr t → guard t
  /-- (e) A dead state is matched by a stuck source. -/
  dead : ∀ {n tr t}, RelSeg edge s0 n tr t → (¬ ∃ output t', edge t output t') →
    (¬ ∃ output final, ends t output final) → ¬ halt t →
    ∃ k trace σ, RelSeg srcEdge σ0 k trace σ ∧ srcStuck σ

/-- Relational analogue of `RunsOfBoundaries.MacroSteps` for `BoundariesCut`. -/
structure MacroStepsCut {S World : Type} {edge : S → Trace → S → Prop}
    {ends : S → Trace → Final → Prop}
    {srcEdge : State World → Trace → State World → Prop}
    {srcEnds : State World → Trace → Final → Prop}
    {s0 : S} {σ0 : State World} {τ : Traj edge s0}
    (D : BoundariesCut edge ends srcEdge srcEnds σ0 τ) : Prop where
  /-- On an infinite run there is a boundary strictly after every position. -/
  later : τ.len = none → ∀ k, ∃ k', k < k' ∧ D.B k' ∧ ∀ j, k < j → j < k' → ¬ D.B j
  /-- An end inside a macro step that has not emitted is matched from the last boundary. -/
  endsIn : ∀ {k n output final}, D.Last k n → k < n → ¬ D.B n → InLen τ.len n → Quiet τ k n →
    ends (τ.st n) output final →
    ∀ {K trace σ o w}, D.At k K trace σ o w →
      ∃ k' before σ' last, RelSeg srcEdge σ k' before σ' ∧ EndsUpTo srcEnds σ' last final ∧
        eraseInternalEvents (before ++ last) = eraseInternalEvents (o ++ output)
  /-- No end inside a macro step that has already emitted. -/
  noEnds : ∀ {k n output final}, D.Last k n → k < n → ¬ D.B n → InLen τ.len n → ¬ Quiet τ k n →
    ¬ ends (τ.st n) output final

/-- Relational analogue of `RunsOfBoundaries.Resettles` for `BoundariesCut`. -/
def ResettlesCut {S World : Type} {edge : S → Trace → S → Prop}
    {ends : S → Trace → Final → Prop}
    {srcEdge : State World → Trace → State World → Prop}
    {srcEnds : State World → Trace → Final → Prop}
    {s0 : S} {σ0 : State World}
    (fam : ∀ τ : Traj edge s0, BoundariesCut edge ends srcEdge srcEnds σ0 τ) : Prop :=
  ∀ (τ : Traj edge s0) {k n}, (fam τ).Last k n → InLen τ.len n → ¬ Quiet τ k n →
    ∃ (τ' : Traj edge s0) (k' : Nat), InLen τ'.len k' ∧ (fam τ').B k' ∧
      eraseInternalEvents (runEvents τ.ev n) = eraseInternalEvents (runEvents τ'.ev k')

/-- A quiet suffix from a boundary keeps the emitted events realized. -/
private theorem at_realized {S World : Type} {edge : S → Trace → S → Prop}
    {ends : S → Trace → Final → Prop}
    {srcEdge : State World → Trace → State World → Prop}
    {srcEnds : State World → Trace → Final → Prop}
    {s0 : S} {σ0 : State World} {τ : Traj edge s0}
    {D : BoundariesCut edge ends srcEdge srcEnds σ0 τ}
    {k K : Nat} {trace o : Trace} {σ : State World} {w : D.W}
    (h : D.At k K trace σ o w) {ev : Trace}
    (he : eraseInternalEvents ev = eraseInternalEvents (runEvents τ.ev k)) :
    Realized srcEdge (EndsUpTo srcEnds) σ0 ev := by
  obtain ⟨p, hr, eq⟩ := h
  obtain ⟨K', tr', σ', q, outcome⟩ := D.realize hr
  refine ⟨K + K', trace ++ tr', σ', p.append q, ?_⟩
  rcases outcome with pre | ⟨last, final, hend, pre⟩
  · left
    rw [he, eq, eraseInternalEvents_append, eraseInternalEvents_append]
    exact List.prefix_append_right_inj _ |>.mpr pre
  · right
    refine ⟨last, final, hend, ?_⟩
    rw [he, eq, List.append_assoc, eraseInternalEvents_append, eraseInternalEvents_append]
    exact List.prefix_append_right_inj _ |>.mpr pre

/-- On an infinite run, from any boundary `D.At k K ...` there is a later boundary `k'` where the
source takes at least one step (`K < K'`). -/
private theorem at_moves {S World : Type} {edge : S → Trace → S → Prop}
    {ends : S → Trace → Final → Prop}
    {srcEdge : State World → Trace → State World → Prop}
    {srcEnds : State World → Trace → Final → Prop}
    {s0 : S} {σ0 : State World} {τ : Traj edge s0}
    {D : BoundariesCut edge ends srcEdge srcEnds σ0 τ}
    (M : MacroStepsCut D) (inf : τ.len = none) :
    ∀ (w : D.W) {k K trace σ o}, D.At k K trace σ o w →
      ∃ k' K' trace' σ' o' w', D.At k' K' trace' σ' o' w' ∧ K < K' := by
  intro w
  refine D.wf.induction (C := fun w => ∀ {k K trace σ o}, D.At k K trace σ o w →
      ∃ k' K' trace' σ' o' w', D.At k' K' trace' σ' o' w' ∧ K < K') w ?_
  intro w ih k K trace σ o h
  obtain ⟨k', hk, hB', hno⟩ := M.later inf k
  have hin' : InLen τ.len k' := fun m e => by rw [inf] at e; cases e
  obtain ⟨K', trace', σ', o', w', h', hstep⟩ := h.next hk hB' hno hin'
  rcases hstep with hlt | ⟨rfl, hdec⟩
  · exact ⟨k', K', trace', σ', o', w', h', hlt⟩
  · exact ih w' hdec h'

/-- **`RunFactsRel` from `BoundariesCut`**: relational analogue of `runFacts_of_boundaries`. -/
theorem runFactsRel_of_boundariesCut {S World : Type} {edge : S → Trace → S → Prop}
    {ends : S → Trace → Final → Prop}
    {srcEdge : State World → Trace → State World → Prop}
    {srcEnds : State World → Trace → Final → Prop}
    {srcStuck : State World → Prop}
    {guard halt : S → Prop} {s0 : S} {σ0 : State World}
    (fam : ∀ τ : Traj edge s0, BoundariesCut edge ends srcEdge srcEnds σ0 τ)
    (macros : ∀ τ, MacroStepsCut (fam τ)) (resettles : ResettlesCut fam)
    (guarded : ∀ {n tr t}, RelSeg edge s0 n tr t → guard t)
    (dead : ∀ {n tr t}, RelSeg edge s0 n tr t → (¬ ∃ output t', edge t output t') →
      (¬ ∃ output final, ends t output final) → ¬ halt t →
      ∃ k trace σ, RelSeg srcEdge σ0 k trace σ ∧ srcStuck σ) :
    RunFactsRel edge ends srcEdge srcEnds srcStuck guard halt s0 σ0 where
  emits := by
    intro n tr t p
    obtain ⟨τ, h1, -, rfl⟩ := exists_traj p
    have hin : InLen τ.len n := fun m e => by rw [h1] at e; cases e; exact Nat.le_refl _
    obtain ⟨k, hk1, hkB, hkno⟩ := (fam τ).exists_last n
    have hlast : (fam τ).Last k n := ⟨hk1, hkB, fun j hj1 hj2 => hkno j hj1 (Nat.le_of_lt hj2)⟩
    by_cases hq : Quiet τ k n
    · obtain ⟨K, trace, σ, o, w, h⟩ := (fam τ).settled k hkB (hin.le hk1)
      exact at_realized h hq.symm
    · obtain ⟨τ', k', hin', hB', e⟩ := resettles τ hlast hin hq
      obtain ⟨K, trace, σ, o, w, h⟩ := (fam τ').settled k' hB' hin'
      exact at_realized h e
  silent := by
    intro st ev h0 he N hN n
    let τ : Traj edge s0 := ⟨st, ev, none, h0, fun k _ => he k⟩
    obtain ⟨k, K, trace, σ, o, w, h, hK⟩ : ∃ k K trace σ o w,
        (fam τ).At k K trace σ o w ∧ n ≤ K := by
      induction n with
      | zero =>
        obtain ⟨K, trace, σ, o, w, h⟩ := (fam τ).settled 0 (fam τ).zero (fun m e => by cases e)
        exact ⟨0, K, trace, σ, o, w, h, Nat.zero_le _⟩
      | succ n ih =>
        obtain ⟨k, K, trace, σ, o, w, h, hK⟩ := ih
        obtain ⟨k', K', trace', σ', o', w', h', hK'⟩ := at_moves (macros τ) rfl w h
        exact ⟨k', K', trace', σ', o', w', h', by omega⟩
    obtain ⟨p, -, e⟩ := h
    obtain ⟨x, b, y, p1, -, rfl⟩ := relSeg_split p n hK
    refine ⟨x, b, p1, ?_⟩
    have h1 : eraseInternalEvents x <+: eraseInternalEvents (runEvents ev k) := by
      rw [show runEvents ev k = runEvents τ.ev k from rfl, e, eraseInternalEvents_append,
        eraseInternalEvents_append, List.append_assoc]
      exact List.prefix_append _ _
    refine h1.trans ?_
    rcases Nat.le_total k N with hk | hk
    · have hsplit := runEvents_add ev k (N - k)
      rw [Nat.add_sub_cancel' hk] at hsplit
      rw [hsplit, eraseInternalEvents_append]
      exact List.prefix_append _ _
    · have hsplit := runEvents_add ev N (k - N)
      rw [Nat.add_sub_cancel' hk] at hsplit
      have hq : eraseInternalEvents (runEvents (fun i => ev (N + i)) (k - N)) = [] := by
        clear h1 p1 e hK
        induction (k - N) with
        | zero => rfl
        | succ m ih =>
          rw [runEvents_succ, eraseInternalEvents_append, ih, List.nil_append]
          exact hN (N + m) (by omega)
      conv_lhs => rw [hsplit]
      rw [eraseInternalEvents_append, hq, List.append_nil]
  finishes := by
    intro n tr t output final p he
    obtain ⟨τ, h1, rfl, rfl⟩ := exists_traj p
    have hin : InLen τ.len n := fun m e => by rw [h1] at e; cases e; exact Nat.le_refl _
    obtain ⟨k, hk1, hkB, hkno⟩ := (fam τ).exists_last n
    have hlast : (fam τ).Last k n := ⟨hk1, hkB, fun j hj1 hj2 => hkno j hj1 (Nat.le_of_lt hj2)⟩
    by_cases hkn : k = n
    · subst hkn
      obtain ⟨K, trace, σ, o, w, h⟩ := (fam τ).settled k hkB (hin.le hk1)
      obtain ⟨pseg, hr, heq⟩ := h
      obtain ⟨k', before, σ', last, q, hend, eq⟩ := (fam τ).endsAt hr he
      refine ⟨K + k', trace ++ before, σ', last, pseg.append q, hend, ?_⟩
      have eq' : eraseInternalEvents before ++ eraseInternalEvents last =
          eraseInternalEvents o ++ eraseInternalEvents output := by
        simpa [eraseInternalEvents_append] using eq
      simp only [eraseInternalEvents_append, List.append_assoc, heq, eq']
    · have hlt : k < n := Nat.lt_of_le_of_ne hk1 hkn
      have hnoB : ¬ (fam τ).B n := hkno n hlt (Nat.le_refl n)
      by_cases hq : Quiet τ k n
      · obtain ⟨K, trace, σ, o, w, h⟩ := (fam τ).settled k hkB (hin.le hk1)
        obtain ⟨k', before, σ', last, q, hend, eq⟩ := (macros τ).endsIn hlast hlt hnoB hin hq he h
        obtain ⟨pseg, -, heq⟩ := h
        refine ⟨K + k', trace ++ before, σ', last, pseg.append q, hend, ?_⟩
        have hq' : eraseInternalEvents (runEvents τ.ev n) = eraseInternalEvents (runEvents τ.ev k) := hq.symm
        have eq' : eraseInternalEvents before ++ eraseInternalEvents last =
            eraseInternalEvents o ++ eraseInternalEvents output := by
          simpa [eraseInternalEvents_append] using eq
        simp only [eraseInternalEvents_append, List.append_assoc, hq', heq, eq']
      · exact ((macros τ).noEnds hlast hlt hnoB hin hq he).elim
  guarded := guarded
  dead := dead

end BeamcProofs.RouteB.Checker.FollowCutRuns
