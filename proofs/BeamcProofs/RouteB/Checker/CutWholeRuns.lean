import BeamcProofs.Refine.RunsOfBoundaries
import BeamcProofs.RouteB.Checker.CutWholeBootRun

/-!
# `RunFacts` from the whole-program obligations (COMPOSE-CUT-TRACE; G7)

`Refine/RunsOfBoundaries` at the cut hop. A run `τ` of the whole program from a boot state is
followed (`Followed`) by the whole-program instance on it: prophecies, boundaries, cut points and
empty steps chosen for `τ`, the boot at position `0` (`CutWholeBootRun.bootRun`) and
`CutWhole.WholeObligations`. `Followed.boundaries` reads it at the walk boundaries: the empty steps
at a boundary and the macro step after them are one step (`hops`), whose measure (`CutDepth.LexLt`
of the depth and `C.μ`) drops when the source stays.

`runFacts_whole` then gives `RunFacts` from: every run followed; what macro steps owe
(`MacroSteps`, `Resettles`: LV, from the definition of the boundaries); the guard (CUT-P-GUARD, K2)
and the dead states (CUT-P-DEAD, LV).
-/

namespace BeamcProofs.RouteB.Checker.CutWholeRuns

open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeBootRun
open BeamcProofs.RouteB.Checker.CutCompose
open BeamcProofs.RouteB.Checker.CutDepth
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Top
open BeamcProofs.RouteB.Checker
open BeamcProofs.Opt.FullPassSound (StepFn eraseInternalEvents
  eraseInternalEvents_append)

variable {World : Type}

/-- The machine's edge of the whole program. -/
abbrev edgeW (P : WProg World) (mabi : MachEv.Abi) :=
  MachEvStep P.arch mabi P.prog P.tbl P.runtime

/-- The run `τ` as a `WRun`, with the prophecies, boundaries, cut points, empty steps and propagation codes given. -/
def runOn (P : WProg World) (mabi : MachEv.Abi) {s0 : MachEv.State World}
    (τ : Traj (edgeW P mabi) s0) (cm ma pw) (B : Nat → Prop) (Cut : Nat × Nat → Prop) (E : Nat → Nat)
    (U : Nat → Prop) :
    WRun (withProph P cm ma pw) mabi where
  T := { st := τ.st, ev := τ.ev, len := τ.len, step := fun k h => τ.step k h }
  B := B
  Cut := Cut
  E := E
  U := U

/-- A run's events, as traces. -/
def evT {P : WProg World} {mabi : MachEv.Abi} (T : WTrace P mabi) : Nat → Trace := T.ev

/-- The events of `n` steps of a run from `k`, as a trace. -/
def evsT {P : WProg World} {mabi : MachEv.Abi} (T : WTrace P mabi) (k n : Nat) : Trace := T.evs k n

/-- The events of a macro step. -/
theorem evs_eq {P : WProg World} {mabi : MachEv.Abi} (T : WTrace P mabi) : ∀ n k,
    evsT T k n = runEvents (fun i => evT T (k + i)) n
  | 0, k => by rw [runEvents_zero]; rfl
  | n + 1, k => by
    have e : (fun i => evT T (k + i)) = consSeq (evT T k) (fun i => evT T (k + 1 + i)) := by
      funext i
      cases i with
      | zero => rfl
      | succ i => show evT T (k + (i + 1)) = evT T (k + 1 + i); congr 1; omega
    rw [e, runEvents_consSeq, ← evs_eq T n (k + 1)]
    rfl

/-- The source's steps on a run are a path. -/
theorem srcSteps_path {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi} :
    ∀ {a b : State World} {evs : Trace}, (semW P mabi R).SrcSteps a evs b →
      ∃ k, RelSeg (stepEdge (low P.runtime P.code)) a k evs b
  | _, _, _, .refl s => ⟨0, .nil s⟩
  | _, _, _, .step h1 h2 =>
    let ⟨k, p⟩ := srcSteps_path h2
    ⟨k + 1, .cons h1 p⟩

section
variable {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi} {C : Checked (semW P mabi R)}

/-- **One hop of the run**, with the source's path counted. -/
theorem hop_path (ob : ObligationsD C (wdepthT R) (oweW P)) {x : Idx} {σ : State World}
    {t t' : Nat × Nat} {ev : Trace} (hx : RelI C x σ t) (h : R.T.hop R.B R.E t ev t') :
    ∃ K tr σ' x', RelSeg (stepEdge (low P.runtime P.code)) σ K tr σ' ∧ RelI C x' σ' t' ∧
      eraseInternalEvents (oweW P (cutOf x) σ t ++ ev) =
        eraseInternalEvents (tr ++ oweW P (cutOf x') σ' t') ∧
      (K = 0 → LexLt (wdepthT R t', C.μ x') (wdepthT R t, C.μ x)) := by
  obtain ⟨x', σ', evs, ho, hx', hm⟩ := certSimMD_of_obligationsD C _ _ ob x σ t ev t' hx h
  rcases hm with ⟨s1, e, es, h1, h2, rfl⟩ | ⟨rfl, rfl, hlt⟩
  · obtain ⟨k, p⟩ := srcSteps_path h2
    exact ⟨k + 1, e ++ es, σ', x', .cons h1 p, hx', ho, fun h => absurd h (Nat.succ_ne_zero k)⟩
  · exact ⟨0, [], _, x', .nil _, hx', ho, fun _ => hlt⟩

/-- **From a boundary to the next one**: the empty steps left at `k`, then the macro step. -/
theorem hops (ob : ObligationsD C (wdepthT R) (oweW P)) {k k' : Nat} (hk : k < k') (hB : R.B k')
    (hno : ∀ j, k < j → j < k' → ¬ R.B j) (hin : InLen R.T.len k') :
    ∀ d e, e + d = R.E k → ∀ {x : Idx} {σ : State World}, RelI C x σ (k, e) →
      ∃ K tr σ' x', RelSeg (stepEdge (low P.runtime P.code)) σ K tr σ' ∧ RelI C x' σ' (k', 0) ∧
        eraseInternalEvents (oweW P (cutOf x) σ (k, e) ++ evsT R.T k (k' - k)) =
          eraseInternalEvents (tr ++ oweW P (cutOf x') σ' (k', 0)) ∧
        (K = 0 → LexLt (wdepthT R (k', 0), C.μ x') (wdepthT R (k, e), C.μ x)) := by
  intro d
  induction d with
  | zero =>
    intro e he x σ hx
    refine hop_path (t' := (k', 0)) (ev := evsT R.T k (k' - k)) ob hx
      (.inr ⟨by simpa using he, rfl, hk, hB, hno, ?_, rfl⟩)
    intro j hj n hn
    exact Nat.lt_of_lt_of_le hj (hin n hn)
  | succ d ih =>
    intro e he x σ hx
    have running : (R.T.st k).outcome = .running := by
      have s := R.T.step k (fun n hn => Nat.lt_of_lt_of_le hk (hin n hn))
      have run : ∀ {a : MachEv.State World} {ev b}, (semM P mabi).tgtStep a ev b →
          a.outcome = .running := by
        intro a ev b h
        cases h <;> assumption
      exact run s
    obtain ⟨K1, tr1, σ1, x1, p1, hx1, e1, m1⟩ :=
      hop_path (t' := (k, e + 1)) (ev := []) ob hx (.inl ⟨by show e < R.E k; omega, rfl, rfl, running,
        fun n hn => Nat.le_of_lt (Nat.lt_of_lt_of_le hk (hin n hn))⟩)
    obtain ⟨K2, tr2, σ2, x2, p2, hx2, e2, m2⟩ := ih (e + 1) (by omega) hx1
    refine ⟨K1 + K2, tr1 ++ tr2, σ2, x2, p1.append p2, hx2, ?_, fun h => ?_⟩
    · rw [List.append_nil] at e1
      rw [eraseInternalEvents_append, e1, ← eraseInternalEvents_append, List.append_assoc,
        List.append_assoc, eraseInternalEvents_append tr1, eraseInternalEvents_append tr1, e2]
    · exact lexLt_trans (m2 (by omega)) (m1 (by omega))

end

/-- **A run followed by the whole-program instance**: what the bridge chooses for the run `τ`
(prophecies, boundaries, cut points, empty steps, propagation codes, the stack relation), and what holds of it. -/
structure Followed (P : WProg World) (mabi : MachEv.Abi) {s0 : MachEv.State World}
    (σ0 : State World) (τ : Traj (edgeW P mabi) s0) where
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
  /-- The boot at position `0` (`CutWholeBootRun.bootRun`). -/
  start : ∃ x, RelI (wholeChecked (withProph P cm ma pw) mabi (runOn P mabi τ cm ma pw B Cut E U) Stack)
    x σ0 (0, 0) ∧ oweW (withProph P cm ma pw) (cutOf x) σ0 (0, 0) = []
  obl : WholeObligations (withProph P cm ma pw) mabi (runOn P mabi τ cm ma pw B Cut E U)
    (wholeChecked (withProph P cm ma pw) mabi (runOn P mabi τ cm ma pw B Cut E U) Stack)

/-- **The following read at the walk boundaries.** -/
def Followed.boundaries {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}
    {σ0 : State World} {τ : Traj (edgeW P mabi) s0} (F : Followed P mabi σ0 τ) :
    Boundaries (MachEv.Ends P.arch mabi P.prog P.tbl) (low P.runtime P.code) σ0 τ where
  W := Nat × Nat
  lt := LexLt
  wf := (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
  B := F.B
  rel := fun k σ o w => ∃ x,
    RelI (wholeChecked (withProph P F.cm F.ma F.pw) mabi
      (runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) F.Stack) x σ (k, 0) ∧
    o = oweW (withProph P F.cm F.ma F.pw) (cutOf x) σ (k, 0) ∧
    w = (wdepthT (runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) (k, 0),
      (wholeChecked (withProph P F.cm F.ma F.pw) mabi
        (runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) F.Stack).μ x)
  zero := (F.cutB (0, 0) F.cut0).1
  start := by
    obtain ⟨x, hx, ho⟩ := F.start
    exact ⟨_, x, hx, ho.symm, rfl⟩
  next := by
    rintro k k' σ o w ⟨x, hx, rfl, rfl⟩ hk hB hno hin
    obtain ⟨K, tr, σ', x', p, hx', e, m⟩ := hops F.obl.obl hk hB hno hin (F.E k) 0
      (Nat.zero_add _) hx
    refine ⟨K, tr, σ', _, _, p, ⟨x', hx', rfl, rfl⟩, ?_, m⟩
    rw [evs_eq] at e
    exact e
  realize := by
    rintro k σ o w ⟨x, hx, rfl, rfl⟩
    by_cases h : oweW (withProph P F.cm F.ma F.pw) (cutOf x) σ (k, 0) = []
    · rw [h]
      exact ⟨0, [], σ, .nil σ, .inl (List.prefix_refl _)⟩
    · exact F.obl.realize x σ (k, 0) hx h
  endsAt := by
    rintro k σ o w output final ⟨x, hx, rfl, rfl⟩ he
    exact F.obl.ends x σ (k, 0) output final hx he

/-- **`RunFacts` of the cut hop**, for `machSimAtBoot_of_runs`. -/
theorem runFacts_whole {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}
    {σ0 : State World} {guard halt : MachEv.State World → Prop}
    (F : ∀ τ : Traj (edgeW P mabi) s0, Followed P mabi σ0 τ)
    (macros : ∀ τ, MacroSteps (F τ).boundaries)
    (resettles : Resettles fun τ => (F τ).boundaries)
    (guarded : ∀ {n tr t}, RelSeg (edgeW P mabi) s0 n tr t → guard t)
    (dead : ∀ {n tr t}, RelSeg (edgeW P mabi) s0 n tr t →
      (¬ ∃ output t', edgeW P mabi t output t') →
      (¬ ∃ output final, MachEv.Ends P.arch mabi P.prog P.tbl t output final) → ¬ halt t →
      ∃ k trace σ, RelSeg (stepEdge (low P.runtime P.code)) σ0 k trace σ ∧
        low P.runtime P.code σ = .stuck) :
    RunFacts (edgeW P mabi) (MachEv.Ends P.arch mabi P.prog P.tbl) (low P.runtime P.code) guard halt
      s0 σ0 :=
  runFacts_of_boundaries (fun τ => (F τ).boundaries) macros resettles guarded dead

end BeamcProofs.RouteB.Checker.CutWholeRuns
