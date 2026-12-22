import BeamcProofs.Refine.EndsUpTo
import Mathlib.Order.Extension.Well
import Mathlib.Order.WellFounded

/-!
# One hop from facts about each run (COMPOSE-CUT-TRACE, `HOP-OF-RUNS`; G7)

`Top/ComposeX86Narrow.MachSimAtBoot` fixes a boot state `s0` and asks one `RankedSimulationRel`
whose `continuing` holds at every edge of the target (`MachEvStep`, nondeterministic). The cut
hop's instance (`RouteB/Checker/CutWhole.wholeChecked`) is on one run of the target, its prophecies
the run's memories, so it gives facts about each run and no relation for all of them. This file
states what is needed of each run (`RunFacts`) and the hop it gives (`HopOfRuns`). The source is a
step function, so its run from `σ0` is unique, and the target's events alone fix how far along it
the source has to be.

**The relation of the hop** (`Rel`). `t` is related to `m`, owing `owed`, when the target reaches
`t` from `s0` emitting `tr`, the source reaches `m` from `σ0` emitting `trace`, and `trace ++ owed`
is `tr`, up to runtime events. At a target step emitting `output` the source takes one step when
the events of that step are a prefix of `owed ++ output` (`Covered`), else it stays (`k = 0`). The
rank is that of the steps where it stays (`Stay`), which are well-founded (`stay_wf`): along an
infinite chain the source is at one `m`; what it owes is bounded by its next emission (`emits`,
`owed_bound`), so the target is silent from some point on, and `silent` takes the source one step
past `m` within what is owed, so that step was covered.

**`silent` bounds the source's events.** That the source runs for ever is not enough: a target
silent for ever after `tr`, with a source that goes on to emit an event after `tr`, has no hop (the
source cannot move past the event and no rank decreases for ever).

By reasoning, not proved here: every field is necessary, a hop as in `HopOfRuns` gives it back.
-/

namespace BeamcProofs.Top

open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.FullPassSound (StepFn eraseInternalEvents
  eraseInternalEvents_append)

variable {T S : Type}

/-- The events of the first `N` steps of a run. -/
def runEvents (ev : Nat → Trace) (N : Nat) : Trace := (List.range N).flatMap ev

/-- **What each run of the target from `s0` gives** about the source's run from `σ0`. `halt` are the
target states allowed to stop without a source counterpart (`MidStop`). Every field is about every
state the target reaches, those between two walk boundaries of the cut hop included. -/
structure RunFacts (edge : T → Trace → T → Prop) (ends : T → Trace → Final → Prop)
    (step : StepFn S) (guard halt : T → Prop) (s0 : T) (σ0 : S) : Prop where
  /-- (a) What the target has emitted, the source emits: in its run, or as it ends. -/
  emits : ∀ {n tr t}, RelSeg edge s0 n tr t →
    Realized (stepEdge step) (EndsUpTo (stepEnds step)) σ0 tr
  /-- (b) On an infinite run that is silent from step `N` on, the source runs for ever, emitting no
  more than the target has. -/
  silent : ∀ (st : Nat → T) (ev : Nat → Trace), st 0 = s0 →
    (∀ k, edge (st k) (ev k) (st (k + 1))) → ∀ N, (∀ k, N ≤ k → eraseInternalEvents (ev k) = []) →
    ∀ n, ∃ tr σ, RelSeg (stepEdge step) σ0 n tr σ ∧
      eraseInternalEvents tr <+: eraseInternalEvents (runEvents ev N)
  /-- (c) An end of the target is matched by the source's, up to stack traces. -/
  finishes : ∀ {n tr t output final}, RelSeg edge s0 n tr t → ends t output final →
    ∃ k before σ last, RelSeg (stepEdge step) σ0 k before σ ∧ EndsUpTo (stepEnds step) σ last final ∧
      eraseInternalEvents (before ++ last) = eraseInternalEvents (tr ++ output)
  /-- (d) Every reached state satisfies the guard. -/
  guarded : ∀ {n tr t}, RelSeg edge s0 n tr t → guard t
  /-- (e) A dead state is matched by a stuck source. -/
  dead : ∀ {n tr t}, RelSeg edge s0 n tr t → (¬ ∃ output t', edge t output t') →
    (¬ ∃ output final, ends t output final) → ¬ halt t →
    ∃ k trace σ, RelSeg (stepEdge step) σ0 k trace σ ∧ step σ = .stuck

/-- **The hop from the runs**: `RunFacts` at `s0`, `σ0` give one ranked simulation, related there
with nothing owed, whose related states satisfy the guard and whose dead states are matched by a
stuck source (`MachSimAtBoot`'s body). Proved: `hopOfRuns`. -/
def HopOfRuns : Prop :=
  ∀ {T S : Type} (edge : T → Trace → T → Prop) (ends : T → Trace → Final → Prop)
    (step : StepFn S) (guard halt : T → Prop) (s0 : T) (σ0 : S),
    RunFacts edge ends step guard halt s0 σ0 →
    ∃ hop : RankedSimulationRel edge ends (stepEdge step) (EndsUpTo (stepEnds step)),
      hop.related s0 σ0 [] ∧
      (∀ {t m owed}, hop.related t m owed → guard t) ∧
      ∀ {t m owed}, hop.related t m owed → (¬ ∃ output t', edge t output t') →
        (¬ ∃ output final, ends t output final) → ¬ halt t →
        ∃ k trace m', RelSeg (stepEdge step) m k trace m' ∧ step m' = .stuck

/-! ## Traces and paths -/

theorem erase_idem (t : Trace) :
    eraseInternalEvents (eraseInternalEvents t) = eraseInternalEvents t := by
  simp [eraseInternalEvents, List.filter_filter]

/-- Traces that agree up to stack traces have as many language-level events. -/
theorem erase_length_of_strip {a b : Trace} (h : a.map Event.strip = b.map Event.strip) :
    (eraseInternalEvents a).length = (eraseInternalEvents b).length := by
  have := congrArg (fun l => (eraseInternalEvents l).length) h
  simpa only [eraseInternalEvents_map_strip, List.length_map] using this

theorem runEvents_zero (ev : Nat → Trace) : runEvents ev 0 = [] := by simp [runEvents]

theorem runEvents_succ (ev : Nat → Trace) (n : Nat) :
    runEvents ev (n + 1) = runEvents ev n ++ ev n := by
  simp [runEvents, List.range_succ]

theorem runEvents_add (ev : Nat → Trace) (n : Nat) : ∀ j,
    runEvents ev (n + j) = runEvents ev n ++ runEvents (fun k => ev (n + k)) j
  | 0 => by simp [runEvents_zero]
  | j + 1 => by
    rw [← Nat.add_assoc, runEvents_succ, runEvents_add ev n j, runEvents_succ, List.append_assoc]

/-- A sequence with one more element in front. -/
def consSeq {α : Type} (x : α) (f : Nat → α) : Nat → α
  | 0 => x
  | k + 1 => f k

theorem runEvents_consSeq (first : Trace) (ev : Nat → Trace) : ∀ n,
    runEvents (consSeq first ev) (n + 1) = first ++ runEvents ev n
  | 0 => by simp [runEvents_succ, runEvents_zero, consSeq]
  | n + 1 => by
    rw [runEvents_succ, runEvents_consSeq first ev n, runEvents_succ, List.append_assoc]
    rfl

/-- A finite path followed by an infinite run is an infinite run. -/
theorem splice {edge : T → Trace → T → Prop} {a b : T} {n : Nat} {tr : Trace}
    (p : RelSeg edge a n tr b) (g : Nat → T) (ev' : Nat → Trace) (h0 : g 0 = b)
    (he : ∀ k, edge (g k) (ev' k) (g (k + 1))) :
    ∃ (st : Nat → T) (ev : Nat → Trace), st 0 = a ∧ (∀ k, edge (st k) (ev k) (st (k + 1))) ∧
      runEvents ev n = tr ∧ ∀ k, ev (n + k) = ev' k := by
  induction p with
  | nil m => exact ⟨g, ev', h0, he, runEvents_zero _, fun k => by rw [Nat.zero_add]⟩
  | @cons a b c n first rest s _ ih =>
    obtain ⟨st, ev, h1, h2, h3, h4⟩ := ih h0
    refine ⟨consSeq a st, consSeq first ev, rfl, ?_, ?_, ?_⟩
    · intro k
      cases k with
      | zero => show edge a first (st 0); rw [h1]; exact s
      | succ k => exact h2 k
    · rw [runEvents_consSeq, h3]
    · intro k
      rw [show n + 1 + k = (n + k) + 1 by omega]
      exact h4 k

/-- A path splits at any point. -/
theorem relSeg_split {edge : T → Trace → T → Prop} {a c : T} {n : Nat} {tr : Trace}
    (p : RelSeg edge a n tr c) : ∀ k, k ≤ n →
      ∃ x b y, RelSeg edge a k x b ∧ RelSeg edge b (n - k) y c ∧ tr = x ++ y := by
  induction p with
  | nil m =>
    intro k hk
    obtain rfl : k = 0 := by omega
    exact ⟨[], m, [], .nil m, .nil m, rfl⟩
  | @cons a b c n first rest s p ih =>
    intro k hk
    cases k with
    | zero => exact ⟨[], a, first ++ rest, .nil a, .cons s p, rfl⟩
    | succ k =>
      obtain ⟨x, d, y, hx, hy, rfl⟩ := ih k (by omega)
      refine ⟨first ++ x, d, y, .cons s hx, ?_, by rw [List.append_assoc]⟩
      rw [Nat.add_sub_add_right]
      exact hy

/-- A step function's paths of one length agree. -/
theorem relSeg_det {step : StepFn S} {a b : S} {n : Nat} {x : Trace}
    (p : RelSeg (stepEdge step) a n x b) : ∀ {y c}, RelSeg (stepEdge step) a n y c →
      x = y ∧ b = c := by
  induction p with
  | nil m => intro y c q; cases q; exact ⟨rfl, rfl⟩
  | @cons a b c n first rest s p ih =>
    intro y d q
    cases q with
    | cons s' q =>
      have e := (show step a = _ from s).symm.trans s'
      injection e with e1 e2
      subst e1 e2
      obtain ⟨rfl, rfl⟩ := ih q
      exact ⟨rfl, rfl⟩

/-- The longer of two paths goes on from the end of the shorter. -/
theorem relSeg_from {step : StepFn S} {a m σ : S} {K k : Nat} {trace x : Trace}
    (p : RelSeg (stepEdge step) a K trace m) (q : RelSeg (stepEdge step) a k x σ) (h : K ≤ k) :
    ∃ y, RelSeg (stepEdge step) m (k - K) y σ ∧ x = trace ++ y := by
  obtain ⟨x1, b, y, h1, h2, rfl⟩ := relSeg_split q K h
  obtain ⟨rfl, rfl⟩ := relSeg_det p h1
  exact ⟨y, h2, rfl⟩

/-- A path to a state with no step is the longest. -/
theorem relSeg_le_last {step : StepFn S} {a m σ : S} {K k : Nat} {trace x : Trace}
    (p : RelSeg (stepEdge step) a K trace m) (q : RelSeg (stepEdge step) a k x σ)
    (last : ¬ ∃ o s', step σ = .next o s') : K ≤ k := by
  by_contra h
  obtain ⟨y, h2, -⟩ := relSeg_from q p (by omega)
  obtain ⟨j, hj⟩ : ∃ j, K - k = j + 1 := ⟨K - k - 1, by omega⟩
  rw [hj] at h2
  cases h2 with
  | cons s _ => exact last ⟨_, _, s⟩

theorem endsUpTo_last {step : StepFn S} {σ : S} {last : Trace} {final : Final}
    (h : EndsUpTo (stepEnds step) σ last final) : ¬ ∃ o s', step σ = .next o s' := by
  obtain ⟨last', final', e, -, -⟩ := h
  rintro ⟨o, s', e'⟩
  have := (show step σ = _ from e).symm.trans e'
  cases this

/-! ## The relation of the hop -/

/-- The source, on its run from `σ0`, has emitted a part of what the target has emitted to reach
`t`, and `owed` is the rest. -/
def Rel (edge : T → Trace → T → Prop) (step : StepFn S) (s0 : T) (σ0 : S) (t : T) (m : S)
    (owed : Trace) : Prop :=
  ∃ n tr K trace, RelSeg edge s0 n tr t ∧ RelSeg (stepEdge step) σ0 K trace m ∧
    eraseInternalEvents (trace ++ owed) = eraseInternalEvents tr

/-- The source's next step emits no more than `owed`. -/
def Covered (step : StepFn S) (m : S) (owed : Trace) : Prop :=
  ∃ first m', step m = .next first m' ∧ eraseInternalEvents first <+: eraseInternalEvents owed

/-- A target step at which the source stays (from `x` to `y`). -/
def Stay (edge : T → Trace → T → Prop) (step : StepFn S) (s0 : T) (σ0 : S)
    (y x : T × S × Trace) : Prop :=
  Rel edge step s0 σ0 x.1 x.2.1 x.2.2 ∧ ∃ out, edge x.1 out y.1 ∧ y.2.1 = x.2.1 ∧
    y.2.2 = eraseInternalEvents (x.2.2 ++ out) ∧ ¬ Covered step x.2.1 (x.2.2 ++ out)

section
variable {edge : T → Trace → T → Prop} {ends : T → Trace → Final → Prop} {step : StepFn S}
  {guard halt : T → Prop} {s0 : T} {σ0 : S}

/-- **What a source that stays owes is bounded** by its next emission. -/
theorem owed_bound (F : RunFacts edge ends step guard halt s0 σ0) (m : S) :
    ∃ B, ∀ {t owed}, Rel edge step s0 σ0 t m owed → ¬ Covered step m owed →
      (eraseInternalEvents owed).length ≤ B := by
  -- a source path no longer than the one to `m` leaves nothing owed
  have short : ∀ {K k trace x σ owed tr}, RelSeg (stepEdge step) σ0 K trace m →
      RelSeg (stepEdge step) σ0 k x σ → k ≤ K →
      eraseInternalEvents (trace ++ owed) = eraseInternalEvents tr →
      eraseInternalEvents tr <+: eraseInternalEvents x → (eraseInternalEvents owed).length = 0 := by
    intro K k trace x σ owed tr p q hk e pre
    obtain ⟨y, -, rfl⟩ := relSeg_from q p hk
    have := pre.length_le
    rw [← e, eraseInternalEvents_append, eraseInternalEvents_append] at this
    simp only [List.length_append] at this
    omega
  cases hs : step m with
  | next first m1 =>
    refine ⟨(eraseInternalEvents first).length, ?_⟩
    rintro t owed ⟨n, tr, K, trace, reach, p, e⟩ hc
    -- `owed` is a prefix of the first step's events and more
    have long : ∀ {k x σ last}, RelSeg (stepEdge step) σ0 k x σ → K < k →
        eraseInternalEvents tr <+: eraseInternalEvents (x ++ last) →
        (eraseInternalEvents owed).length ≤ (eraseInternalEvents first).length := by
      intro k x σ last q hk pre
      obtain ⟨y, h2, rfl⟩ := relSeg_from p q (by omega)
      obtain ⟨j, hj⟩ : ∃ j, k - K = j + 1 := ⟨k - K - 1, by omega⟩
      rw [hj] at h2
      cases h2 with
      | @cons _ b _ _ f rest s _ =>
        have e' := hs.symm.trans s
        injection e' with e1 e2
        subst e1
        rw [← e, List.append_assoc, eraseInternalEvents_append, eraseInternalEvents_append trace,
          List.prefix_append_right_inj, List.append_assoc, eraseInternalEvents_append first] at pre
        rcases List.prefix_or_prefix_of_prefix pre (List.prefix_append _ _) with h | h
        · exact h.length_le
        · exact absurd ⟨first, m1, hs, h⟩ hc
    obtain ⟨k, x, σ, q, h⟩ := F.emits reach
    by_cases hk : K < k
    · rcases h with pre | ⟨last, final, -, pre⟩
      · exact long (last := []) q hk (by simpa using pre)
      · exact long q hk pre
    · rcases h with pre | ⟨last, final, hend, -⟩
      · rw [short p q (by omega) e pre]; exact Nat.zero_le _
      · exfalso
        have h1 := relSeg_le_last p q (endsUpTo_last hend)
        obtain rfl : k = K := by omega
        obtain ⟨-, rfl⟩ := relSeg_det p q
        exact endsUpTo_last hend ⟨_, _, hs⟩
  | done a fin =>
    refine ⟨(eraseInternalEvents a).length, ?_⟩
    rintro t owed ⟨n, tr, K, trace, reach, p, e⟩ -
    obtain ⟨k, x, σ, q, h⟩ := F.emits reach
    have hk : k ≤ K := relSeg_le_last q p (by rintro ⟨o, s', e'⟩; rw [hs] at e'; cases e')
    rcases h with pre | ⟨last, final, hend, pre⟩
    · rw [short p q hk e pre]; exact Nat.zero_le _
    · obtain rfl : k = K := by
        have := relSeg_le_last p q (endsUpTo_last hend); omega
      obtain ⟨rfl, rfl⟩ := relSeg_det p q
      obtain ⟨last', final', he, hl, -⟩ := hend
      have he' := hs.symm.trans he
      injection he' with e1 e2
      subst e1
      rw [← e, eraseInternalEvents_append, eraseInternalEvents_append,
        List.prefix_append_right_inj] at pre
      have := pre.length_le
      rw [erase_length_of_strip hl] at this
      exact this
  | blocked a s' =>
    refine ⟨0, ?_⟩
    rintro t owed ⟨n, tr, K, trace, reach, p, e⟩ -
    obtain ⟨k, x, σ, q, h⟩ := F.emits reach
    have hk : k ≤ K := relSeg_le_last q p (by rintro ⟨o, s', e'⟩; rw [hs] at e'; cases e')
    rcases h with pre | ⟨last, final, hend, pre⟩
    · exact (short p q hk e pre).le
    · exfalso
      obtain rfl : k = K := by
        have := relSeg_le_last p q (endsUpTo_last hend); omega
      obtain ⟨-, rfl⟩ := relSeg_det p q
      obtain ⟨last', final', he, -, -⟩ := hend
      cases hs.symm.trans he
  | stuck =>
    refine ⟨0, ?_⟩
    rintro t owed ⟨n, tr, K, trace, reach, p, e⟩ -
    obtain ⟨k, x, σ, q, h⟩ := F.emits reach
    have hk : k ≤ K := relSeg_le_last q p (by rintro ⟨o, s', e'⟩; rw [hs] at e'; cases e')
    rcases h with pre | ⟨last, final, hend, pre⟩
    · exact (short p q hk e pre).le
    · exfalso
      obtain rfl : k = K := by
        have := relSeg_le_last p q (endsUpTo_last hend); omega
      obtain ⟨-, rfl⟩ := relSeg_det p q
      obtain ⟨last', final', he, -, -⟩ := hend
      cases hs.symm.trans he

/-- **The source does not stay for ever.** -/
theorem stay_wf (F : RunFacts edge ends step guard halt s0 σ0) :
    WellFounded (Stay edge step s0 σ0) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨f, hf⟩ => ?_⟩
  choose rel out he hm1 ho1 hnc using hf
  have hm : ∀ i, (f i).2.1 = (f 0).2.1 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [hm1 i, ih]
  obtain ⟨n0, tr0, K, trace, p0, q0, e0⟩ := rel 0
  have ho : ∀ i, eraseInternalEvents (f i).2.2 =
      eraseInternalEvents ((f 0).2.2 ++ runEvents out i) := by
    intro i
    induction i with
    | zero => rw [runEvents_zero, List.append_nil]
    | succ i ih =>
      rw [ho1 i, erase_idem, eraseInternalEvents_append, ih, runEvents_succ, ← List.append_assoc,
        eraseInternalEvents_append _ (out i)]
  obtain ⟨B, hB⟩ := owed_bound F (f 0).2.1
  have covEq : ∀ {m a b}, eraseInternalEvents a = eraseInternalEvents b →
      Covered step m a → Covered step m b := by
    rintro m a b h ⟨x, m', h1, h2⟩
    exact ⟨x, m', h1, h ▸ h2⟩
  have hLB : ∀ i, (eraseInternalEvents (f (i + 1)).2.2).length ≤ B := by
    intro i
    have r := rel (i + 1)
    rw [hm (i + 1)] at r
    refine hB r (fun hc => hnc i ?_)
    rw [hm i]
    exact covEq (by rw [ho1 i, erase_idem]) hc
  have hL : ∀ i, (eraseInternalEvents (f (i + 1)).2.2).length =
      (eraseInternalEvents (f i).2.2).length + (eraseInternalEvents (out i)).length := by
    intro i
    rw [ho1 i, erase_idem, eraseInternalEvents_append, List.length_append]
  -- the length reaches its maximum at some `N0`
  obtain ⟨N0, hN0⟩ : ∃ N, ∀ i, (eraseInternalEvents (f i).2.2).length ≤
      (eraseInternalEvents (f N).2.2).length := by
    by_contra hno
    have hno' : ∀ N, ∃ i, (eraseInternalEvents (f N).2.2).length <
        (eraseInternalEvents (f i).2.2).length := by
      intro N
      by_contra hc
      exact hno ⟨N, fun i => Nat.le_of_not_lt fun h => hc ⟨i, h⟩⟩
    have grow : ∀ b, ∃ i, b ≤ (eraseInternalEvents (f i).2.2).length := by
      intro b
      induction b with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ b ih =>
        obtain ⟨i, hi⟩ := ih
        obtain ⟨j, hj⟩ := hno' i
        exact ⟨j, by omega⟩
    obtain ⟨i, hi⟩ := grow (B + 1)
    have := hLB i
    have := hL i
    omega
  have mono : ∀ j, (eraseInternalEvents (f N0).2.2).length ≤
      (eraseInternalEvents (f (N0 + j)).2.2).length := by
    intro j
    induction j with
    | zero => exact Nat.le_refl _
    | succ j ih => have := hL (N0 + j); rw [Nat.add_assoc] at this; omega
  have quiet : ∀ j, eraseInternalEvents (out (N0 + j)) = [] := by
    intro j
    have h1 := mono j
    have h2 := hL (N0 + j)
    have h3 := hN0 (N0 + j + 1)
    exact List.eq_nil_of_length_eq_zero (by omega)
  obtain ⟨st, ev, h0, hee, hr, ht⟩ := splice p0 (fun i => (f i).1) out rfl he
  obtain ⟨tr', σ, p', pre⟩ := F.silent st ev h0 hee (n0 + N0) (by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_assoc, ht]
    exact quiet j) (K + 1)
  have total : runEvents ev (n0 + N0) = tr0 ++ runEvents out N0 := by
    rw [runEvents_add, hr]
    congr 2
    funext k
    exact ht k
  obtain ⟨y, h2, rfl⟩ := relSeg_from q0 p' (Nat.le_succ K)
  rw [Nat.add_sub_cancel_left] at h2
  cases h2 with
  | @cons _ b _ _ first rest s _ =>
    apply hnc N0
    rw [hm N0]
    refine ⟨first, b, s, ?_⟩
    rw [total, eraseInternalEvents_append, eraseInternalEvents_append tr0, ← e0,
      eraseInternalEvents_append trace, List.append_assoc, List.prefix_append_right_inj,
      ← eraseInternalEvents_append (f 0).2.2, ← ho N0, eraseInternalEvents_append first] at pre
    rw [eraseInternalEvents_append (f N0).2.2]
    exact ((List.prefix_append _ _).trans pre).trans (List.prefix_append _ _)

end

/-- **`HOP-OF-RUNS`**: facts about each run of the target give one hop. -/
theorem hopOfRuns : HopOfRuns := by
  intro T S edge ends step guard halt s0 σ0 F
  have := stay_wf F
  obtain ⟨lt, hle, wo⟩ := WellFounded.exists_well_order_ge (Stay edge step s0 σ0)
  refine ⟨{ related := Rel edge step s0 σ0
            Rank := T × S × Trace
            lt := lt
            wf := wo.wf
            trans := fun h1 h2 => _root_.trans h1 h2
            total := fun a b => trichotomous_of lt a b
            rank := fun t m owed => (t, m, owed)
            continuing := ?_
            finished := ?_
            realize := ?_ }, ?_, ?_, ?_⟩
  · rintro t m owed rel - output t' e
    have rel0 := rel
    obtain ⟨n, tr, K, trace, reach, p, eq⟩ := rel
    have reach' : RelSeg edge s0 (n + 1) (tr ++ output) t' := by
      simpa using reach.append (.cons e (.nil t'))
    by_cases hc : Covered step m (owed ++ output)
    · obtain ⟨first, m1, s, rest, hrest⟩ := hc
      have hidem : eraseInternalEvents rest = rest := by
        have h := erase_idem (owed ++ output)
        rw [← hrest, eraseInternalEvents_append, erase_idem] at h
        exact List.append_cancel_left h
      refine ⟨1, first ++ [], m1, rest, .cons s (.nil m1), ⟨n + 1, tr ++ output, K + 1,
        trace ++ (first ++ []), reach', p.append (.cons s (.nil m1)), ?_⟩, ?_,
        fun h => absurd h (by omega)⟩
      · rw [List.append_nil, List.append_assoc, eraseInternalEvents_append,
          eraseInternalEvents_append first, hidem, hrest, ← eraseInternalEvents_append,
          ← List.append_assoc, eraseInternalEvents_append _ output, eq,
          ← eraseInternalEvents_append]
      · rw [List.append_nil, eraseInternalEvents_append first, hidem, hrest]
    · refine ⟨0, [], m, eraseInternalEvents (owed ++ output), .nil m,
        ⟨n + 1, tr ++ output, K, trace, reach', p, ?_⟩, ?_, fun _ => ?_⟩
      · rw [eraseInternalEvents_append, erase_idem, ← eraseInternalEvents_append,
          ← List.append_assoc, eraseInternalEvents_append _ output, eq,
          ← eraseInternalEvents_append]
      · rw [List.nil_append, erase_idem]
      · exact hle _ _ ⟨rel0, output, e, rfl, rfl, hc⟩
  · rintro t m owed ⟨n, tr, K, trace, reach, p, eq⟩ - output final e
    obtain ⟨k, before, σ, last, q, hend, h⟩ := F.finishes reach e
    obtain ⟨y, hy, rfl⟩ := relSeg_from p q (relSeg_le_last p q (endsUpTo_last hend))
    refine ⟨k - K, y, σ, last, hy, hend, ?_⟩
    rw [eraseInternalEvents_append tr, ← eq, ← eraseInternalEvents_append, List.append_assoc,
      List.append_assoc, eraseInternalEvents_append trace, eraseInternalEvents_append trace] at h
    exact List.append_cancel_left h
  · rintro t m owed ⟨n, tr, K, trace, reach, p, eq⟩ - -
    obtain ⟨k, x, σ, q, h⟩ := F.emits reach
    by_cases hk : K ≤ k
    · obtain ⟨y, hy, rfl⟩ := relSeg_from p q hk
      refine ⟨k - K, y, σ, hy, ?_⟩
      rcases h with pre | ⟨last, final, hend, pre⟩
      · left
        rw [← eq, eraseInternalEvents_append, eraseInternalEvents_append,
          List.prefix_append_right_inj] at pre
        exact pre
      · refine .inr ⟨last, final, hend, ?_⟩
        rw [← eq, List.append_assoc, eraseInternalEvents_append, eraseInternalEvents_append trace,
          List.prefix_append_right_inj] at pre
        exact pre
    · rcases h with pre | ⟨last, final, hend, -⟩
      · obtain ⟨y, -, rfl⟩ := relSeg_from q p (by omega)
        have := pre.length_le
        rw [← eq, eraseInternalEvents_append, eraseInternalEvents_append] at this
        simp only [List.length_append] at this
        have h0 : eraseInternalEvents owed = [] := List.eq_nil_of_length_eq_zero (by omega)
        exact ⟨0, [], m, .nil m, .inl (by rw [h0]; exact List.nil_prefix)⟩
      · exact absurd (relSeg_le_last p q (endsUpTo_last hend)) hk
  · exact ⟨0, [], 0, [], .nil s0, .nil σ0, rfl⟩
  · rintro t m owed ⟨n, tr, K, trace, reach, p, eq⟩
    exact F.guarded reach
  · rintro t m owed ⟨n, tr, K, trace, reach, p, eq⟩ h1 h2 h3
    obtain ⟨k, x, σ, q, hs⟩ := F.dead reach h1 h2 h3
    obtain ⟨y, hy, -⟩ := relSeg_from p q
      (relSeg_le_last p q (by rintro ⟨o, s', e'⟩; rw [hs] at e'; cases e'))
    exact ⟨k - K, y, σ, hy, hs⟩

end BeamcProofs.Top
