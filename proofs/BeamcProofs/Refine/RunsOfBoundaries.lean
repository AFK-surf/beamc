import BeamcProofs.Refine.HopOfRuns

/-!
# `RunFacts` from boundaries on each run (COMPOSE-CUT-TRACE; G7)

The cut hop follows a run of the target from one walk boundary to the next (a macro step). This
file takes such a following of every run from `s0` (`Boundaries`) to the first three of
`HopOfRuns.RunFacts`: (a) `emits`, (b) `silent`, (c) `finishes`, which are about every reached state,
those inside a macro step included. What the boundaries do not say about the inside of a macro step
is `MacroSteps` and `Resettles`:

1. `MacroSteps.later`: on an infinite run, a boundary after every position;
2. `Resettles`: a position inside a macro step that has emitted: some run emits the same and is at a
   boundary (the continuation that emits nothing more and reaches the next one);
3. `MacroSteps.endsIn`: an end at a position inside a macro step that has not emitted is matched from
   the source at the boundary before it;
4. `MacroSteps.noEnds`: no end at a position inside a macro step that has emitted.

Where every emitting step ends at a boundary, 2 and 4 are vacuous (`Boundaries.quiet_of_emit`); they
are for the steps where it does not (a tail `ApplyMfa`: `FrameExit; TailJmpInd` after the resolver).
-/

namespace BeamcProofs.Top

open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.FullPassSound (StepFn eraseInternalEvents
  eraseInternalEvents_append)

variable {T S : Type}

/-- Position `k` is on a run of length `len` (`none`: infinite). -/
def InLen (len : Option Nat) (k : Nat) : Prop := ∀ n, len = some n → k ≤ n

theorem InLen.le {len : Option Nat} {k k' : Nat} (h : InLen len k') (hk : k ≤ k') : InLen len k :=
  fun n e => Nat.le_trans hk (h n e)

/-- A run of the target from `s0`: finite, or infinite. -/
structure Traj (edge : T → Trace → T → Prop) (s0 : T) where
  st : Nat → T
  ev : Nat → Trace
  len : Option Nat
  start : st 0 = s0
  step : ∀ k, InLen len (k + 1) → edge (st k) (ev k) (st (k + 1))

/-- **A run followed at its boundaries**: at a boundary `k` the source is at `σ`, owing `o`, with a
rank `w` (`rel k σ o w`); from a boundary to the next one the source moves, or its rank drops. -/
structure Boundaries {edge : T → Trace → T → Prop} {s0 : T} (ends : T → Trace → Final → Prop)
    (step : StepFn S) (σ0 : S) (τ : Traj edge s0) where
  W : Type
  lt : W → W → Prop
  wf : WellFounded lt
  B : Nat → Prop
  rel : Nat → S → Trace → W → Prop
  zero : B 0
  start : ∃ w, rel 0 σ0 [] w
  next : ∀ {k k' σ o w}, rel k σ o w → k < k' → B k' → (∀ j, k < j → j < k' → ¬ B j) →
    InLen τ.len k' → ∃ K tr σ' o' w', RelSeg (stepEdge step) σ K tr σ' ∧ rel k' σ' o' w' ∧
      eraseInternalEvents (o ++ runEvents (fun i => τ.ev (k + i)) (k' - k)) =
        eraseInternalEvents (tr ++ o') ∧ (K = 0 → lt w' w)
  realize : ∀ {k σ o w}, rel k σ o w → Realized (stepEdge step) (EndsUpTo (stepEnds step)) σ o
  endsAt : ∀ {k σ o w output final}, rel k σ o w → ends (τ.st k) output final →
    ∃ K before σ' last, RelSeg (stepEdge step) σ K before σ' ∧
      EndsUpTo (stepEnds step) σ' last final ∧
      eraseInternalEvents (before ++ last) = eraseInternalEvents (o ++ output)

section
variable {edge : T → Trace → T → Prop} {ends : T → Trace → Final → Prop} {step : StepFn S}
  {s0 : T} {σ0 : S} {τ : Traj edge s0}

/-- `k` is the last boundary up to `j`. -/
def Boundaries.Last (D : Boundaries ends step σ0 τ) (k j : Nat) : Prop :=
  k ≤ j ∧ D.B k ∧ ∀ i, k < i → i ≤ j → ¬ D.B i

/-- The run has emitted nothing from `k` to `j`. -/
def Quiet (τ : Traj edge s0) (k j : Nat) : Prop :=
  eraseInternalEvents (runEvents τ.ev k) = eraseInternalEvents (runEvents τ.ev j)

/-- **What a run's macro steps owe** beyond their boundaries. -/
structure MacroSteps (D : Boundaries ends step σ0 τ) : Prop where
  /-- 1. A macro step is finite. -/
  later : τ.len = none → ∀ k, ∃ k', k < k' ∧ D.B k'
  /-- 3. An end inside a macro step that has not emitted. -/
  endsIn : ∀ {k j σ o w output final}, D.Last k j → k < j → InLen τ.len j → Quiet τ k j →
    D.rel k σ o w → ends (τ.st j) output final →
    ∃ K before σ' last, RelSeg (stepEdge step) σ K before σ' ∧
      EndsUpTo (stepEnds step) σ' last final ∧
      eraseInternalEvents (before ++ last) = eraseInternalEvents (o ++ output)
  /-- 4. No end inside a macro step that has emitted. -/
  noEnds : ∀ {k j output final}, D.Last k j → InLen τ.len j → ¬ Quiet τ k j →
    ¬ ends (τ.st j) output final

/-- 2. **A macro step that has emitted can reach a boundary emitting nothing more**, on some run. -/
def Resettles (fam : ∀ τ : Traj edge s0, Boundaries ends step σ0 τ) : Prop :=
  ∀ (τ : Traj edge s0) {k j}, (fam τ).Last k j → InLen τ.len j → ¬ Quiet τ k j →
    ∃ (τ' : Traj edge s0) (k' : Nat), InLen τ'.len k' ∧ (fam τ').B k' ∧
      eraseInternalEvents (runEvents τ'.ev k') = eraseInternalEvents (runEvents τ.ev j)

/-- **A run whose every emitting step ends at a boundary** has emitted nothing inside a macro step:
2 and 4 hold of it vacuously. -/
theorem Boundaries.quiet_of_emit (D : Boundaries ends step σ0 τ)
    (emit : ∀ i, InLen τ.len (i + 1) → eraseInternalEvents (τ.ev i) ≠ [] → D.B (i + 1))
    {k j : Nat} (h : D.Last k j) (hin : InLen τ.len j) : Quiet τ k j := by
  have go : ∀ d, k + d ≤ j → Quiet τ k (k + d) := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      have hs : eraseInternalEvents (τ.ev (k + d)) = [] := by
        by_contra hne
        exact h.2.2 (k + d + 1) (by omega) (by omega) (emit (k + d) (hin.le (by omega)) hne)
      have h1 := ih (by omega)
      unfold Quiet at h1 ⊢
      rw [← Nat.add_assoc, runEvents_succ, eraseInternalEvents_append, hs, List.append_nil]
      exact h1
  have := go (j - k) (by have := h.1; omega)
  rwa [show k + (j - k) = j by have := h.1; omega] at this

theorem Boundaries.exists_last (D : Boundaries ends step σ0 τ) : ∀ j, ∃ k, D.Last k j
  | 0 => ⟨0, Nat.le_refl _, D.zero, fun i h1 h2 => by omega⟩
  | j + 1 => by
    by_cases h : D.B (j + 1)
    · exact ⟨j + 1, Nat.le_refl _, h, fun i h1 h2 => by omega⟩
    · obtain ⟨k, h1, h2, h3⟩ := D.exists_last j
      refine ⟨k, by omega, h2, fun i hi hi' => ?_⟩
      by_cases e : i = j + 1
      · rw [e]; exact h
      · exact h3 i hi (by omega)

/-- The source at a boundary: what it has emitted and owes is what the run has emitted. -/
def Boundaries.At (D : Boundaries ends step σ0 τ) (k K : Nat) (trace : Trace) (σ : S) (o : Trace)
    (w : D.W) : Prop :=
  RelSeg (stepEdge step) σ0 K trace σ ∧ D.rel k σ o w ∧
    eraseInternalEvents (trace ++ o) = eraseInternalEvents (runEvents τ.ev k)

/-- From a boundary to the next one. -/
theorem Boundaries.At.next {D : Boundaries ends step σ0 τ} {k k' K : Nat} {trace o : Trace} {σ : S}
    {w : D.W} (h : D.At k K trace σ o w) (hk : k < k') (hB : D.B k')
    (hno : ∀ j, k < j → j < k' → ¬ D.B j) (hin : InLen τ.len k') :
    ∃ K' trace' σ' o' w', D.At k' K' trace' σ' o' w' ∧ (K < K' ∨ K' = K ∧ D.lt w' w) := by
  obtain ⟨p, r, e⟩ := h
  obtain ⟨n, tr, σ', o', w', q, r', e', hw⟩ := D.next r hk hB hno hin
  refine ⟨K + n, trace ++ tr, σ', o', w', ⟨p.append q, r', ?_⟩, ?_⟩
  · have hsplit := runEvents_add τ.ev k (k' - k)
    rw [show k + (k' - k) = k' by omega] at hsplit
    rw [hsplit, eraseInternalEvents_append _ (runEvents _ (k' - k)), ← e,
      ← eraseInternalEvents_append, List.append_assoc, List.append_assoc,
      eraseInternalEvents_append trace, eraseInternalEvents_append trace, e']
  · by_cases hn : n = 0
    · exact .inr ⟨by omega, hw hn⟩
    · exact .inl (by omega)

/-- Every boundary of the run is followed. -/
theorem Boundaries.settled (D : Boundaries ends step σ0 τ) (k : Nat) (hB : D.B k)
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

/-- What the source owes at a boundary it emits, so it emits what the run has. -/
theorem Boundaries.At.realized {D : Boundaries ends step σ0 τ} {k K : Nat} {trace o tr : Trace}
    {σ : S} {w : D.W} (h : D.At k K trace σ o w)
    (e : eraseInternalEvents (runEvents τ.ev k) = eraseInternalEvents tr) :
    Realized (stepEdge step) (EndsUpTo (stepEnds step)) σ0 tr := by
  obtain ⟨p, r, e'⟩ := h
  obtain ⟨n, y, σ', q, hq⟩ := D.realize r
  refine ⟨K + n, trace ++ y, σ', p.append q, ?_⟩
  rw [← e, ← e', eraseInternalEvents_append, eraseInternalEvents_append]
  rcases hq with pre | ⟨last, final, hend, pre⟩
  · exact .inl ((List.prefix_append_right_inj _).mpr pre)
  · refine .inr ⟨last, final, hend, ?_⟩
    rw [List.append_assoc, eraseInternalEvents_append trace]
    exact (List.prefix_append_right_inj _).mpr pre

/-- On an infinite run the source moves again after every boundary. -/
theorem Boundaries.At.moves {D : Boundaries ends step σ0 τ} (M : MacroSteps D)
    (hinf : τ.len = none) (w : D.W) : ∀ {k K trace σ o}, D.At k K trace σ o w →
    ∃ k' K' trace' σ' o' w', D.At k' K' trace' σ' o' w' ∧ K < K' := by
  induction w using D.wf.induction with
  | _ w ih =>
    intro k K trace σ o h
    classical
    have ex := M.later hinf k
    obtain ⟨hk, hB⟩ := Nat.find_spec ex
    obtain ⟨K', trace', σ', o', w', h', hm⟩ := h.next hk hB
      (fun j hj hj' hBj => Nat.find_min ex hj' ⟨hj, hBj⟩)
      (fun n e => by rw [hinf] at e; cases e)
    rcases hm with hm | ⟨rfl, hw⟩
    · exact ⟨_, K', trace', σ', o', w', h', hm⟩
    · exact ih w' hw h'

end

/-- A finite path as a run. -/
theorem exists_traj {edge : T → Trace → T → Prop} {a c : T} {n : Nat} {tr : Trace}
    (p : RelSeg edge a n tr c) :
    ∃ τ : Traj edge a, τ.len = some n ∧ τ.st n = c ∧ runEvents τ.ev n = tr := by
  induction p with
  | nil m =>
    exact ⟨⟨fun _ => m, fun _ => [], some 0, rfl, fun k h => absurd (h 0 rfl) (by omega)⟩, rfl, rfl,
      runEvents_zero _⟩
  | @cons a b c n first rest s _ ih =>
    obtain ⟨τ, h1, h2, h3⟩ := ih
    refine ⟨⟨consSeq a τ.st, consSeq first τ.ev, some (n + 1), rfl, ?_⟩, rfl, h2, ?_⟩
    · intro k h
      cases k with
      | zero => show edge a first (τ.st 0); rw [τ.start]; exact s
      | succ k =>
        refine τ.step k (fun m e => ?_)
        rw [h1] at e
        cases e
        have := h (n + 1) rfl
        omega
    · rw [runEvents_consSeq, h3]

theorem runEvents_prefix (ev : Nat → Trace) {k n : Nat} (h : k ≤ n) :
    eraseInternalEvents (runEvents ev k) <+: eraseInternalEvents (runEvents ev n) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [runEvents_add, eraseInternalEvents_append]
  exact List.prefix_append _ _

theorem runEvents_quiet {ev : Nat → Trace} {N : Nat}
    (h : ∀ k, N ≤ k → eraseInternalEvents (ev k) = []) : ∀ k, N ≤ k →
      eraseInternalEvents (runEvents ev k) = eraseInternalEvents (runEvents ev N) := by
  intro k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc, runEvents_succ, eraseInternalEvents_append, h _ (by omega),
      List.append_nil]
    exact ih (by omega)

/-- **`RunFacts` from the boundaries**: a following of every run from `s0`, with what its macro steps
owe, gives (a), (b) and (c); the guard and the dead states are given. -/
theorem runFacts_of_boundaries {edge : T → Trace → T → Prop} {ends : T → Trace → Final → Prop}
    {step : StepFn S} {guard halt : T → Prop} {s0 : T} {σ0 : S}
    (fam : ∀ τ : Traj edge s0, Boundaries ends step σ0 τ)
    (macros : ∀ τ, MacroSteps (fam τ)) (resettles : Resettles fam)
    (guarded : ∀ {n tr t}, RelSeg edge s0 n tr t → guard t)
    (dead : ∀ {n tr t}, RelSeg edge s0 n tr t → (¬ ∃ output t', edge t output t') →
      (¬ ∃ output final, ends t output final) → ¬ halt t →
      ∃ k trace σ, RelSeg (stepEdge step) σ0 k trace σ ∧ step σ = .stuck) :
    RunFacts edge ends step guard halt s0 σ0 where
  emits := by
    intro n tr t p
    obtain ⟨τ, h1, -, rfl⟩ := exists_traj p
    have hin : InLen τ.len n := fun m e => by rw [h1] at e; cases e; exact Nat.le_refl _
    obtain ⟨k, hk⟩ := (fam τ).exists_last n
    by_cases hq : Quiet τ k n
    · obtain ⟨K, trace, σ, o, w, h⟩ := (fam τ).settled k hk.2.1 (hin.le hk.1)
      exact h.realized hq
    · obtain ⟨τ', k', hin', hB', e⟩ := resettles τ hk hin hq
      obtain ⟨K, trace, σ, o, w, h⟩ := (fam τ').settled k' hB' hin'
      exact h.realized e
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
        obtain ⟨k', K', trace', σ', o', w', h', hK'⟩ := h.moves (macros τ) rfl w
        exact ⟨k', K', trace', σ', o', w', h', by omega⟩
    obtain ⟨p, -, e⟩ := h
    obtain ⟨x, b, y, p1, -, rfl⟩ := relSeg_split p n hK
    refine ⟨x, b, p1, ?_⟩
    have h1 : eraseInternalEvents x <+: eraseInternalEvents (runEvents ev k) := by
      rw [show runEvents ev k = runEvents τ.ev k from rfl, ← e, List.append_assoc,
        eraseInternalEvents_append]
      exact List.prefix_append _ _
    refine h1.trans ?_
    rcases Nat.le_total k N with hk | hk
    · exact runEvents_prefix ev hk
    · rw [runEvents_quiet hN k hk]
  finishes := by
    intro n tr t output final p e
    obtain ⟨τ, h1, rfl, rfl⟩ := exists_traj p
    have hin : InLen τ.len n := fun m e => by rw [h1] at e; cases e; exact Nat.le_refl _
    obtain ⟨k, hk⟩ := (fam τ).exists_last n
    by_cases hq : Quiet τ k n
    · obtain ⟨K, trace, σ, o, w, q, r, e'⟩ := (fam τ).settled k hk.2.1 (hin.le hk.1)
      obtain ⟨m, before, σ', last, q', hend, h⟩ : ∃ m before σ' last,
          RelSeg (stepEdge step) σ m before σ' ∧ EndsUpTo (stepEnds step) σ' last final ∧
          eraseInternalEvents (before ++ last) = eraseInternalEvents (o ++ output) := by
        by_cases hkn : k = n
        · subst hkn; exact (fam τ).endsAt r e
        · exact (macros τ).endsIn hk (by have := hk.1; omega) hin hq r e
      refine ⟨K + m, trace ++ before, σ', last, q.append q', hend, ?_⟩
      rw [List.append_assoc, eraseInternalEvents_append trace, h, ← eraseInternalEvents_append,
        ← List.append_assoc, eraseInternalEvents_append _ output, e',
        eraseInternalEvents_append (runEvents τ.ev n), hq]
    · exact absurd e ((macros τ).noEnds hk hin hq)
  guarded := guarded
  dead := dead

end BeamcProofs.Top
