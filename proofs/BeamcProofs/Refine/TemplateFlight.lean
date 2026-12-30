/-
# Template simulations from instances that finish

`TemplateSim` (`Refine/TemplateSim.lean`) asks of the in-flight relation that **every** middle
step stays in flight with a smaller rank or completes the instance. This file builds such an
in-flight relation from one inductive fact per in-flight state, independently of any particular
middle semantics:

`Flight R stop inv r m s owed` — from `m`, over the source state `s`, owing `owed`, every middle
step either completes the instance (a source segment of at least one step emitting what is owed
and the step's events, to a boundary `R`) or stays in flight at a smaller rank; every middle end
is matched by the source; what is owed the source emits; `m` steps, ends or is at a stop (`stop`:
the permitted middle terminals, for progress); and `m` satisfies `inv` (e.g. the call-site guard
the next hop's composition needs).

**Ranks.** A relational middle step (a runtime call, a frame entry with an unconstrained spill
area) may have infinitely many post-states, each followed by a run of its own length, so no
number bounds the steps left over all post-states. The rank is a pair ordered lexicographically
(`RLt`, `Prod.Lex`): the first component counts the relational steps left, the second the
determined steps before the next one.

* `templateSim_of_flight`: if every boundary finishes, `Rin m s owed := ∃ r, Flight … r m s owed`,
  ranked by the least such `r` (`finRank`), is a `TemplateSim` (whose `sim` is the hop's
  `RankedSimulationRel`, and whose `deadEnd` gives progress);
* `flight_inv`: every state in flight satisfies `inv`;
* `flight_stuckLocal`: a state in flight steps, ends or is at a stop (`TemplateSim.deadEnd`'s local
  fact, with `midStop := stop`);
* `Flight.prepend`: a source step without language-level events before an in-flight state.

Used by the F0 hop (`Sim/F0/FinishMach.lean`, `Sim/F0/Hop.lean`; F0 ledger rows 21 and 22).
-/
import BeamcProofs.Refine.TemplateSim

namespace BeamcProofs.Top

open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.FullPassSound (StepFn Segment eraseInternalEvents eraseInternalEvents_append)

/-! ## Ranks -/

/-- The lexicographic order on pairs of numbers (the rank of `TemplateSim`). -/
abbrev RLt : Nat × Nat → Nat × Nat → Prop := Prod.Lex (· < ·) (· < ·)

theorem rlt_iff {p q : Nat × Nat} : RLt p q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) :=
  Prod.lex_def

theorem rlt_left {a a' b b' : Nat} (h : a < a') : RLt (a, b) (a', b') := rlt_iff.mpr (.inl h)

theorem rlt_right {a b b' : Nat} (h : b < b') : RLt (a, b) (a, b') := rlt_iff.mpr (.inr ⟨rfl, h⟩)

theorem rlt_wf : WellFounded RLt := by
  constructor
  intro ⟨a, b⟩
  induction a using Nat.strong_induction_on generalizing b with
  | _ a iha =>
    induction b using Nat.strong_induction_on with
    | _ b ihb =>
      refine Acc.intro _ (fun ⟨a', b'⟩ h => ?_)
      rcases rlt_iff.mp h with h | ⟨h1, h2⟩
      · exact iha a' h b'
      · have e : a' = a := h1
        subst e
        exact ihb b' h2

theorem rlt_trans {a b c : Nat × Nat} (h1 : RLt a b) (h2 : RLt b c) : RLt a c := by
  rw [rlt_iff] at *; omega

theorem rlt_total (a b : Nat × Nat) : RLt a b ∨ a = b ∨ RLt b a := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  rw [rlt_iff, rlt_iff]
  simp only [Prod.mk.injEq]
  omega

section

variable {M S : Type} (midEdge : M → Trace → M → Prop) (midEnds : M → Trace → Final → Prop)
  (low : StepFn S) (R : M → S → Prop) (stop : M → Prop) (inv : M → Prop)

/-- A middle step completes the instance: a source segment of at least one step, emitting what
was owed and the step's events, to a boundary. -/
def Completes (s : S) (owed : Trace) (m' : M) : Prop :=
  ∃ n sourceTrace s', 0 < n ∧ Segment (resumeStep low) s n sourceTrace s' ∧
    eraseInternalEvents sourceTrace = eraseInternalEvents owed ∧ R m' s'

/-- A middle end is matched by a source run ending in the same result, up to exit stack traces
(`EndsUpTo`, `SCOPE-STACKTRACE`); the events before the end are matched exactly. -/
def EndMatched (s : S) (owed output : Trace) (final : Final) : Prop :=
  ∃ n before last s', Segment (resumeStep low) s n before s' ∧
    EndsUpTo (stepEnds (resumeStep low)) s' last final ∧
    eraseInternalEvents (before ++ last) = eraseInternalEvents (owed ++ output)

/-- **An instance in flight that finishes**, at rank `r`: every middle step completes the
instance or stays in flight at a smaller rank (`next` assigns the successors their ranks), every
middle end is matched, what is owed is realized, and the state steps, ends or is at a stop. -/
inductive Flight : Nat × Nat → M → S → Trace → Prop where
  | intro {r : Nat × Nat} {m : M} {s : S} {owed : Trace} (next : M → Trace → Nat × Nat)
      (lt : ∀ tr m', midEdge m tr m' → ¬ Completes low R s (owed ++ tr) m' →
        RLt (next m' tr) r)
      (step : ∀ tr m', midEdge m tr m' → ¬ Completes low R s (owed ++ tr) m' →
        Flight (next m' tr) m' s (owed ++ tr))
      (ends : ∀ output final, midEnds m output final → EndMatched low s owed output final)
      (realize : owed ≠ [] →
        Realized (stepEdge (resumeStep low)) (stepEnds (resumeStep low)) s owed)
      (live : (∃ trace m', midEdge m trace m') ∨ (∃ output final, midEnds m output final) ∨
        stop m)
      (holds : inv m) :
      Flight r m s owed

variable {midEdge midEnds low R stop inv}

namespace Flight

theorem steps {r : Nat × Nat} {m : M} {s : S} {owed : Trace}
    (h : Flight midEdge midEnds low R stop inv r m s owed) {trace : Trace} {m' : M}
    (e : midEdge m trace m') :
    Completes low R s (owed ++ trace) m' ∨
      ∃ r', RLt r' r ∧ Flight midEdge midEnds low R stop inv r' m' s (owed ++ trace) := by
  cases h with
  | intro next lt step _ _ _ _ =>
    by_cases done : Completes low R s (owed ++ trace) m'
    · exact .inl done
    · exact .inr ⟨_, lt _ _ e done, step _ _ e done⟩

theorem ends' {r : Nat × Nat} {m : M} {s : S} {owed : Trace}
    (h : Flight midEdge midEnds low R stop inv r m s owed) {output : Trace} {final : Final}
    (e : midEnds m output final) : EndMatched low s owed output final := by
  cases h with
  | intro _ _ _ en _ _ _ => exact en _ _ e

theorem realized {r : Nat × Nat} {m : M} {s : S} {owed : Trace}
    (h : Flight midEdge midEnds low R stop inv r m s owed) (owes : owed ≠ []) :
    Realized (stepEdge (resumeStep low)) (stepEnds (resumeStep low)) s owed := by
  cases h with
  | intro _ _ _ _ re _ _ => exact re owes

theorem live' {r : Nat × Nat} {m : M} {s : S} {owed : Trace}
    (h : Flight midEdge midEnds low R stop inv r m s owed) :
    (∃ trace m', midEdge m trace m') ∨ (∃ output final, midEnds m output final) ∨ stop m := by
  cases h with
  | intro _ _ _ _ _ lv _ => exact lv

theorem inv' {r : Nat × Nat} {m : M} {s : S} {owed : Trace}
    (h : Flight midEdge midEnds low R stop inv r m s owed) : inv m := by
  cases h with
  | intro _ _ _ _ _ _ hi => exact hi

/-- Builds `Flight` from a choice, per middle step, of completing or a smaller rank. -/
theorem mk' {r : Nat × Nat} {m : M} {s : S} {owed : Trace}
    (st : ∀ trace m', midEdge m trace m' → Completes low R s (owed ++ trace) m' ∨
      ∃ r', RLt r' r ∧ Flight midEdge midEnds low R stop inv r' m' s (owed ++ trace))
    (en : ∀ output final, midEnds m output final → EndMatched low s owed output final)
    (re : owed ≠ [] → Realized (stepEdge (resumeStep low)) (stepEnds (resumeStep low)) s owed)
    (lv : (∃ trace m', midEdge m trace m') ∨ (∃ output final, midEnds m output final) ∨ stop m)
    (hi : inv m) :
    Flight midEdge midEnds low R stop inv r m s owed := by
  classical
  refine .intro (fun m' tr =>
      if h : ∃ r', RLt r' r ∧ Flight midEdge midEnds low R stop inv r' m' s (owed ++ tr) then h.choose
      else r) (fun tr m' e nc => ?_) (fun tr m' e nc => ?_) en re lv hi
  · have h := (st tr m' e).resolve_left nc
    simp only [dif_pos h]
    exact h.choose_spec.1
  · have h := (st tr m' e).resolve_left nc
    simp only [dif_pos h]
    exact h.choose_spec.2

/-- A larger rank is weaker. -/
theorem mono {r : Nat × Nat} {m : M} {s : S} {owed : Trace}
    (h : Flight midEdge midEnds low R stop inv r m s owed) {r' : Nat × Nat} (lt : RLt r r') :
    Flight midEdge midEnds low R stop inv r' m s owed := by
  cases h with
  | intro next lt' step en re lv hi =>
    exact .intro next (fun tr m' e nc => rlt_trans (lt' tr m' e nc) lt) step en re lv hi

/-- **A middle step that is the only one**: if every step from `m` is `trace` to `m₁`, `m` does
not end, and `m₁` finishes at rank `r₁ < r`, then `m` finishes at rank `r`. -/
theorem cons {r r₁ : Nat × Nat} {m m₁ : M} {s : S} {owed trace : Trace}
    (step : midEdge m trace m₁)
    (uniq : ∀ trace' m', midEdge m trace' m' → trace' = trace ∧ m' = m₁)
    (noEnd : ∀ output final, ¬ midEnds m output final)
    (realize : owed ≠ [] → Realized (stepEdge (resumeStep low)) (stepEnds (resumeStep low)) s owed)
    (next : Flight midEdge midEnds low R stop inv r₁ m₁ s (owed ++ trace)) (lt : RLt r₁ r)
    (hi : inv m) :
    Flight midEdge midEnds low R stop inv r m s owed := by
  refine mk' (fun trace' m' e => ?_) (fun output final e => (noEnd _ _ e).elim) realize
    (.inl ⟨_, _, step⟩) hi
  obtain ⟨rfl, rfl⟩ := uniq _ _ e
  exact .inr ⟨r₁, lt, next⟩

/-- **A middle step that is the only one and completes the instance.** -/
theorem last {r : Nat × Nat} {m m₁ : M} {s : S} {owed trace : Trace}
    (step : midEdge m trace m₁)
    (uniq : ∀ trace' m', midEdge m trace' m' → trace' = trace ∧ m' = m₁)
    (noEnd : ∀ output final, ¬ midEnds m output final)
    (realize : owed ≠ [] → Realized (stepEdge (resumeStep low)) (stepEnds (resumeStep low)) s owed)
    (done : Completes low R s (owed ++ trace) m₁) (hi : inv m) :
    Flight midEdge midEnds low R stop inv r m s owed := by
  refine mk' (fun trace' m' e => ?_) (fun output final e => (noEnd _ _ e).elim) realize
    (.inl ⟨_, _, step⟩) hi
  obtain ⟨rfl, rfl⟩ := uniq _ _ e
  exact .inl done

end Flight

/-! ## A silent source step before an instance -/

section Prepend

variable {t t₁ : S} {tr₀ : Trace}

theorem Completes.prepend (first : resumeStep low t = .next tr₀ t₁)
    (silent : eraseInternalEvents tr₀ = []) {owed : Trace} {m' : M}
    (h : Completes low R t₁ owed m') : Completes low R t owed m' := by
  obtain ⟨n, st, s', _, seg, er, r⟩ := h
  refine ⟨n + 1, tr₀ ++ st, s', Nat.succ_pos _, .cons first seg, ?_, r⟩
  rw [eraseInternalEvents_append, silent, List.nil_append, er]

theorem EndMatched.prepend (first : resumeStep low t = .next tr₀ t₁)
    (silent : eraseInternalEvents tr₀ = []) {owed output : Trace} {final : Final}
    (h : EndMatched low t₁ owed output final) : EndMatched low t owed output final := by
  obtain ⟨n, before, last, s', seg, done, er⟩ := h
  refine ⟨n + 1, tr₀ ++ before, last, s', .cons first seg, done, ?_⟩
  rw [List.append_assoc, eraseInternalEvents_append, silent, List.nil_append]
  exact er

theorem Realized.prepend (first : resumeStep low t = .next tr₀ t₁)
    (silent : eraseInternalEvents tr₀ = []) {owed : Trace}
    (h : Realized (stepEdge (resumeStep low)) (stepEnds (resumeStep low)) t₁ owed) :
    Realized (stepEdge (resumeStep low)) (stepEnds (resumeStep low)) t owed := by
  obtain ⟨k, trace, m', path, h⟩ := h
  refine ⟨k + 1, tr₀ ++ trace, m', .cons first path, ?_⟩
  rcases h with h | ⟨last, final, e, h⟩
  · left
    rw [eraseInternalEvents_append, silent, List.nil_append]
    exact h
  · right
    refine ⟨last, final, e, ?_⟩
    rw [List.append_assoc, eraseInternalEvents_append, silent, List.nil_append]
    exact h

/-- **A source step without language-level events before an in-flight state** keeps it in
flight at the same rank. -/
theorem Flight.prepend (first : resumeStep low t = .next tr₀ t₁)
    (silent : eraseInternalEvents tr₀ = []) {r : Nat × Nat} {m : M} {owed : Trace}
    (h : Flight midEdge midEnds low R stop inv r m t₁ owed) : Flight midEdge midEnds low R stop inv r m t owed := by
  -- `t₁` is an index of `Flight`: generalize it.
  suffices key : ∀ {r m t₁' owed}, Flight midEdge midEnds low R stop inv r m t₁' owed → t₁' = t₁ →
      Flight midEdge midEnds low R stop inv r m t owed from key h rfl
  intro r m t₁' owed h
  induction h with
  | intro next lt step en re lv hi ih =>
    intro e
    subst e
    refine .intro next (fun tr m' ed nc => lt tr m' ed (fun c => nc (c.prepend first silent)))
      (fun tr m' ed nc => ih tr m' ed (fun c => nc (c.prepend first silent)) rfl)
      (fun output final ee => (en output final ee).prepend first silent)
      (fun owes => Realized.prepend first silent (re owes)) lv hi

end Prepend

/-! ## The ranked simulation -/

/-- The least rank at which a state finishes (lexicographically: the least first component,
then the least second one). -/
noncomputable def finRank (m : M) (s : S) (owed : Trace) : Nat × Nat := by
  classical
  exact if h : ∃ a b, Flight midEdge midEnds low R stop inv (a, b) m s owed then
    (Nat.find h, Nat.find (Nat.find_spec h)) else (0, 0)

theorem finRank_spec {r : Nat × Nat} {m : M} {s : S} {owed : Trace}
    (h : Flight midEdge midEnds low R stop inv r m s owed) :
    Flight midEdge midEnds low R stop inv
        (finRank (midEdge := midEdge) (midEnds := midEnds) (low := low) (R := R) (stop := stop) (inv := inv)
          m s owed) m s owed ∧
      (RLt (finRank (midEdge := midEdge) (midEnds := midEnds) (low := low) (R := R)
          (stop := stop) (inv := inv) m s owed) r ∨
        finRank (midEdge := midEdge) (midEnds := midEnds) (low := low) (R := R) (stop := stop) (inv := inv)
          m s owed = r) := by
  classical
  have ex : ∃ a b, Flight midEdge midEnds low R stop inv (a, b) m s owed := ⟨r.1, r.2, h⟩
  unfold finRank
  rw [dif_pos ex]
  refine ⟨Nat.find_spec (Nat.find_spec ex), ?_⟩
  have ha : Nat.find ex ≤ r.1 := Nat.find_min' ex ⟨r.2, h⟩
  rcases Nat.lt_or_eq_of_le ha with lt | eq
  · exact .inl (rlt_iff.mpr (.inl lt))
  · have hb : Nat.find (Nat.find_spec ex) ≤ r.2 := by
      apply Nat.find_min'
      rw [eq]; exact h
    rcases Nat.lt_or_eq_of_le hb with lt' | eq'
    · exact .inl (rlt_iff.mpr (.inr ⟨eq, lt'⟩))
    · exact .inr (Prod.ext eq eq')

/-- **The template simulation** from boundaries that finish: in flight when the instance
finishes (`Rin m s owed := ∃ r, Flight … r m s owed`), ranked lexicographically by the least
such rank. -/
theorem templateSim_of_flight
    (enter : ∀ {m s}, R m s → ∃ r, Flight midEdge midEnds low R stop inv r m s []) :
    TemplateSim midEdge midEnds low R
      (fun m s owed => ∃ r, Flight midEdge midEnds low R stop inv r m s owed) RLt
      (finRank (midEdge := midEdge) (midEnds := midEnds) (low := low) (R := R) (stop := stop)
        (inv := inv)) where
  wf := rlt_wf
  trans := rlt_trans
  total := rlt_total
  enter h := enter h
  step := by
    intro m s owed related trace m' executed
    obtain ⟨r, h⟩ := related
    obtain ⟨least, -⟩ := finRank_spec h
    rcases least.steps executed with done | ⟨r', lt, fin⟩
    · exact .inr done
    · refine .inl ⟨⟨r', fin⟩, ?_⟩
      obtain ⟨-, le⟩ := finRank_spec fin
      rcases le with lt' | eq
      · exact rlt_trans lt' lt
      · rw [eq]; exact lt
  ends := by
    intro m s owed related output final executed
    obtain ⟨r, h⟩ := related
    exact h.ends' executed
  realize := by
    intro m s owed related owes
    obtain ⟨r, h⟩ := related
    exact h.realized owes

/-- Every state in flight satisfies the invariant (the hop's `guard`, `compose`'s `hopGuard`). -/
theorem flight_inv {m : M} {s : S} {owed : Trace}
    (related : ∃ r, Flight midEdge midEnds low R stop inv r m s owed) : inv m := by
  obtain ⟨r, h⟩ := related
  exact h.inv'

/-- **No dead ends** (`TemplateSim.deadEnd`'s `stuckLocal`, `midStop := stop`): a state in flight
steps, ends or is at a stop. -/
theorem flight_stuckLocal {m : M} {s : S} {owed : Trace}
    (related : ∃ r, Flight midEdge midEnds low R stop inv r m s owed)
    (noStep : ¬ ∃ trace m', midEdge m trace m') (noEnd : ¬ ∃ last final, midEnds m last final)
    (noStop : ¬ stop m) :
    low s = .stuck ∨ ∃ trace s', resumeStep low s = .next trace s' ∧ low s' = .stuck := by
  obtain ⟨r, h⟩ := related
  rcases h.live' with st | en | sp
  · exact (noStep st).elim
  · exact (noEnd en).elim
  · exact (noStop sp).elim

end

end BeamcProofs.Top
