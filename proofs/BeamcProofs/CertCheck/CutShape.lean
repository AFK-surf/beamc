import BeamcProofs.CertCheck.TgtCover

/-! # The shape of a cut path (LV, CUT-SWITCH walk interface)

How the walk interface reads a listed path as a `CPath` (`RouteB/Checker/Sim.lean`), and the
prefix-determined obligation (rule 3) on that reading.

* index `j` is position `j` of the path's `ArmRun` trace (one tgt `MachEvStep` per segment step);
  `len` is the trace length, `choice j` the arm consumed there (`0` when none);
* the src progresses at a paired barrier step (`evBif` / `evSend` are visible, P1 12-14 18:05) and
  at the last step when the path moves the src (`f_blocks ≠ []` or an exit):
  `src j := barrierAt (tr[j].1) ∨ (j + 1 = len ∧ moves)`. Every `Barrier` step of an accepted
  path but a `B_BIFCMP` one is paired: the tgt walk records one `Bar` per paired barrier event and
  `path` rejects with `CC_SYNC` unless the src walk consumed them all
  (`ps.next_bar = ps.bars.len`); a `B_BIFCMP` barrier is a target-only epoch boundary with no
  source event, so `barrierAt` excludes it and counts exactly the paired barriers.
* `choiceAt tr j` is `0` both for a step that consumes no arm and past the trace's end; the
  lemmas use it only at positions inside both traces.

`run_prefix_det`: two runs from step 0 of one segment that agree on the choices through `i` visit
the same step `i`, end at `i + 1` together, and when they end there they are the same run with the
same arms (`ArmRun.arms_eq`); with the uniqueness of a cut's paths (`CutGood`, rule 4) they are
the same listed path, so the src progress and the end cut agree too. -/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutShape

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.ArmsReach

/-- The choice a trace records at position `j` (`0` past its end). -/
def choiceAt (tr : List (Nat × Nat)) (j : Nat) : Nat := ((tr[j]?).map (·.2)).getD 0

/-- Step `st` of `s` is a barrier the src pairs: any `Barrier` but the target-only `B_BIFCMP`
(an epoch boundary paired with no source event, `segprod.rs` `B_BIFCMP`). -/
def barrierAt (s : opt_verify.seg.Segment) (st : Nat) : Bool :=
  match s.steps.val[st]? with
  | some stp => match stp.kind with
    | .Barrier op _ _ _ => op != mach_verify.segprod.B_BIFCMP
    | _ => false
  | none => false

/-- The src progress of a path at position `j`. -/
def srcAt (s : opt_verify.seg.Segment) (tr : List (Nat × Nat)) (moves : Bool) (j : Nat) : Bool :=
  ((tr[j]?).map (fun p => barrierAt s p.1)).getD false || (decide (j + 1 = tr.length) && moves)

/-- A run's arms are determined by its trace. -/
theorem ArmRun.arms_eq {s st a1 t1} (r1 : ArmRun s st a1 t1) :
    ∀ {a2 t2}, ArmRun s st a2 t2 → t1 = t2 → a1 = a2 := by
  induction r1 with
  | stop hs hk =>
    intro a2 t2 r2 he
    cases r2 with
    | stop => rfl
    | fail hs' hk' _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | pass hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | float hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | branch hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | plain hs' hk' _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; exact hk'.elim
  | fail hs hk hf =>
    intro a2 t2 r2 he
    cases r2 with
    | stop hs' hk' => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | fail => rfl
    | pass => simp at he
    | float hs' _ hf' _ => rw [hs] at hs'; cases hs'; exact absurd hf' hf
    | branch hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | plain hs' hk' _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; exact hk'.elim
  | pass hs hk hf r ih =>
    intro a2 t2 r2 he
    cases r2 with
    | stop hs' hk' => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | fail => simp at he
    | pass hs' _ _ r' =>
      rw [hs] at hs'; cases hs'
      simp only [List.cons.injEq, true_and] at he
      rw [ih r' he]
    | float hs' _ hf' _ => rw [hs] at hs'; cases hs'; exact absurd hf' hf
    | branch hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | plain hs' hk' _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; exact hk'.elim
  | float hs hk hf r ih =>
    intro a2 t2 r2 he
    cases r2 with
    | stop hs' hk' => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | fail hs' _ hf' => rw [hs] at hs'; cases hs'; exact absurd hf hf'
    | pass hs' _ hf' _ => rw [hs] at hs'; cases hs'; exact absurd hf hf'
    | float hs' _ _ r' =>
      rw [hs] at hs'; cases hs'
      simp only [List.cons.injEq, true_and] at he
      exact ih r' he
    | branch hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | plain hs' hk' _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; exact hk'.elim
  | branch hs hk ha r ih =>
    intro a2 t2 r2 he
    cases r2 with
    | stop hs' hk' => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | fail hs' hk' _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | pass hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | float hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | branch hs' hk' ha' r' =>
      rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
      simp only [List.cons.injEq, Prod.mk.injEq, true_and] at he
      obtain ⟨hv, ht⟩ := he
      have ha2 := UScalar.eq_of_val_eq hv
      subst ha2
      rw [ih r' ht]
    | plain hs' hk' _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; exact hk'.elim
  | plain hs hk r ih =>
    intro a2 t2 r2 he
    cases r2 with
    | stop hs' hk' => rw [hs] at hs'; cases hs'; rw [hk'] at hk; exact hk.elim
    | fail hs' hk' _ => rw [hs] at hs'; cases hs'; rw [hk'] at hk; exact hk.elim
    | pass hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk'] at hk; exact hk.elim
    | float hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk'] at hk; exact hk.elim
    | branch hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk'] at hk; exact hk.elim
    | plain hs' _ r' =>
      rw [hs] at hs'; cases hs'
      simp only [List.cons.injEq, true_and] at he
      exact ih r' he

/-- **Prefix-determined, on runs**: two runs of one segment from the same step that agree on the
choices through `i` visit the same step `i` and end at `i + 1` together; ending there, they are the
same run with the same arms. -/
theorem run_prefix_det {s st a1 a2 t1 t2} (r1 : ArmRun s st a1 t1) (r2 : ArmRun s st a2 t2)
    {i} (h1 : i < t1.length) (h2 : i < t2.length)
    (hch : ∀ j, j ≤ i → choiceAt t1 j = choiceAt t2 j) :
    t1[i] = t2[i] ∧ (i + 1 = t1.length ↔ i + 1 = t2.length) ∧
      (i + 1 = t1.length → t1 = t2 ∧ a1 = a2) := by
  have hc : ∀ j (hj1 : j < t1.length) (hj2 : j < t2.length), j ≤ i → (t1[j]).2 = (t2[j]).2 := by
    intro j hj1 hj2 hj
    have := hch j hj
    simpa [choiceAt, List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2] using this
  obtain ⟨_, _, he, hl⟩ := r1.det r2 i h1 h2 hc
  refine ⟨he, hl, fun hend => ?_⟩
  have hlen : t1.length = t2.length := by have := hl.mp hend; omega
  have ht : t1 = t2 := by
    apply List.ext_getElem hlen
    intro j hj1 hj2
    obtain ⟨_, _, hej, _⟩ := r1.det r2 j hj1 hj2 (fun k hk1 hk2 hk => hc k hk1 hk2 (by omega))
    exact hej
  exact ⟨ht, ArmRun.arms_eq r1 r2 ht⟩

/-- **Prefix-determined (a)(b), on shapes**: with `srcAt` as the src progress, two runs that agree
on the choices through `i` agree on the src progress at `i` and on ending at `i + 1`, provided
equal arms mean equal `moves` (the same listed path, `CutGood`'s uniqueness); ending there, their
arms are equal (so they are the same path and end at the same cut). -/
theorem shape_determined {s st a1 a2 t1 t2} {m1 m2 : Bool}
    (r1 : ArmRun s st a1 t1) (r2 : ArmRun s st a2 t2) (same : a1 = a2 → m1 = m2)
    {i} (h1 : i < t1.length) (h2 : i < t2.length)
    (hch : ∀ j, j ≤ i → choiceAt t1 j = choiceAt t2 j) :
    srcAt s t1 m1 i = srcAt s t2 m2 i ∧ (i + 1 = t1.length ↔ i + 1 = t2.length) ∧
      (i + 1 = t1.length → a1 = a2) := by
  obtain ⟨he, hl, hend⟩ := run_prefix_det r1 r2 h1 h2 hch
  refine ⟨?_, hl, fun h => (hend h).2⟩
  unfold srcAt
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, he]
  by_cases hi : i + 1 = t1.length
  · have hm := same (hend hi).2
    rw [hm, decide_eq_true hi, decide_eq_true (hl.mp hi)]
  · rw [decide_eq_false hi, decide_eq_false (fun h => hi (hl.mpr h))]
    simp

/-- **Rank, on shapes**: a path whose src never progresses does not move the src. -/
theorem moves_false_of_src {s st a t} {m : Bool} (r : ArmRun s st a t)
    (hsrc : ∀ j, j < t.length → srcAt s t m j = false) : m = false := by
  have hne := r.ne_nil
  have hpos : 0 < t.length := List.length_pos_iff.mpr hne
  have := hsrc (t.length - 1) (by omega)
  unfold srcAt at this
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff] at this
  rcases this.2 with h | h
  · simp at h; omega
  · exact h

/-- A path whose src never progresses has no barrier step. -/
theorem no_barrier_of_src {s : opt_verify.seg.Segment} {t : List (Nat × Nat)} {m : Bool}
    (hsrc : ∀ j, j < t.length → srcAt s t m j = false) :
    ∀ j (hj : j < t.length), barrierAt s (t[j]).1 = false := by
  intro j hj
  have := hsrc j hj
  unfold srcAt at this
  rw [List.getElem?_eq_getElem hj] at this
  simp only [Option.map_some, Option.getD_some, Bool.or_eq_false_iff] at this
  exact this.1

end BeamcProofs.CertCheck.CutShape
