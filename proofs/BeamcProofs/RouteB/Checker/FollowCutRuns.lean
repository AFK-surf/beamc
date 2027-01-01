import BeamcProofs.RouteB.Checker.FollowCut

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
