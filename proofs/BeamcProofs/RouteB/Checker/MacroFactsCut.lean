import BeamcProofs.RouteB.Checker.FollowCutRuns

/-!
# Relational `MacroFactsCut` and `SettlesCut` (`Wall 1 A2`)

Exact relational mirror of `RouteB/Checker/MacroFacts.lean` for `FollowedCut` / `BoundariesCut`
(`FollowCut.lean`, `FollowCutRuns.lean`), producing `MacroStepsCut` and `ResettlesCut` for
`FollowCutRuns.runFactsRel_of_boundariesCut`.
-/

namespace BeamcProofs.RouteB.Checker.MacroFactsCut

open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.FollowCut
open BeamcProofs.RouteB.Checker.FollowCutRuns
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Top
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}
  {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
  {σ0 : State World}

/-- **MACRO-FACTS of one followed CUT run.** -/
structure MacroFactsCut {τ : Traj (edgeW P mabi) s0}
    (F : FollowedCut P mabi drainPrefix σ0 τ) : Prop where
  followed : FollowedAtCut F
  /-- 1. A macro step is finite. -/
  later : τ.len = none → ∀ k, ∃ k', k < k' ∧ F.B k' ∧ ∀ j, k < j → j < k' → ¬ F.B j
  /-- 2. An emitting step ends at a boundary, or inside a resolver's call. -/
  emit : ∀ i, InLen τ.len (i + 1) → eraseInternalEvents (τ.ev i) ≠ [] →
    F.B (i + 1) ∨ MacroBounds.Resolved P τ.st i
  /-- 3. An end inside a macro step that has not emitted is matched from the boundary before it. -/
  endsIn : ∀ {k j σ o w output final}, F.boundaries.Last k j → InLen τ.len j → Quiet τ k j →
    MachEv.Ends P.arch mabi P.prog P.tbl (τ.st j) output final →
    ∀ {K trace}, F.boundaries.At k K trace σ o w →
      ∃ K' before σ' last,
        RelSeg (lowCut P.runtime P.prog.f0Adm drainPrefix P.code) σ K' before σ' ∧
        EndsUpTo (fun s last final => CutCompose.low P.runtime P.code s = .done last final) σ' last final ∧
        eraseInternalEvents (before ++ last) = eraseInternalEvents (o ++ output)
  /-- 4. No end inside a resolver's call. -/
  windowEnds : ∀ {j output final}, InLen τ.len j → MacroBounds.InWindow P τ.st j →
    ¬ MachEv.Ends P.arch mabi P.prog P.tbl (τ.st j) output final

/-- **5. A resolver's call can finish**, emitting nothing more, on some run. -/
def SettlesCut (F : ∀ τ : Traj (edgeW P mabi) s0, FollowedCut P mabi drainPrefix σ0 τ) : Prop :=
  ∀ (τ : Traj (edgeW P mabi) s0) {j}, InLen τ.len j → MacroBounds.InWindow P τ.st j →
    ∃ (τ' : Traj (edgeW P mabi) s0) (k' : Nat), InLen τ'.len k' ∧ (F τ').B k' ∧
      eraseInternalEvents (runEvents τ'.ev k') = eraseInternalEvents (runEvents τ.ev j)

/-- A position a resolver's call ends at is a boundary. -/
theorem b_of_afterWindow_cut {τ : Traj (edgeW P mabi) s0}
    {F : FollowedCut P mabi drainPrefix σ0 τ} (h : FollowedAtCut F)
    {i : Nat} (hr : MacroBounds.Resolved P τ.st i) : F.B (i + 4) := by
  rw [h.bounds]
  exact .inr (.inr (.inl ⟨i, hr, .inl rfl⟩))

/-- A tail call's resolver has a boundary at the `FrameExit` too. -/
theorem b_of_tailWindow_cut {τ : Traj (edgeW P mabi) s0}
    {F : FollowedCut P mabi drainPrefix σ0 τ} (h : FollowedAtCut F)
    {i : Nat} (hr : MacroBounds.Resolved P τ.st i) (ht : MacroBounds.AtTailResolver P (τ.st i)) :
    F.B (i + 3) := by
  rw [h.bounds]
  exact .inr (.inr (.inl ⟨i, hr, .inr ⟨rfl, ht⟩⟩))

/-- **Between boundaries a CUT run has emitted nothing, or is inside a resolver's call.** -/
theorem quiet_or_window_cut {τ : Traj (edgeW P mabi) s0}
    {F : FollowedCut P mabi drainPrefix σ0 τ} (h : MacroFactsCut F)
    {k j : Nat} (hl : F.boundaries.Last k j) (hnoB : ¬ F.B j) (hin : InLen τ.len j) :
    Quiet τ k j ∨ MacroBounds.InWindow P τ.st j := by
  have hlt_or_eq : ∀ i, k < i → i ≤ j → ¬ F.B i := fun i h1 h2 =>
    (Nat.lt_or_eq_of_le h2).elim (hl.2.2 i h1) fun heq => heq ▸ hnoB
  by_cases hw : MacroBounds.InWindow P τ.st j
  · exact .inr hw
  left
  have go : ∀ d, k + d ≤ j → Quiet τ k (k + d) := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      have hs : eraseInternalEvents (τ.ev (k + d)) = [] := by
        by_contra hne
        rcases h.emit (k + d) (hin.le (by omega)) hne with hB | hr
        · exact hlt_or_eq (k + d + 1) (by omega) (by omega) hB
        · by_cases hlt : j < k + d + 4
          · refine hw ⟨k + d, by omega, hlt, hr, fun ht => ?_⟩
            by_contra hge
            exact hlt_or_eq (k + d + 3) (by omega) (by omega) (b_of_tailWindow_cut h.followed hr ht)
          · exact hlt_or_eq (k + d + 4) (by omega) (by omega) (b_of_afterWindow_cut h.followed hr)
      have h1 := ih (by omega)
      unfold Quiet at h1 ⊢
      rw [← Nat.add_assoc, runEvents_succ, eraseInternalEvents_append, hs, List.append_nil]
      exact h1
  have := go (j - k) (by have := hl.1; omega)
  rwa [show k + (j - k) = j by have := hl.1; omega] at this

/-- **`MacroStepsCut` from `MacroFactsCut`** (when `j` is not itself a boundary for `noEnds`). -/
theorem macroStepsCut_of {τ : Traj (edgeW P mabi) s0}
    {F : FollowedCut P mabi drainPrefix σ0 τ} (h : MacroFactsCut F)
    (noEndsB : ∀ {k j output final}, F.boundaries.Last k j → InLen τ.len j → ¬ Quiet τ k j →
      F.B j → ¬ MachEv.Ends P.arch mabi P.prog P.tbl (τ.st j) output final) :
    MacroStepsCut F.boundaries where
  later := h.later
  endsIn := by
    intro _ _ _ _ hl hin hq he _ _ _ _ _ hat
    exact h.endsIn hl hin hq he hat
  noEnds := by
    classical
    intro _ _ _ _ hl hin hq he
    by_cases hBj : F.B _
    · exact noEndsB hl hin hq hBj he
    · exact (quiet_or_window_cut h hl hBj hin).elim hq fun hw => h.windowEnds hin hw he

/-- **`ResettlesCut` from `MacroFactsCut` and `SettlesCut`.** -/
theorem resettlesCut_of {F : ∀ τ : Traj (edgeW P mabi) s0, FollowedCut P mabi drainPrefix σ0 τ}
    (h : ∀ τ, MacroFactsCut (F τ)) (hs : SettlesCut F) :
    ResettlesCut fun τ => (F τ).boundaries := by
  intro τ k n hl hin hq
  by_cases hBn : (F τ).B n
  · exact ⟨τ, n, hin, hBn, rfl⟩
  · exact (quiet_or_window_cut (h τ) hl hBn hin).elim (fun q => absurd q hq) fun hw =>
      let ⟨τ', k', hin', hB', heq⟩ := hs τ hin hw
      ⟨τ', k', hin', hB', heq.symm⟩

end BeamcProofs.RouteB.Checker.MacroFactsCut
