import BeamcProofs.RouteB.Checker.MacroWindow
import BeamcProofs.RouteB.Checker.MacroFactsCut

/-!
# `SettlesCut` from `MacroWindow.settles_of` (`Wall 1 A2`)

Exact relational mirror of `MacroWindow.settles_of` for `FollowedCut` / `FollowedAtCut`
(`FollowCut.lean`, `MacroFactsCut.lean`).
-/

namespace BeamcProofs.RouteB.Checker.MacroWindowCut

open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.FollowCut
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow
open BeamcProofs.RouteB.Checker.MacroFactsCut
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Top
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}
  {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
  {σ0 : State World}

/-- **MACRO-FACTS 5** (`SettlesCut`): from inside a resolver's call some run reaches its end,
silently. Identical to `MacroWindow.settles_of` for `FollowedCut`. -/
theorem settles_of_cut (hP : ProducerOf P)
    {F : ∀ τ : Traj (edgeW P mabi) s0, FollowedCut P mabi drainPrefix σ0 τ}
    (hF : ∀ τ, FollowedAtCut (F τ))
    (can : ∀ (τ : Traj (edgeW P mabi) s0) j, InLen τ.len j →
      MachEv.CanStep P.arch mabi P.prog P.tbl (τ.st j)) : SettlesCut F := by
  have go : ∀ d (τ : Traj (edgeW P mabi) s0) (i j : Nat), i < j → j + d = i + 4 →
      InLen τ.len j → Resolved P τ.st i →
      ∃ (τ' : Traj (edgeW P mabi) s0) (k' : Nat), InLen τ'.len k' ∧ AfterWindow P τ'.st k' ∧
        eraseInternalEvents (runEvents τ'.ev k') = eraseInternalEvents (runEvents τ.ev j) := by
    intro d
    induction d with
    | zero =>
      intro τ i j _ hj hin hr
      obtain rfl : j = i + 4 := by omega
      exact ⟨τ, i + 4, hin, ⟨i, hr, .inl rfl⟩, rfl⟩
    | succ d ih =>
      intro τ i j hij hj hin hr
      by_cases ht : j = i + 3 ∧ AtTailResolver P (τ.st i)
      · exact ⟨τ, j, hin, ⟨i, hr, .inr ht⟩, rfl⟩
      obtain ⟨run, off⟩ := window_state hP hin ⟨i, hij, by omega, hr, fun h => by
        by_contra hge
        exact ht ⟨by omega, h⟩⟩
      obtain ⟨tr, t, e⟩ := can τ j hin run off P.runtime
      have quiet := silent_off e off
      subst quiet
      obtain ⟨τ1, hlen, hst, hev, hj1⟩ := extend τ hin e
      have hr1 : Resolved P τ1.st i := by
        refine ⟨?_, ?_⟩
        · rw [hst i (by omega)]; exact hr.1
        · rw [hst (i + 1) (by omega)]; exact hr.2
      obtain ⟨τ2, k', h1, h2, h3⟩ := ih τ1 i (j + 1) (by omega) (by omega)
        (by rw [hlen]; intro n hn; cases hn; exact Nat.le_refl _) hr1
      refine ⟨τ2, k', h1, h2, h3.trans ?_⟩
      rw [runEvents_succ, hj1, List.append_nil, runEvents_congr j hev]
  intro τ j hin hw
  obtain ⟨i, hij, hj4, hr, -⟩ := hw
  obtain ⟨τ', k', h1, h2, h3⟩ := go (i + 4 - j) τ i j hij (by omega) hin hr
  exact ⟨τ', k', h1, by rw [(hF τ').bounds]; exact .inr (.inr (.inl h2)), h3⟩

end BeamcProofs.RouteB.Checker.MacroWindowCut
