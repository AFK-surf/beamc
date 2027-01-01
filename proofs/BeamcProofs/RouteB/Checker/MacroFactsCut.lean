import BeamcProofs.RouteB.Checker.FollowCut
import BeamcProofs.RouteB.Checker.MacroWindow
import BeamcProofs.RouteB.Checker.MacroEnds
import BeamcProofs.RouteB.Checker.WalkPos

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
  endsIn : ∀ {k j σ o w output final}, F.boundaries.Last k j → k < j → ¬ F.B j → InLen τ.len j → Quiet τ k j →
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

/-- **`MacroStepsCut` from `MacroFactsCut`.** -/
theorem macroStepsCut_of {τ : Traj (edgeW P mabi) s0}
    {F : FollowedCut P mabi drainPrefix σ0 τ} (h : MacroFactsCut F) :
    MacroStepsCut F.boundaries where
  later := h.later
  endsIn := by
    intro _ _ _ _ hl hlt hnoB hin hq he _ _ _ _ _ hat
    exact h.endsIn hl hlt hnoB hin hq he hat
  noEnds := by
    intro _ _ _ _ hl _ hnoB hin hq he
    exact (quiet_or_window_cut h hl hnoB hin).elim hq fun hw => h.windowEnds hin hw he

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

/-!
# `MacroFactsCut` of a followed CUT run, from its walk positions (`Wall 1 A2`)

Exact relational mirror of `RouteB/Checker/MacroRun.lean` for `FollowedCut` (`FollowCut.lean`),
reusing `MacroWindow.{emit_of, windowEnds_of, later_all}`, `MacroEnds.endsIn_of`,
`RunPos.{called_of_pos, later_of_atWalk}`, and `FollowCut.{b_zero_cut, pos_followed_cut,
atB_followed_cut}`.
-/

namespace BeamcProofs.RouteB.Checker.MacroRunCut

open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.FollowCut
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroFactsCut
open BeamcProofs.RouteB.Checker.WalkPos
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Top (Traj InLen)

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}
  {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
  {σ0 : State World}

/-- From `∀ k, ∃ k', k < k' ∧ B k'`, `Nat.find` yields the least boundary strictly after `k`. -/
private theorem first_after {B : Nat → Prop} (h : ∀ k, ∃ k', k < k' ∧ B k') (k : Nat) :
    ∃ k', k < k' ∧ B k' ∧ ∀ j, k < j → j < k' → ¬ B j := by
  classical
  have spec := Nat.find_spec (h k)
  refine ⟨Nat.find (h k), spec.1, spec.2, fun j hj1 hj2 hBj => ?_⟩
  exact Nat.find_min (h k) hj2 ⟨hj1, hBj⟩

/-- **`MacroFactsCut` of a followed CUT run.** -/
theorem macroFactsCut_followed {thunkOf : Nat → Option MachEv.ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (htbl : P.tbl = MachEv.abiTable P.arch thunkOf unpack exportOf) (hP : MacroWindow.ProducerOf P)
    {τ : Traj (edgeW P mabi) s0} {F : FollowedCut P mabi drainPrefix σ0 τ} (hF : FollowedAtCut F)
    (fn : ∀ g, g < P.nfun → FnFacts P g)
    (len : ∀ g p, p ∈ P.paths g → 0 < p.shape.len)
    (lastNoCall : ∀ g p, p ∈ P.paths g →
      (P.kind g p (p.shape.len - 1) ≠ .call ∧ P.kind g p (p.shape.len - 1) ≠ .rtcall))
    (unw : ∀ L j σs σt, P.unw L j σs σt → CutUnwind.unwW P mabi L j σs σt)
    (owes : ∀ n, InLen τ.len n → (τ.st n).outcome = .running → BoundaryOwesCut F n)
    (stubQuiet : ∀ i c, InLen τ.len i → InStub P τ.st i →
      P.tbl.calleeAt P.prog (τ.st i).func (τ.st i).m.pc = some c → MacroEmit.QuietCallee c)
    (back : τ.len = none → ∀ i sb, AtStub P (τ.st i) sb → ∃ j, i < j ∧ AtBack P (τ.st j) sb) :
    MacroFactsCut F where
  followed := hF
  later := fun hinf k => by
    have all : ∀ n, InLen τ.len n := fun n m hm => by rw [hinf] at hm; cases hm
    have run : ∀ n, (τ.st n).outcome = .running := fun n => running_of_step (all (n + 1))
    have hlat : ∀ m, ∃ m', m < m' ∧ MacroBounds.B P τ.st m' :=
      MacroWindow.later_all (b_zero_cut hF) fun m hb => by
        rcases atB_followed_cut F hF fn len lastNoCall unw (all (m + 1)) (run _) (owes _ (all _) (run _)) m
          (Nat.le_succ m) hb with hw | ⟨-, hn⟩
        · exact RunPos.later_of_atWalk hw
            (fun g hg i nb => (owes (i + 1) (all _) (run _)).absorbed g hg i (Nat.lt_succ_self i) nb)
            (back hinf)
        · exact ⟨m + 1, Nat.lt_succ_self m, hn (Nat.lt_succ_self m)⟩
    rw [hF.bounds]
    exact first_after hlat k
  emit := fun i hin ne => by
    rw [hF.bounds]
    refine MacroWindow.emit_of htbl hP stubQuiet (fun i' c hin' out hc _ => ?_) hin ne
    have hi : InLen τ.len i' := hin'.le (Nat.le_succ i')
    have run := running_of_step hin'
    exact RunPos.called_of_pos hP hi
      (pos_followed_cut F hF fn len lastNoCall unw hi run (owes i' hi run) i' (Nat.le_refl i')) out hc
  endsIn := by
    intro _ j _ _ _ _ _ _ hlt hnoB hin _ he _ _ _
    have hB : ¬ MacroBounds.B P τ.st j := by rwa [← hF.bounds]
    exact absurd he (MacroEnds.endsIn_of (Nat.zero_lt_of_lt hlt) hin hB)
  windowEnds := fun hin hw => MacroWindow.windowEnds_of hP hin hw

end BeamcProofs.RouteB.Checker.MacroRunCut
