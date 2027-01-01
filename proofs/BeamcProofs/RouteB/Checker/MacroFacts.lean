import BeamcProofs.CertCheck.CaughtPos
import BeamcProofs.RouteB.Checker.CutWholeRuns
import BeamcProofs.RouteB.Checker.Raising

/-!
# What a followed run owes between its walk boundaries (MACRO-FACTS, COMPOSE-CUT-TRACE; LV)

G7's `CutWholeRuns.runFacts_whole` takes, beside the whole-program obligations of each run
(`Followed`), what they do not say of the states between two boundaries: `MacroSteps` and
`Resettles`. With the boundaries of `MacroBounds` these follow from the facts stated here
(`MacroFacts`, `Settles`), not proved yet (proofs due 12-25 18:00 UTC, with UNW-BOUNDARY):

1. `later`: an infinite run has a boundary after every position (a macro step is finite);
2. `emit`: a step that emits an external event ends at a boundary, or is an `ApplyMfa` resolver's.
   Only a runtime call emits; one outside a cold stub is a producer call, and a stub's (yield,
   allocation, stack growth) emits nothing external;
3. `endsIn`: an `Ends` at a state between boundaries, nothing emitted since the last one, is matched
   from the source at that boundary. Only `Ends.exited` can occur there: a pending exit at a runtime
   call behind absorbed `Label` / `Jmp` ops, or inside a cold stub;
4. `windowEnds`: no `Ends` inside a resolver's call (its ops, two in a tail call, are no runtime call and do not stop
   the machine);
5. `Settles`: from inside a resolver's call some run reaches its end, emitting nothing more.

`quiet_or_window`: between boundaries a run has emitted nothing, or is inside a resolver's call.
-/

namespace BeamcProofs.RouteB.Checker.MacroFacts

open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.CutCompose
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Top
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}
  {σ0 : State World}

/-- **The run is followed at `MacroBounds`' boundaries and cut points.** -/
structure FollowedAt {τ : Traj (edgeW P mabi) s0} (F : Followed P mabi σ0 τ) : Prop where
  bounds : F.B = MacroBounds.B P τ.st
  /-- `arr k`: the empty steps at `k` of the path that arrives there (EMPTY-STEPS). -/
  cuts : ∃ arr : Nat → Nat, F.Cut = fun x => MacroBounds.Cut P τ.st x.1 ∧ x.2 = arr x.1
  /-- UNW-BOUNDARY. -/
  prop : F.U = MacroBounds.Raising P τ.st
  /-- EXC-PRIMS: what the source's frame holds of a caught exception is what the machine has pending. -/
  held : ∀ ks σs σt, F.Stack ks σs σt →
    BeamcProofs.CertCheck.CaughtPos.Held P.arch mabi P.prog P.code σs σt

/-- **MACRO-FACTS of one followed run.** -/
structure MacroFacts {τ : Traj (edgeW P mabi) s0} (F : Followed P mabi σ0 τ) : Prop where
  followed : FollowedAt F
  /-- 1. A macro step is finite. -/
  later : τ.len = none → ∀ k, ∃ k', k < k' ∧ F.B k'
  /-- 2. An emitting step ends at a boundary, or inside a resolver's call (resolved or raised handler). -/
  emit : ∀ i, InLen τ.len (i + 1) → eraseInternalEvents (τ.ev i) ≠ [] →
    F.B (i + 1) ∨ MacroBounds.Resolved P τ.st i ∨
      (MacroBounds.AtHandlerResolver P (τ.st i) ∧ (τ.st (i + 1)).m.regs P.arch.retReg = 0)
  /-- 3. An end inside a macro step that has not emitted is matched from the boundary before it. -/
  endsIn : ∀ {k j σ o w output final}, F.boundaries.Last k j → k < j → InLen τ.len j → Quiet τ k j →
    F.boundaries.rel k σ o w → MachEv.Ends P.arch mabi P.prog P.tbl (τ.st j) output final →
    ∃ K before σ' last, RelSeg (stepEdge (low P.runtime P.code)) σ K before σ' ∧
      EndsUpTo (stepEnds (low P.runtime P.code)) σ' last final ∧
      eraseInternalEvents (before ++ last) = eraseInternalEvents (o ++ output)
  /-- 4. No end inside a resolver's call. -/
  windowEnds : ∀ {j output final}, InLen τ.len j → MacroBounds.InWindow P τ.st j →
    ¬ MachEv.Ends P.arch mabi P.prog P.tbl (τ.st j) output final
  /-- 4b. No end inside a raised `try/catch` `ApplyMfa` handler check, and its `Jcc Eq` is a `HandlerJump`. -/
  handlerEnds : ∀ {j output final}, InLen τ.len j → MacroBounds.InHandler P τ.st j →
    ¬ MachEv.Ends P.arch mabi P.prog P.tbl (τ.st j) output final
  handlerStep : ∀ {i}, InLen τ.len (i + 8) → MacroBounds.AtHandlerResolver P (τ.st i) →
    (τ.st (i + 1)).m.regs P.arch.retReg = 0 → MacroBounds.HandlerJump P (τ.st (i + 8))

/-- **5. A resolver's call (or raised handler check) can finish**, emitting nothing more, on some run. -/
def Settles (F : ∀ τ : Traj (edgeW P mabi) s0, Followed P mabi σ0 τ) : Prop :=
  ∀ (τ : Traj (edgeW P mabi) s0) {j}, InLen τ.len j →
    (MacroBounds.InWindow P τ.st j ∨ MacroBounds.InHandler P τ.st j) →
    ∃ (τ' : Traj (edgeW P mabi) s0) (k' : Nat), InLen τ'.len k' ∧ (F τ').B k' ∧
      eraseInternalEvents (runEvents τ'.ev k') = eraseInternalEvents (runEvents τ.ev j)

/-- A position a resolver's call ends at is a boundary. -/
theorem b_of_afterWindow {τ : Traj (edgeW P mabi) s0} {F : Followed P mabi σ0 τ} (h : FollowedAt F)
    {i : Nat} (hr : MacroBounds.Resolved P τ.st i) : F.B (i + 4) := by
  rw [h.bounds]
  exact .inr (.inr (.inl ⟨i, hr, .inl rfl⟩))

/-- A tail call's resolver has a boundary at the `FrameExit` too. -/
theorem b_of_tailWindow {τ : Traj (edgeW P mabi) s0} {F : Followed P mabi σ0 τ} (h : FollowedAt F)
    {i : Nat} (hr : MacroBounds.Resolved P τ.st i) (ht : MacroBounds.AtTailResolver P (τ.st i)) :
    F.B (i + 3) := by
  rw [h.bounds]
  exact .inr (.inr (.inl ⟨i, hr, .inr ⟨rfl, ht⟩⟩))

/-- **Between boundaries a run has emitted nothing, or is inside a resolver's call or raised handler check.** -/
theorem quiet_or_window {τ : Traj (edgeW P mabi) s0} {F : Followed P mabi σ0 τ} (h : MacroFacts F)
    {k j : Nat} (hl : F.boundaries.Last k j) (hin : InLen τ.len j) :
    Quiet τ k j ∨ MacroBounds.InWindow P τ.st j ∨ MacroBounds.InHandler P τ.st j := by
  by_cases hw : MacroBounds.InWindow P τ.st j
  · exact .inr (.inl hw)
  by_cases hh : MacroBounds.InHandler P τ.st j
  · exact .inr (.inr hh)
  left
  have go : ∀ d, k + d ≤ j → Quiet τ k (k + d) := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      have hs : eraseInternalEvents (τ.ev (k + d)) = [] := by
        by_contra hne
        rcases h.emit (k + d) (hin.le (by omega)) hne with hB | hr | hnh
        · exact hl.2.2 (k + d + 1) (by omega) (by omega) hB
        · by_cases hlt : j < k + d + 4
          · refine hw ⟨k + d, by omega, hlt, hr, fun ht => ?_⟩
            by_contra hge
            exact hl.2.2 (k + d + 3) (by omega) (by omega) (b_of_tailWindow h.followed hr ht)
          · exact hl.2.2 (k + d + 4) (by omega) (by omega) (b_of_afterWindow h.followed hr)
        · by_cases hlt : j < k + d + 9
          · exact hh ⟨k + d, by omega, hlt, hnh.1, hnh.2⟩
          · have hhj := h.handlerStep (hin.le (by omega)) hnh.1 hnh.2
            exact hl.2.2 (k + d + 9) (by omega) (by omega)
              (show F.B (k + d + 9) by rw [h.followed.bounds]; exact MacroBounds.b_of_handler hhj)
      have h1 := ih (by omega)
      unfold Quiet at h1 ⊢
      rw [← Nat.add_assoc, runEvents_succ, eraseInternalEvents_append, hs, List.append_nil]
      exact h1
  have := go (j - k) (by have := hl.1; omega)
  rwa [show k + (j - k) = j by have := hl.1; omega] at this

/-- **G7's `MacroSteps`.** -/
theorem macroSteps_of {τ : Traj (edgeW P mabi) s0} {F : Followed P mabi σ0 τ} (h : MacroFacts F) :
    MacroSteps F.boundaries where
  later := h.later
  endsIn := h.endsIn
  noEnds := fun hl hin hq he =>
    (quiet_or_window h hl hin).elim hq fun hw => hw.elim (fun hw => h.windowEnds hin hw he)
      (fun hh => h.handlerEnds hin hh he)

/-- **G7's `Resettles`.** -/
theorem resettles_of {F : ∀ τ : Traj (edgeW P mabi) s0, Followed P mabi σ0 τ}
    (h : ∀ τ, MacroFacts (F τ)) (hs : Settles F) : Resettles fun τ => (F τ).boundaries :=
  fun τ _ _ hl hin hq => (quiet_or_window (h τ) hl hin).elim (fun q => absurd q hq) (hs τ hin)

end BeamcProofs.RouteB.Checker.MacroFacts
