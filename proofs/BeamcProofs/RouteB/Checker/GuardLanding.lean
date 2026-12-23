import BeamcProofs.RouteB.Checker.WalkPos

/-!
# A returned state holds a value or an exception (GUARD-LANDING; LV)

The guard's `landing` (`RunGuard.guardRuns_of_walk`, `CutDead`): at every state reachable from boot, a word returned at
the top level represents a value, or is the non-value with an exception recorded in `ctx` (`MachEv.LandingVal`).

A returned state is the last of a finite followed run, and the op that ended the activation makes it a walk boundary
(`MacroEnds.step_returned`, `b_of_end`). So the followed run relates it to a source state, and only the exit relation
relates a stopped machine (`related_running`), which says `LandingVal` (`CutWhole.ExitM`: `RetArm.exit_of` at a return,
`CutUnwind.unwStep_of` at a raise).

Consumer: `RunGuard.guardRuns_of_walk`'s `landing` (CUT-P-GUARD). Premises, of DEAD-NO-TRAP (`noTrap_reach`): every run
is followed (`follow`, `at'`), `unw`; and `stack`, that the stack relation holds of running states only
(`StackRun.StackR`'s first part).
-/

namespace BeamcProofs.RouteB.Checker.GuardLanding

open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.CutWholeBootRun (withProph)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroEnds
open BeamcProofs.Top
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World} {σ0 : State World}

/-- **A returned state of a followed run is a boundary**: the first one is, and a later one ends its activation. -/
theorem b_returned {τ : Traj (edgeW P mabi) s0} {n : Nat} (h0 : B P τ.st 0) (hin : InLen τ.len n) {w : BitVec 64}
    (hw : (τ.st n).outcome = .returned w) : B P τ.st n := by
  cases n with
  | zero => exact h0
  | succ i => exact b_of_end (step_returned (τ.step i hin) hw)

/-- **GUARD-LANDING on a followed run.** -/
theorem landing_followed {τ : Traj (edgeW P mabi) s0} (F : Followed P mabi σ0 τ) (hF : MacroFacts.FollowedAt F)
    (stack : ∀ ks σs σt, F.Stack ks σs σt → σt.outcome = .running ∧ σt.proc.pendingExit = none)
    (unw : ∀ L j σs σt, P.unw L j σs σt → σt.outcome = .running ∧ σt.proc.pendingExit = none)
    {n : Nat} (hin : InLen τ.len n) : MachEv.LandingVal P.arch mabi P.prog (τ.st n) := by
  intro w hw hp
  have hb : F.B n := by
    rw [hF.bounds]
    exact b_returned (WalkPos.b_zero hF) hin hw
  obtain ⟨_, _, σ, _, _, -, ⟨x, hx, -, -⟩, -⟩ := F.boundaries.settled n hb hin
  by_cases hxe : x = .exit
  · subst hxe
    have h : WExit (withProph P F.cm F.ma F.pw) mabi (runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) σ (n, 0) := hx
    exact h.2.1 w hw hp
  · have hr : (τ.st n).outcome = .running :=
      (related_running (P := withProph P F.cm F.ma F.pw) (R := runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U)
        stack unw x σ (n, 0) hx hxe).1
    rw [hw] at hr
    cases hr

/-- **GUARD-LANDING**: `LandingVal` at every state reachable from boot. -/
theorem landing_reach (follow : ∀ τ : Traj (edgeW P mabi) s0, Followed P mabi σ0 τ)
    (at' : ∀ τ, MacroFacts.FollowedAt (follow τ))
    (stack : ∀ τ ks σs σt, (follow τ).Stack ks σs σt → σt.outcome = .running ∧ σt.proc.pendingExit = none)
    (unw : ∀ L j σs σt, P.unw L j σs σt → σt.outcome = .running ∧ σt.proc.pendingExit = none) :
    ∀ k tr t, RelSeg (edgeW P mabi) s0 k tr t → MachEv.LandingVal P.arch mabi P.prog t := by
  intro k tr t path
  obtain ⟨τ, hl, rfl, -⟩ := exists_traj path
  have hin : InLen τ.len k := fun n e => by rw [hl] at e; cases e; exact Nat.le_refl _
  exact landing_followed (follow τ) (at' τ) (stack τ) unw hin

end BeamcProofs.RouteB.Checker.GuardLanding
