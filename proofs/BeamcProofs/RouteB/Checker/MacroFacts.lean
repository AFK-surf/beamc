import BeamcProofs.RouteB.Checker.CutWholeRuns
import BeamcProofs.RouteB.Checker.MacroBounds

/-!
# What a followed run owes between its walk boundaries (MACRO-FACTS, COMPOSE-CUT-TRACE; LV)

G7's `CutWholeRuns.runFacts_whole` takes, beside the whole-program obligations of each run
(`Followed`), what they do not say of the states between two boundaries: `MacroSteps` and
`Resettles`. With the boundaries of `MacroBounds` (`FollowedAt`) these follow from three facts of
each run (`MacroFacts`), stated here and not proved yet (proofs due 12-24 18:00 UTC):

1. `later`: an infinite run has a boundary after every position (a macro step is finite);
2. `emit`: the state after a step that emits an external event is a boundary. Only a runtime call
   emits; one outside a cold stub is a producer call (`MacroBounds.b_of_produced`), and a stub's
   (yield, allocation, stack growth) emits nothing external;
3. `endsIn`: an `Ends` at a state between boundaries is matched from the source at the boundary
   before it. Only `Ends.exited` can occur there: a pending exit at a runtime call behind absorbed
   `Label` / `Jmp` ops, or inside a cold stub.

`macroSteps_of` and `resettles_of` give G7's two premises from them.
-/

namespace BeamcProofs.RouteB.Checker.MacroFacts

open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.CutCompose
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Top
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}
  {σ0 : State World}

/-- **The run is followed at `MacroBounds`' boundaries and cut points.** -/
structure FollowedAt {τ : Traj (edgeW P mabi) s0} (F : Followed P mabi σ0 τ) : Prop where
  bounds : F.B = MacroBounds.B P τ.st
  cuts : F.Cut = MacroBounds.Cut P τ.st

/-- **MACRO-FACTS of one followed run.** -/
structure MacroFacts {τ : Traj (edgeW P mabi) s0} (F : Followed P mabi σ0 τ) : Prop where
  at_ : FollowedAt F
  /-- 1. A macro step is finite. -/
  later : τ.len = none → ∀ k, ∃ k', k < k' ∧ F.B k'
  /-- 2. An emitting step ends at a boundary. -/
  emit : ∀ i, InLen τ.len (i + 1) → eraseInternalEvents (τ.ev i) ≠ [] → F.B (i + 1)
  /-- 3. An end inside a macro step is matched from the boundary before it. -/
  endsIn : ∀ {k j σ o w output final}, F.boundaries.Last k j → k < j → InLen τ.len j →
    F.boundaries.rel k σ o w → MachEv.Ends P.arch mabi P.prog P.tbl (τ.st j) output final →
    ∃ K before σ' last, RelSeg (stepEdge (low P.runtime P.code)) σ K before σ' ∧
      EndsUpTo (stepEnds (low P.runtime P.code)) σ' last final ∧
      eraseInternalEvents (before ++ last) = eraseInternalEvents (o ++ output)

/-- **G7's `MacroSteps`**: no state between boundaries has emitted (`quiet_of_emit`). -/
theorem macroSteps_of {τ : Traj (edgeW P mabi) s0} {F : Followed P mabi σ0 τ} (h : MacroFacts F) :
    MacroSteps F.boundaries where
  later := h.later
  endsIn := fun hl hk hin _ hr he => h.endsIn hl hk hin hr he
  noEnds := fun hl hin hq _ => hq (F.boundaries.quiet_of_emit h.emit hl hin)

/-- **G7's `Resettles`**, vacuous for the same reason. -/
theorem resettles_of {F : ∀ τ : Traj (edgeW P mabi) s0, Followed P mabi σ0 τ}
    (h : ∀ τ, MacroFacts (F τ)) : Resettles fun τ => (F τ).boundaries :=
  fun τ _ _ hl hin hq => absurd ((F τ).boundaries.quiet_of_emit (h τ).emit hl hin) hq

end BeamcProofs.RouteB.Checker.MacroFacts
