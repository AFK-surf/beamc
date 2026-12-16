import BeamcProofs.Sim.BeamToSsa.LiftRenameTrace
import BeamcProofs.Sim.BeamToSsa.LiftStopSites
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranchLanding
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedRelations

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranch

open Spec FullMachine LiftGuard LiftReverse LiftOptimized
open BeamcProofs.Opt.Extracted
open ProgramSimulation (Steps Reachable)
open BeamcProofs.Opt.FullPassSound
open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.program
open LiftOptimizedEcho.Fixture
open LiftOptimizedEcho.Fixture.Branch
open LiftOptimizedBranchNative (argument answer)

/-- Fixture core: claims no program (`LIFT-PLACEMENT-ORIGIN` is vacuous for it). -/
local instance progOfLiftOptimizedBranchAlignment (n) : LiftMixed.ProgOf (core n) := ⟨none⟩


private theorem renamedStart (names : LiftSourceNames.ModuleNames) (hit : Bool) :
    LiftRename.state (LiftRename.forward names) (beamState hit 0) = beamState hit 0 := by
  have regs : LiftRename.regs (LiftRename.forward names) (beamState hit 0).frame.regs =
      (beamState hit 0).frame.regs := by
    funext i
    cases i <;> cases hit <;> rfl
  change { beamState hit 0 with frame := { (beamState hit 0).frame with
    regs := LiftRename.regs (LiftRename.forward names) (beamState hit 0).frame.regs } } = _
  rw [regs]

theorem sourceCovered {source : SourceProgram} (rows : SourceRows source)
    (names : LiftSourceNames.ModuleNames) (hit : Bool) :
    ∀ s, Reachable (sourceStep runtime source) (beamState hit 0) s →
      ∀ ins, source.fetch s.frame.point = some ins → LiftRename.SiteCondition names runtime s ins := by
  obtain ⟨step, stop⟩ := sourceSteps rows hit
  intro s reached ins fetched
  obtain ⟨i, _, within, rfl⟩ := reachable_index (fun i h => ⟨[], step i h⟩) ⟨_, _, stop⟩ (by decide) reached
  rw [sourceFetch rows hit i within] at fetched
  obtain rfl := Option.some.inj fetched.symm
  cases hit <;> interval_cases i <;> constructor
  all_goals first
    | (solve | simp [beamState, sourceInitial, sourceMove, labelPc, sourceInstruction, sourceSelect,
        LiftRename.sourceOperands, LiftRename.referenceOperands])
    | trivial
    | exact ⟨.move, rfl, fun _ _ => LiftRename.PrimCompatible.move _ _ _ _ _⟩
    | intro v keys value read key member
      obtain rfl := Option.some.inj value.symm
      obtain rfl := Option.some.inj read.symm
      obtain rfl := List.mem_singleton.mp member
      rfl

private def pairedIndex : Nat → Nat
  | 1 => 2
  | 2 | 3 => 3
  | _ => 4

private theorem branchEntryAgrees (plan : LiftPlan) (mc : ssa.program.ModCtx)
    (literals : plan.literals.val = []) (hit : Bool) :
    LiftMixed.StatesAgree (core plan.ctx.atoms.names) (target plan.ctx.atoms.names)
      (beamState hit 1) (ssaState hit 2) := by
  obtain ⟨site, _⟩ := placement plan mc literals hit .branch
  exact ⟨.inl ⟨site⟩, .nil, rfl⟩

theorem branchAlignment (plan : LiftPlan) (mc : ssa.program.ModCtx)
    (literals : plan.literals.val = []) (raw : SourceProgram)
    (names : LiftSourceNames.ModuleNames) (rows : SourceRows raw) (hit : Bool) :
    EntryAlignment (core plan.ctx.atoms.names) runtime (folded raw names) (target plan.ctx.atoms.names)
      (LiftRename.state (LiftRename.forward names) (beamState hit 0)) (ssaState hit 0) := by
  rw [renamedStart]
  have fetched := foldedRows rows names
  obtain ⟨beamNext, beamStop⟩ := sourceSteps fetched hit
  obtain ⟨ssaNext, ssaStop⟩ := targetSteps plan.ctx.atoms.names hit
  refine ⟨beamState hit 1, ssaState hit 2, 1, 2, [], [], .cons (beamNext 0 (by decide)) (.nil _), rfl,
    .cons (ssaNext 0 (by decide)) (.cons (ssaNext 1 (by decide)) (.nil _)), rfl, ⟨?_⟩⟩
  refine CoupledCoverage.ofContinuingSites
    (fun s t => ∃ i, 1 ≤ i ∧ i ≤ 4 ∧ s = beamState hit i ∧ t = ssaState hit (pairedIndex i) ∧
      LiftMixed.StatesAgree (core plan.ctx.atoms.names) (target plan.ctx.atoms.names) s t)
    ⟨1, by decide, by decide, rfl, rfl, branchEntryAgrees plan mc literals hit⟩
    ?_ (by rintro _ _ ⟨_, _, _, _, _, agrees⟩; exact agrees) ?_ ?_
  · intro s _ _ _ _ _ _ _ _ _ _ _ reached _ _ atCall
    obtain ⟨i, lo, hi, rfl⟩ := reachable_index (fun i h => ⟨[], beamNext i h⟩) ⟨_, _, beamStop⟩ (by decide) reached
    rw [sourceFetch fetched hit i hi] at atCall
    cases hit <;> interval_cases i <;> cases atCall
  · rintro _ _ next events _ _ ⟨i, lo, hi, rfl, rfl, _⟩ takes
    have inside : i < 4 := by
      by_contra outside
      obtain rfl : i = 4 := by omega
      rw [beamStop] at takes
      cases takes
    obtain ⟨rfl, rfl⟩ := TracedStep.next.inj ((beamNext i inside).symm.trans takes)
    interval_cases i
    · obtain ⟨current, _⟩ := placement plan mc literals hit .branch
      refine ⟨1, [], ssaState hit 3, .placed current ?_, .cons (ssaNext 2 (by decide)) (.nil _),
        fun agrees => ⟨2, by decide, by decide, rfl, rfl, agrees⟩⟩
      refine .selectToLabel (instruction := sourceSelect) (value := argument hit)
        (cases := [(.int 0, 7)]) (selector := .param 3) (targetCases := selectRows)
        (fallback := defaultEdge) (writes := []) (fetched 3 (by decide) (by decide)) ?_ rfl ?_ ?_
        (.cons rfl .nil) ?_ (.done _) ?_
      · cases hit <;> rfl
      · with_unfolding_all rfl
      · cases hit <;> rfl
      · cases hit <;> with_unfolding_all rfl
      · cases hit <;> with_unfolding_all
          first | exact pendingLabel plan mc literals false | exact pendingLabel plan mc literals true
    · refine ⟨0, [], ssaState hit 3, .blockLabel (pendingLabel plan mc literals hit) ?_, .nil _,
        fun agrees => ⟨3, by decide, by decide, rfl, rfl, agrees⟩⟩
      cases hit
      · exact fetched 4 (by decide) (by decide)
      · exact fetched 7 (by decide) (by decide)
    · refine ⟨1, [], ssaState hit 4, ?_, .cons (ssaNext 3 (by decide)) (.nil _),
        fun agrees => ⟨4, by decide, by decide, rfl, rfl, agrees⟩⟩
      cases hit
      · obtain ⟨current, _⟩ := placement plan mc literals false .defaultMove
        obtain ⟨next, _⟩ := placement plan mc literals false .defaultRet
        exact .placed current (.literalMove (targetDst := 4) (fetched 5 (by decide) (by decide))
          (by with_unfolding_all rfl) ⟨next⟩)
      · obtain ⟨current, _⟩ := placement plan mc literals true .hitMove
        obtain ⟨next, _⟩ := placement plan mc literals true .hitRet
        exact .placed current (.literalMove (targetDst := 5) (fetched 8 (by decide) (by decide))
          (by with_unfolding_all rfl) ⟨next⟩)
  · rintro _ _ _ _ ⟨i, _, hi, rfl, rfl, agrees⟩ stopped
    have endIndex : i = 4 := by
      by_contra different
      exact stopped _ _ (beamNext i (by omega))
    subst i
    rw [beamStop]
    have retAt := sourceFetch fetched hit 4 (by decide)
    have returned := StopSite.return_exit agrees (LiftBranchTrace.Prefix.refl runtime _ _) (arg := .reg 0)
      (operand := .param (writeSlot hit + 1)) (v := .int (answer hit))
      (by cases hit <;> exact retAt) (by cases hit <;> rfl)
      (by cases hit <;> with_unfolding_all rfl) (by cases hit <;> rfl) rfl
    exact returned.2

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranch
