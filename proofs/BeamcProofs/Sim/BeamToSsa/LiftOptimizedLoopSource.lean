import BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoopTarget
import BeamcProofs.Sim.BeamToSsa.LiftIndirect
import BeamcProofs.Sim.BeamToSsa.LiftSourceNames
import BeamcProofs.Sim.BeamToSsa.LiftOptimized
import BeamcProofs.Sim.BeamToSsa.LiftSourceShadow

/-! The loop example's source program, as the production frontend projects
it: each label is a jump to the next instruction. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoop

open Spec FullMachine LiftGuard
open BeamcProofs.Opt.Extracted
open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.program
open LiftOptimizedEcho.Fixture
open LiftOptimizedEcho.Fixture.Loop

/-- The source successor of each instruction of the function body. -/
def sourceNext : Nat → Nat
  | 6 => 4
  | pc => pc + 1

def LoopRows (source : SourceProgram) : Prop :=
  ∀ i, 2 ≤ i → i ≤ 6 → source.fetch ⟨31, i⟩ = some (.reference (.jump (sourceNext i)))

theorem rawProjection (plan : LiftPlan) (mc : ssa.program.ModCtx)
    (modules : plan.prog.modules.val = [beamModule])
    (ctx : plan.ctx.mods.val = [mc]) (named : mc.mod_atom.val = 31) :
    ∃ raw ids, LiftSourceNames.projectModules link plan (fun _ => []) = some (raw, ids) ∧
      raw.tables.exports 31 32 1 = .function 2 ∧ LoopRows raw := by
  have map : LiftIndirect.closureNames beamModule mc = [] := by with_unfolding_all rfl
  have row : LiftSourceNames.preparedModule link plan (fun _ => []) 0 =
      (LiftGuard.projectSource link beamModule []).map fun source => (31, source, []) := by
    unfold LiftSourceNames.preparedModule
    rw [modules, ctx]
    simp [named, map, show Frontend.atomId link beamModule 0 = some 31 from by with_unfolding_all rfl]
    cases projectSource link beamModule [] <;> rfl
  have rawModule : (LiftGuard.projectSource link beamModule []).isSome = true := by
    with_unfolding_all rfl
  have run : ∃ out, LiftSourceNames.projectModules link plan (fun _ => []) = some out := by
    unfold LiftSourceNames.projectModules
    rw [modules]
    obtain ⟨_, witness⟩ := Option.isSome_iff_exists.mp rawModule
    have okRow := row.trans (congrArg _ witness)
    simp [List.range_one, List.mapM, List.mapM.loop, okRow]
  obtain ⟨⟨raw, ids⟩, projected⟩ := run
  let source := (LiftGuard.projectSource link beamModule []).get rawModule
  have sourceProjected : LiftGuard.projectSource link beamModule [] = some source :=
    (Option.some_get _).symm
  obtain ⟨_, exports, _, fetched⟩ := LiftSourceNames.project_module_at projected
    (i := 0) (m := beamModule) (mc := mc) (source := source)
    (by rw [modules]; rfl) (by rw [ctx]; rfl)
    (by rw [named]; with_unfolding_all rfl) sourceProjected
    (by simp [map]) (by simp [map])
  rw [named] at exports fetched
  refine ⟨raw, ids, projected, ?_, ?_⟩
  · rw [exports, (LiftSourceShadow.bifShadowed_false (link := link) (m := 31) (f := 32) (a := 1) (sm := "m") (sf := "f") (by with_unfolding_all rfl)
      (by with_unfolding_all rfl) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
      (by decide +kernel))]
    with_unfolding_all rfl
  · intro i lower upper
    interval_cases i <;> exact (fetched _).trans (by with_unfolding_all rfl)

def folded (raw : SourceProgram) (names : LiftSourceNames.ModuleNames) :=
  LiftIndirect.foldClosureTails (fun _ => false) (LiftSourceNames.canonicalModules names raw)

theorem foldedRows {raw : SourceProgram} (rows : LoopRows raw)
    (names : LiftSourceNames.ModuleNames) : LoopRows (folded raw names) := by
  intro i lower upper
  have canonical : (LiftSourceNames.canonicalModules names raw).fetch ⟨31, i⟩ =
      some (.reference (.jump (sourceNext i))) := by
    rw [LiftSourceNames.canonical_fetch, rows i lower upper]
    interval_cases i <;> rfl
  have fetched := LiftIndirect.folded_fetch (selected := fun _ => false) canonical
  interval_cases i <;> exact fetched

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoop
