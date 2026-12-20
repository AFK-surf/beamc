import BeamcProofs.Sim.BeamToSsa.LiftTailCallPrepare
import Mathlib.Tactic.IntervalCases
import BeamcProofs.Sim.BeamToSsa.LiftRenameTrace
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedRelations
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedTailInputs
import BeamcProofs.Sim.BeamToSsa.LiftSourceShadow

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedTail

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcCore.Lift.ssa.program
open BeamcProofs.Opt.Extracted BeamcProofs.Opt.FullPassSound
open ProgramSimulation (Reachable)
open LiftGuard LiftOptimized LiftReverse
open LiftOptimizedEcho.Fixture (vec)
open LiftOptimizedEcho.Fixture.TailCall

def link : Frontend.Linkage := ⟨atoms, fun _ _ _ => false, fun _ => none, fun _ => 0⟩
def runtime : Runtime Unit where
  atoms := ⟨25, 34⟩
  tryClauseAtom := 0
  exceptionExitAtom := 0
  infinityAtom := 0
  timeoutValueAtom := 0
  allAtom := 0
  invokeBif := fun w _ => (.returned .nil, w)
  send := fun w _ _ m => (.returned m, w)
  wait := fun w _ _ => (.blocked, w)

def process : Process Unit := ⟨⟨0, 0, 1, 0⟩, 10, #[], {}, ()⟩
def value := LiftOptimizedTailNative.value
def call : ExportedCall := ⟨31, 32, [value]⟩
def sourceState : Nat → State Unit
  | 0 => State.initial ⟨31, 2⟩ process [value]
  | 1 => State.initial ⟨31, 3⟩ process [value]
  | 2 => State.initial ⟨31, 6⟩ { process with reds := 9 } [value]
  | _ => State.initial ⟨31, 7⟩ { process with reds := 9 } [value]

private def sourceRow : Nat → SourceInstruction
  | 0 => .reference (.jump 3)
  | 1 => .reference (.callLocal 6 [.reg 0] .tail)
  | 2 => .reference (.jump 7)
  | _ => .reference (.ret (.reg 0))

def SourceRows (source : SourceProgram) : Prop :=
  ∀ i ≤ 3, source.fetch (sourceState i).frame.point = some (sourceRow i)

theorem source_steps {source : SourceProgram} (rows : SourceRows source) :
    (∀ i < 3, sourceStep runtime source (sourceState i) = .next [] (sourceState (i + 1))) ∧
      sourceStep runtime source (sourceState 3) = .done [.evReturn value] (.returned value) := by
  constructor
  · intro i inside
    interval_cases i <;>
      rw [source_fetch_reference runtime source _ (rows _ (by decide))] <;> with_unfolding_all rfl
  · rw [source_fetch_reference runtime source _ (rows _ (by decide))]
    with_unfolding_all rfl

theorem source_returns {source : SourceProgram} (rows : SourceRows source) :
    (TracedStep.run (sourceStep runtime source) 4 (sourceState 0)).1 = [.evReturn value] := by
  obtain ⟨next, done⟩ := source_steps rows
  simp only [TracedStep.run, next 0 (by decide), next 1 (by decide), next 2 (by decide), done,
    List.nil_append]

theorem raw_projection (prep : Prepared) :
    ∃ raw names, LiftSourceNames.projectModules link prep.plan (fun _ => []) = some (raw, names) ∧
      raw.tables.exports 31 32 1 = .function 2 ∧ SourceRows raw := by
  have rows : LiftIndirect.closureNames beamModule prep.context = [] := by with_unfolding_all rfl
  have moduleRow : LiftSourceNames.preparedModule link prep.plan (fun _ => []) 0 =
      (LiftGuard.projectSource link beamModule []).map fun source => (31, source, []) := by
    unfold LiftSourceNames.preparedModule
    rw [prep.moduleAt, prep.contextAt]
    simp [prep.moduleName, rows, show Frontend.atomId link beamModule 0 = some 31 from by with_unfolding_all rfl]
    cases projectSource link beamModule [] <;> rfl
  have available : (LiftGuard.projectSource link beamModule []).isSome = true := by with_unfolding_all rfl
  have run : ∃ out, LiftSourceNames.projectModules link prep.plan (fun _ => []) = some out := by
    unfold LiftSourceNames.projectModules
    rw [prep.moduleAt]
    obtain ⟨_, projected⟩ := Option.isSome_iff_exists.mp available
    have moduleOk := moduleRow.trans (congrArg _ projected)
    simp [List.range_one, List.mapM, List.mapM.loop, moduleOk]
  obtain ⟨⟨raw, names⟩, projected⟩ := run
  let source := (LiftGuard.projectSource link beamModule []).get available
  have sourceProjected : LiftGuard.projectSource link beamModule [] = some source := (Option.some_get _).symm
  obtain ⟨_, exported, _, fetched⟩ := LiftSourceNames.project_module_at projected
    (i := 0) (m := beamModule) (mc := prep.context) (source := source)
    (by rw [prep.moduleAt]; rfl) (by rw [prep.contextAt]; rfl)
    (by rw [prep.moduleName]; with_unfolding_all rfl) sourceProjected
    (by simp [rows]) (by simp [rows])
  rw [prep.moduleName] at exported fetched
  refine ⟨raw, names, projected, ?_, ?_⟩
  · rw [exported, (LiftSourceShadow.bifShadowed_false (link := link) (m := 31) (f := 32) (a := 1) (sm := "m") (sf := "f") (by with_unfolding_all rfl)
      (by with_unfolding_all rfl) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
      (by decide +kernel))]
    with_unfolding_all rfl
  · intro i inside
    interval_cases i <;> exact (fetched _).trans (by with_unfolding_all rfl)

def folded (raw : SourceProgram) (names : LiftSourceNames.ModuleNames) :=
  LiftIndirect.foldClosureTails (fun _ => false) (LiftSourceNames.canonicalModules names raw)

theorem folded_rows {raw : SourceProgram} (rows : SourceRows raw)
    (names : LiftSourceNames.ModuleNames) : SourceRows (folded raw names) := by
  intro i inside
  have canonical :
      (LiftSourceNames.canonicalModules names raw).fetch (sourceState i).frame.point =
        some (sourceRow i) := by
    rw [LiftSourceNames.canonical_fetch, rows i inside]
    interval_cases i <;> rfl
  refine (LiftIndirect.folded_fetch (selected := fun _ => false) canonical).trans ?_
  interval_cases i <;> rfl

theorem renamed_start (names : LiftSourceNames.ModuleNames) :
    LiftRename.state (LiftRename.forward names) (sourceState 0) = sourceState 0 := by
  have regs : LiftRename.regs (LiftRename.forward names) (sourceState 0).frame.regs =
      (sourceState 0).frame.regs := by
    funext i
    cases i <;> rfl
  change { sourceState 0 with frame := { (sourceState 0).frame with
    regs := LiftRename.regs (LiftRename.forward names) (sourceState 0).frame.regs } } = _
  rw [regs]

theorem source_covered {raw : SourceProgram} (rows : SourceRows raw)
    (names : LiftSourceNames.ModuleNames) :
    ∀ s, Reachable (sourceStep runtime raw) (sourceState 0) s →
      ∀ ins, raw.fetch s.frame.point = some ins → LiftRename.SiteCondition names runtime s ins := by
  obtain ⟨next, done⟩ := source_steps rows
  intro s reached ins fetched
  obtain ⟨i, _, within, rfl⟩ := reachable_index (fun i h => ⟨[], next i h⟩) ⟨_, _, done⟩
    (by decide) reached
  rw [rows i within] at fetched
  obtain rfl := Option.some.inj fetched.symm
  interval_cases i <;> exact ⟨by simp [sourceRow, LiftRename.sourceOperands, LiftRename.referenceOperands,
    LiftRename.LiteralFixed], trivial⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedTail
