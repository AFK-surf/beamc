import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailRows
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedRelations
import Mathlib.Tactic.IntervalCases
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailInputs
import BeamcProofs.Sim.BeamToSsa.LiftRenameTrace

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTail

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcCore.Lift.ssa.program
open BeamcProofs.Opt.Extracted BeamcProofs.Opt.FullPassSound
open ProgramSimulation (Reachable)
open LiftGuard LiftOptimized LiftReverse
open LiftOptimizedEcho.Fixture (vec)
open LiftOptimizedEcho.Fixture.NonTailSum
open LiftOptimizedNonTailNative (value argument result)
open BeamcCore.Lift.ssa.lift (FnLift)

def link : Frontend.Linkage := ⟨atoms, fun _ _ _ => false⟩

def runtime : Runtime Unit where
  atoms := ⟨25, 34⟩
  tryClauseAtom := 0
  exceptionExitAtom := 0
  infinityAtom := 0
  timeoutValueAtom := 0
  allAtom := 0
  invokeBif := fun w _ => (.returned .nil, w)
  send := fun w _ _ m => (.returned m, w)
  fetch := fun w _ => ([], w)
  wait := fun w _ _ => (.blocked, w)

def process : Process Unit := ⟨⟨0, 0, 1, 0⟩, 10, #[], {}, ()⟩
def exported : ExportedCall := ⟨31, 32, [value]⟩

def initialRegs (x : FullVal) : RegFile := fun i => [x][i]?
def savedRegs : RegFile := (initialRegs value).write 1024 value
def beamArgRegs : RegFile := savedRegs.write 0 argument
def ssaArgRegs : RegFile := ((initialRegs value).write 2 value).write 4 argument

def callerBeamFrame (site : CallerSite) : Frame :=
  ⟨⟨31, site.index.val⟩,
    match site with
    | .allocate | .save => initialRegs value
    | .argument => savedRegs
    | .call => beamArgRegs
    | .combine => beamArgRegs.write 0 argument
    | .deallocate | .returning => (beamArgRegs.write 0 argument).write 0 result,
    [], none⟩

def CallerSite.offset : CallerSite → Nat
  | .allocate | .save | .argument => 0
  | .call => 1
  | .combine => 2
  | .deallocate | .returning => 3

def callerSsaFrame (site : CallerSite) : Frame :=
  ⟨⟨31, 2 + CallerSite.offset site⟩,
    match site with
    | .allocate | .save | .argument => (initialRegs value).write 2 value
    | .call => ssaArgRegs
    | .combine => ssaArgRegs.write 5 argument
    | .deallocate | .returning => (ssaArgRegs.write 5 argument).write 6 result,
    [], none⟩

def beamResume : Continuation := ⟨{ callerBeamFrame .call with point := ⟨31, 7⟩ }, 0, none, none⟩

def ssaResume : Continuation := ⟨{ callerSsaFrame .call with point := ⟨31, 4⟩ }, 0, some [5], none⟩

def beamBody (site : CallerSite) : State Unit :=
  ⟨callerBeamFrame site, [], if site.index.val < 7 then process else { process with reds := 9 }⟩

def sourceState : Nat → State Unit
  | 0 => State.initial ⟨31, 2⟩ process [value]
  | 1 => beamBody .allocate
  | 2 => beamBody .save
  | 3 => beamBody .argument
  | 4 => beamBody .call
  | 5 => ⟨⟨⟨31, 12⟩, initialRegs argument, [], none⟩, [beamResume], { process with reds := 9 }⟩
  | 6 => ⟨⟨⟨31, 13⟩, initialRegs argument, [], none⟩, [beamResume], { process with reds := 9 }⟩
  | 7 => beamBody .combine
  | 8 => beamBody .deallocate
  | _ => beamBody .returning

def sourceRow : Nat → FullBeam.Instr
  | 0 => .jump 3
  | 1 => .jump 4
  | 2 => .exec .move [.reg 0] [1024]
  | 3 => .exec .move [.lit argument] [0]
  | 4 => .callLocal 12 [.reg 0] (.keep 0)
  | 5 => .jump 13
  | 6 => .ret (.reg 0)
  | 7 => .exec .add [.reg 1024, .reg 0] [0]
  | 8 => .jump 9
  | _ => .ret (.reg 0)

def SourceRows (source : SourceProgram) : Prop :=
  ∀ i ≤ 9, source.fetch (sourceState i).frame.point = some (.reference (sourceRow i))

theorem source_steps {source : SourceProgram} (rows : SourceRows source) :
    (∀ i < 9, sourceStep runtime source (sourceState i) = .next [] (sourceState (i + 1))) ∧
    sourceStep runtime source (sourceState 9) = .done [.evReturn result] (.returned result) := by
  constructor
  · intro i inside
    interval_cases i <;>
      rw [source_fetch_reference runtime source _ (rows _ (by decide))] <;> with_unfolding_all rfl
  · rw [source_fetch_reference runtime source _ (rows _ (by decide))]
    with_unfolding_all rfl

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
  · rw [exported]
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
        some (.reference (sourceRow i)) := by
    rw [LiftSourceNames.canonical_fetch, rows i inside]
    interval_cases i <;> rfl
  refine (LiftIndirect.folded_fetch (selected := fun _ => false) canonical).trans ?_
  interval_cases i <;> rfl

theorem initial_rename (names : LiftSourceNames.ModuleNames) :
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
  interval_cases i <;> constructor
  all_goals first
    | (solve | simp [sourceRow, LiftRename.sourceOperands, LiftRename.referenceOperands])
    | trivial
    | exact ⟨.move, rfl, fun _ _ => LiftRename.PrimCompatible.move _ _ _ _ _⟩
    | exact ⟨.add, rfl, fun _ read => by
        have equal : some [value, argument] = _ := read
        obtain rfl := Option.some.inj equal.symm
        rfl⟩

theorem source_returns {raw : SourceProgram} (rows : SourceRows raw) :
    (TracedStep.run (sourceStep runtime raw) 10 (sourceState 0)).1 = [.evReturn result] := by
  obtain ⟨sourceNext, sourceEnd⟩ := source_steps rows
  simp only [TracedStep.run, sourceNext 0 (by decide), sourceNext 1 (by decide), sourceNext 2 (by decide),
    sourceNext 3 (by decide), sourceNext 4 (by decide), sourceNext 5 (by decide), sourceNext 6 (by decide),
    sourceNext 7 (by decide), sourceNext 8 (by decide), sourceEnd, List.nil_append]

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTail
