import BeamcProofs.Sim.BeamToSsa.LiftOptimizedTailSites
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedTailLoopNative
import BeamcProofs.Sim.BeamToSsa.LiftParallel
import BeamcProofs.Opt.FullPassSound.All12.ExtractedStages

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedTailLoop

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcCore.Lift.ssa.program
open BeamcProofs.Opt.Extracted BeamcProofs.Opt.FullPassSound
open ProgramSimulation (Reachable Steps)
open LiftGuard LiftOptimized LiftReverse
open LiftOptimizedTailSites (sourceFrame targetFrame)
open LiftOptimizedTailLoopNative (value groupEvents)
open LiftOptimizedEcho.Fixture (vec echoAtoms)
open LiftOptimizedEcho.Fixture.TailLoop

/-- Fixture core: claims no program (`LIFT-PLACEMENT-ORIGIN` is vacuous for it). -/
local instance progOfLiftOptimizedTailLoop (n) : LiftMixed.ProgOf (core n) := ⟨none⟩

private def runtime : Runtime Unit where
  atoms := ⟨25, 33⟩
  tryClauseAtom := 0
  exceptionExitAtom := 0
  infinityAtom := 0
  timeoutValueAtom := 0
  allAtom := 0
  sliceReds := 1
  invokeBif := fun w _ => (.returned .nil, w)
  send := fun w _ _ m => (.returned m, w)
  wait := fun w _ _ => (.blocked, w)

private def process : Process Unit := ⟨⟨0, 0, 1, 0⟩, 0, #[], {}, ()⟩
private def call : ExportedCall := ⟨31, 32, [value]⟩
private def external : Exports := fun _ _ _ => .undefined
private def link : Frontend.Linkage := LiftOptimizedTailSites.link .loop

private theorem lowers (atoms : alloc.vec.Vec String) :
    (CoreToFullSsa.program (core atoms) external).isSome = true := by with_unfolding_all rfl

private def code (atoms : alloc.vec.Vec String) : FullSsa.Program :=
  (CoreToFullSsa.program (core atoms) external).get (lowers atoms)

private theorem lowered (atoms : alloc.vec.Vec String) :
    CoreToFullSsa.program (core atoms) external = some (code atoms) := (Option.some_get _).symm

private def target (atoms : alloc.vec.Vec String) : LiftSsaExt.Program := .reference (code atoms)

private theorem pipeline (atoms : alloc.vec.Vec String) :
    ProductionPipeline (fun _ => True) (code atoms) (code atoms) :=
  .single (.ofCanonCmpsOnProjection _ (canon atoms) (lowered atoms) (lowered atoms))

private def beamState (atCall : Bool) : State Unit :=
  ⟨sourceFrame (if atCall then 3 else 2) value, [], process⟩

private def instruction (atCall : Bool) : SourceInstruction :=
  if atCall then .reference (.callLocal 2 [.reg 0] .tail) else .reference (.jump 3)

private def SourceRows (source : SourceProgram) : Prop :=
  ∀ atCall, source.fetch (beamState atCall).frame.point = some (instruction atCall)

private def beamEvents (atCall : Bool) : Trace := if atCall then [.evYield] else []

private theorem beam_step {source : SourceProgram} (rows : SourceRows source) (atCall : Bool) :
    sourceStep runtime source (beamState atCall) = .next (beamEvents atCall) (beamState (!atCall)) := by
  cases atCall
  · exact (source_fetch_reference runtime source _ (rows false)).trans (by with_unfolding_all rfl)
  · exact (source_fetch_reference runtime source _ (rows true)).trans (by with_unfolding_all rfl)

private theorem beam_reachable {source : SourceProgram} (rows : SourceRows source)
    {s : State Unit} {first : Bool} (reached : Reachable (sourceStep runtime source) (beamState first) s) :
    ∃ atCall, s = beamState atCall := by
  obtain ⟨_, path⟩ := reached
  have follows {start finish : State Unit} {events : Trace}
      (path : Steps (sourceStep runtime source) start events finish) :
      (∃ atCall, start = beamState atCall) → ∃ atCall, finish = beamState atCall := by
    induction path with
    | refl => exact id
    | next took _ ih =>
      rintro ⟨atCall, rfl⟩
      exact ih ⟨!atCall, (TracedStep.next_deterministic took (beam_step rows atCall)).2⟩
  exact follows path ⟨first, rfl⟩

private def ssaState : Nat → State Unit
  | 0 => ⟨sourceFrame 0 value, [], process⟩
  | 1 => ⟨sourceFrame 1 value, [], process⟩
  | _ => ⟨targetFrame value, [], process⟩

private theorem ssa_steps (atoms : alloc.vec.Vec String) :
    ∀ i < 3, FullSsa.step runtime (code atoms) (ssaState i) =
      .next (groupEvents i) (ssaState ((i + 1) % 3)) := by
  intro i inside
  interval_cases i <;> with_unfolding_all rfl

private theorem target_steps (atoms : alloc.vec.Vec String) :
    ∀ i < 3, LiftSsaExt.step runtime (target atoms) (ssaState i) =
      .next (groupEvents i) (ssaState ((i + 1) % 3)) :=
  fun i inside => (LiftSsaExt.step_reference runtime _ _).trans (ssa_steps atoms i inside)

private theorem raw_projection (prep : Prepared) :
    ∃ raw names, LiftSourceNames.projectModules link prep.plan (fun _ => []) = some (raw, names) ∧ SourceRows raw := by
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
  obtain ⟨_, _, _, fetched⟩ := LiftSourceNames.project_module_at projected
    (i := 0) (m := beamModule) (mc := prep.context) (source := source)
    (by rw [prep.moduleAt]; rfl) (by rw [prep.contextAt]; rfl)
    (by rw [prep.moduleName]; with_unfolding_all rfl) sourceProjected
    (by simp [rows]) (by simp [rows])
  rw [prep.moduleName] at fetched
  exact ⟨raw, names, projected, fun atCall => by
    cases atCall <;> exact (fetched _).trans (by with_unfolding_all rfl)⟩

private def folded (raw : SourceProgram) (names : LiftSourceNames.ModuleNames) :=
  LiftIndirect.foldClosureTails (fun _ => false) (LiftSourceNames.canonicalModules names raw)

private theorem folded_rows {raw : SourceProgram} (rows : SourceRows raw)
    (names : LiftSourceNames.ModuleNames) : SourceRows (folded raw names) := by
  intro atCall
  have canonical :
      (LiftSourceNames.canonicalModules names raw).fetch (beamState atCall).frame.point =
        some (instruction atCall) := by
    rw [LiftSourceNames.canonical_fetch, rows atCall]
    cases atCall <;> rfl
  refine (LiftIndirect.folded_fetch (selected := fun _ => false) canonical).trans ?_
  cases atCall <;> rfl

private theorem renamed_start (names : LiftSourceNames.ModuleNames) :
    LiftRename.state (LiftRename.forward names) (beamState false) = beamState false := by
  have regs : LiftRename.regs (LiftRename.forward names) (beamState false).frame.regs =
      (beamState false).frame.regs := by
    funext i
    cases i <;> rfl
  change { beamState false with frame := { (beamState false).frame with
    regs := LiftRename.regs (LiftRename.forward names) (beamState false).frame.regs } } = _
  rw [regs]

private theorem source_covered {raw : SourceProgram} (rows : SourceRows raw)
    (names : LiftSourceNames.ModuleNames) :
    ∀ s, Reachable (sourceStep runtime raw) (beamState false) s →
      ∀ ins, raw.fetch s.frame.point = some ins → LiftRename.SiteCondition names runtime s ins := by
  intro s reached ins fetched
  obtain ⟨atCall, rfl⟩ := beam_reachable rows reached
  rw [rows atCall] at fetched
  obtain rfl := Option.some.inj fetched.symm
  cases atCall <;> exact ⟨by simp [instruction, LiftRename.sourceOperands, LiftRename.referenceOperands,
    LiftRename.LiteralFixed], trivial⟩

private def pairs (s t : State Unit) : Prop :=
  ∃ atCall, s = beamState atCall ∧ t = ssaState 2

private theorem aligned (prep : Prepared) (raw : SourceProgram) (names : LiftSourceNames.ModuleNames)
    (rawRows : SourceRows raw) :
    EntryAlignment (core prep.plan.ctx.atoms.names) runtime (folded raw names) (target prep.plan.ctx.atoms.names)
      (LiftRename.state (LiftRename.forward names) (beamState false)) (ssaState 0) := by
  rw [renamed_start]
  let atomNames := prep.plan.ctx.atoms.names
  have rows := folded_rows rawRows names
  have run := target_steps atomNames
  have pending : LiftMixed.PendingBlockLabel (core atomNames) (beamState false).frame (ssaState 2).frame :=
    LiftOptimizedTailSites.call_site .loop prep.plan prep.context value prep.labelMap
  have entryLabel := pending
  obtain ⟨placed, _, _, _, _, _⟩ := entryLabel
  have enters : LiftMixed.CalleeEntry (core atomNames) (target atomNames)
      (beamState false).frame (ssaState 0).frame (some 3) := by
    let exit : FullSsa.Edge := ⟨2, [(2, .param 1)]⟩
    refine ⟨(ssaState 2).frame, 2, ?_, .inr pending, ?_⟩
    · refine .check (cost := 1) (by with_unfolding_all rfl) ?_
      exact .jump (edge := exit) (writes := [(2, value)])
        (by with_unfolding_all rfl) (by with_unfolding_all rfl) (.done _)
    · intro length exactWidth
      exact Option.some.inj exactWidth
  refine ⟨beamState false, ssaState 2, 0, 2, [], [.evYield],
    .nil _, rfl, .cons (run 0 (by decide)) (.cons (run 1 (by decide)) (.nil _)), rfl,
    ⟨CoupledCoverage.ofContinuingSites pairs ⟨false, rfl, rfl⟩ ?_ ?_ ?_ ?_⟩⟩
  · intro s _ _ _ _ _ _ _ _ _ _ _ reached _ _ atCall
    obtain ⟨choice, rfl⟩ := beam_reachable rows reached
    cases choice <;> rw [rows _] at atCall <;> cases atCall
  · rintro _ _ ⟨choice, rfl, rfl⟩
    cases choice
    · exact ⟨.inr (.inr (.inl pending)), .nil, rfl⟩
    · exact ⟨.inl ⟨placed⟩, .nil, rfl⟩
  · rintro _ _ s' events _ _ ⟨choice, rfl, rfl⟩ takes
    obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic takes (beam_step rows choice)
    cases choice
    · exact ⟨0, [], ssaState 2, .blockLabel pending (rows false), .nil _, fun _ => ⟨true, rfl, rfl⟩⟩
    · have callSite : LiftMixed.LocalStepSite runtime (folded raw names) (target atomNames)
          (beamState true) (ssaState 2) placed (some 3) :=
        .call .direct (sourcePc := 2) (targetPc := 0) (args := [.reg 0]) (operands := [.param 3])
          (values := [value]) (rows true) (by with_unfolding_all rfl) rfl rfl trivial .tail enters
      exact ⟨3, [.evYield, .evYield], ssaState 2, .placed placed callSite,
        .cons (run 2 (by decide)) (.cons (run 0 (by decide)) (.cons (run 1 (by decide)) (.nil _))),
        fun _ => ⟨false, rfl, rfl⟩⟩
  · rintro _ _ _ _ ⟨choice, rfl, rfl⟩ stopped
    exact (stopped _ _ (beam_step rows choice)).elim

private theorem planned (prep : Prepared)
    (lifted : lift_planned prep.plan 0#usize = ok (.Ok (fn, vec []))) :
    ∀ (i : Usize) row localLits,
      (vec [fn]).val[i.val]? = some row → (vec [vec ([] : List ssa.LitNode)]).val[i.val]? = some localLits →
      lift_planned prep.plan i = ok (.Ok (row, localLits)) := by
  intro i row localLits rowAt litsAt
  have inside := (List.getElem?_eq_some_iff.mp rowAt).1
  change i.val < 1 at inside
  obtain rfl : i = 0#usize := UScalar.eq_of_val_eq (show i.val = 0 from by omega)
  obtain rfl := Option.some.inj rowAt.symm
  obtain rfl := Option.some.inj litsAt.symm
  exact lifted

/-- A real BEAM self tail call revisits the exported entry. Both extracted
lifts, the comparison pass, and the decoded native cycle are checked, and
the main theorem yields an actual infinite raw run with a scheduler yield. -/
theorem production_tail_loop_yields :
    ∃ (prep : Prepared) (raw : SourceProgram) (names : LiftSourceNames.ModuleNames),
      lift_program beamProgram = ok (.Ok (core prep.plan.ctx.atoms.names)) ∧
      lift_planned prep.plan 0#usize = ok (.Ok (fn, vec [])) ∧
      lift_finish prep.plan (vec [fn]) (vec [vec []]) = ok (.Ok (core prep.plan.ctx.atoms.names)) ∧
      LiftSourceNames.projectModules link prep.plan (fun _ => []) = some (raw, names) ∧
      raw.fetch ⟨31, 3⟩ = some (.reference (.callLocal 2 [.reg 0] .tail)) ∧
      ProductionPipeline (fun _ => True) (code prep.plan.ctx.atoms.names) (code prep.plan.ctx.atoms.names) ∧
      let selected := LiftOptimizedTailLoopNative.selection runtime (code prep.plan.ctx.atoms.names) ssaState
        (ssa_steps prep.plan.ctx.atoms.names)
      let native := LiftOptimizedTailLoopNative.state 0
      Nonempty (NativeCuts selected native LiftOptimizedTailLoopNative.events) ∧
      LiftRename.RenamedObservableRefines names (EndToEnd.SelectedTrace selected.group selected.stops native)
        (fun trace => ∃ fuel, (TracedStep.run (sourceStep runtime raw) fuel (beamState false)).1 = trace) ∧
      ∃ rawStates rawEvents, InfiniteRun (sourceStep runtime raw) (beamState false) rawStates rawEvents ∧
        rawEvents 1 = [.evYield] ∧
        ∀ visible, VisiblePrefix LiftOptimizedTailLoopNative.events visible ↔
          ∃ original, VisiblePrefix rawEvents original ∧ LiftRename.trace (LiftRename.forward names) original = visible := by
  obtain ⟨prep, lift, finish⟩ := compiles
  obtain ⟨raw, names, projected, rows⟩ := raw_projection prep
  let atomNames := prep.plan.ctx.atoms.names
  have planRows := planned prep lift
  have seq := LiftParallel.sequential_at_prepared_base prep.ready finish
    (fun i inside => by
      change i < 1 at inside
      obtain rfl : i = 0 := Nat.eq_zero_of_le_zero (by omega)
      simp [LiftAssembly.poolPrefix]) planRows
  have stages := pipeline atomNames
  refine ⟨prep, raw, names, seq, lift, finish, projected, rows true, stages, ?_⟩
  have projectedSSA : LiftSsaExt.program (core atomNames) external = some (target atomNames) :=
    LiftSsaExt.program_reference (lowered atomNames)
  let selected := LiftOptimizedTailLoopNative.selection runtime (code atomNames) ssaState (ssa_steps atomNames)
  have initial := LiftOptimizedTailLoopNative.initial runtime (code atomNames) ssaState (ssa_steps atomNames)
  let cuts := LiftOptimizedTailLoopNative.cuts runtime (code atomNames) ssaState (ssa_steps atomNames)
  have fits : prep.plan.literals.val.length < 2 ^ 32 := by rw [prep.noLiterals]; decide
  have linked : (code atomNames).RuntimeLinked runtime := by
    right
    change (atomNames.val[25]? = some "erlang" ∨ _) ∧ (atomNames.val[33]? = some "load_nif" ∨ _)
    rw [show atomNames.val = echoAtoms from prep.atomNames]
    exact ⟨.inl rfl, .inl rfl⟩
  have compatible : LiftRename.EncodingCompatible (LiftRename.forward names) runtime id :=
    LiftRename.RuntimeCompatible.of_constant_waiting _ _ (fun _ _ => rfl) (fun _ _ _ => rfl)
  have validCall : call.ValidFor (code atomNames) := by
    intro arg member
    obtain rfl := List.mem_singleton.mp member
    exact .int _
  have called : call.entry (code atomNames) = some ⟨31, 0⟩ := by with_unfolding_all rfl
  obtain ⟨_, _, finite, infinite⟩ := production_optimized_native_refines_raw
    (call := call) (foldSites := fun _ => false) (process := process)
    prep.ready fits seq finish planRows projectedSSA projected stages trivial linked validCall
    called called selected initial (LiftVertical.reference_representable _)
    (aligned prep raw names rows) compatible (source_covered rows names)
  obtain ⟨rawStates, rawEvents, rawRun, related⟩ := infinite LiftOptimizedTailLoopNative.events cuts
  have first := rawRun.2 0
  rw [rawRun.1] at first
  have landed := (TracedStep.next_deterministic first (beam_step rows false)).2
  have second := rawRun.2 1
  change rawStates 1 = beamState true at landed
  rw [landed] at second
  have yielded := (TracedStep.next_deterministic second (beam_step rows true)).1
  exact ⟨⟨cuts⟩, finite, rawStates, rawEvents, rawRun, yielded, related⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedTailLoop
