import BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoopPrepared
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoopPlanned
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoopFinish32
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoopFinish64
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoopNative
import BeamcProofs.Sim.BeamToSsa.LiftParallel

/-! The loop example through the production theorem. A forward jump, a
fall-through and a back jump onto a loop header: both extracted lifts, the
comparison pass and a decoded native loop are checked, and the main theorem
yields an infinite raw run for the native one. The comparison pass returns
the program unchanged, so the pipeline is its identity stage. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoop

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcCore.Lift.ssa.program
open BeamcProofs.Opt.Extracted BeamcProofs.Opt.FullPassSound
open ProgramSimulation (Reachable Steps)
open LiftGuard LiftOptimized
open LiftOptimizedLoopNative (groupEvents nextp)
open LiftOptimizedEcho.Fixture (vec echoAtoms seedFacts)
open LiftOptimizedEcho.Fixture.Loop

/-- Fixture core: claims no program (`LIFT-PLACEMENT-ORIGIN` is vacuous for it). -/
local instance progOfLiftOptimizedLoopYields (n) : LiftMixed.ProgOf (core n) := ⟨none⟩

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
private def value : FullVal := .int 27
private def call : ExportedCall := ⟨31, 32, [value]⟩

private theorem lowers (atoms : alloc.vec.Vec String) :
    (CoreToFullSsa.program (funIndex := none) (core atoms) external).isSome = true := by with_unfolding_all rfl

/-- The loop's standard SSA program. -/
def code (atoms : alloc.vec.Vec String) : FullSsa.Program :=
  (CoreToFullSsa.program (funIndex := none) (core atoms) external).get (lowers atoms)

private theorem lowered (atoms : alloc.vec.Vec String) :
    CoreToFullSsa.program (funIndex := none) (core atoms) external = some (code atoms) := (Option.some_get _).symm

private theorem targetProjected (atoms : alloc.vec.Vec String) :
    LiftSsaExt.program (funIndex := none) (core atoms) external = some (target atoms) := (Option.some_get _).symm

private theorem targetReference (atoms : alloc.vec.Vec String) : target atoms = .reference (code atoms) :=
  Option.some.inj ((targetProjected atoms).symm.trans (LiftSsaExt.program_reference (lowered atoms)))

private theorem projected (atoms : alloc.vec.Vec String) : LiftVertical.project (target atoms) = code atoms := by
  rw [targetReference]
  rfl

private theorem pipeline (atoms : alloc.vec.Vec String) :
    ProductionPipeline (fun _ => True) (LiftVertical.project (target atoms)) (code atoms) := by
  rw [projected]
  exact .single (.ofIdentity _ rfl)

private def ssaState (p : Nat) : State Unit := State.initial ⟨31, p⟩ process [value]

private theorem ssaSteps (atoms : alloc.vec.Vec String) :
    LiftOptimizedLoopNative.Steps runtime (code atoms) ssaState := by
  intro p inside
  interval_cases p <;> with_unfolding_all rfl

/-- The production plan, with the fields the theorem reads. -/
private def Compiled (plan : LiftPlan) (mc : ssa.program.ModCtx) : Prop :=
  lift_prepare beamProgram = ok (.Ok plan) ∧ plan.prog.modules.val = [beamModule] ∧
    plan.ctx.mods.val = [mc] ∧ plan.ctx.funcs.val = [info] ∧ mc.mod_atom.val = 31 ∧
    plan.literals.val = [] ∧ plan.ctx.atoms.names.val = echoAtoms ∧
    lift_finish plan (vec [function]) (vec [vec []]) = ok (.Ok (core plan.ctx.atoms.names))

private theorem compiled : ∃ plan mc, Compiled plan mc := by
  rcases System.Platform.numBits_eq with bits | bits
  · exact ⟨(prepared32 bits).1, _, (prepared32 bits).2, rfl, rfl, rfl, rfl, rfl, rfl, finished32 bits⟩
  · exact ⟨(prepared64 bits).1, _, (prepared64 bits).2, rfl, rfl, rfl, rfl, rfl, rfl, finished64 bits⟩

private theorem plannedRow {plan : LiftPlan}
    (lifted : lift_planned plan 0#usize = ok (.Ok (function, vec []))) :
    ∀ (i : Usize) row localLits,
      (vec [function]).val[i.val]? = some row → (vec [vec ([] : List ssa.LitNode)]).val[i.val]? = some localLits →
      lift_planned plan i = ok (.Ok (row, localLits)) := by
  intro i row localLits rowAt litsAt
  have inside := (List.getElem?_eq_some_iff.mp rowAt).1
  change i.val < 1 at inside
  obtain rfl : i = 0#usize := UScalar.eq_of_val_eq (show i.val = 0 from by omega)
  obtain rfl := Option.some.inj rowAt.symm
  obtain rfl := Option.some.inj litsAt.symm
  exact lifted

private def entry : State Unit := State.initial ⟨31, 2⟩ process [value]

private theorem renamedEntry (names : LiftSourceNames.ModuleNames) :
    LiftRename.state (LiftRename.forward names) entry = entry := by
  have regs : LiftRename.regs (LiftRename.forward names) entry.frame.regs = entry.frame.regs := by
    funext i
    cases i <;> rfl
  change { entry with frame := { entry.frame with
    regs := LiftRename.regs (LiftRename.forward names) entry.frame.regs } } = _
  rw [regs]

private theorem reachableRows {raw : SourceProgram} (rows : LoopRows raw) {s : State Unit}
    (reached : Reachable (sourceStep runtime raw) entry s) :
    ∃ pc, 2 ≤ pc ∧ pc ≤ 6 ∧ s.frame = frameAt [value] pc := by
  obtain ⟨_, path⟩ := reached
  have follows {start finish : State Unit} {events : Trace}
      (path : Steps (sourceStep runtime raw) start events finish) :
      (∃ pc, 2 ≤ pc ∧ pc ≤ 6 ∧ start.frame = frameAt [value] pc) →
        ∃ pc, 2 ≤ pc ∧ pc ≤ 6 ∧ finish.frame = frameAt [value] pc := by
    induction path with
    | refl => exact id
    | next took _ ih =>
      rintro ⟨pc, lower, upper, at_⟩
      obtain ⟨_, next, ran, _, frame, _, _⟩ := sourceStepAt rows runtime at_ lower upper
      obtain ⟨_, rfl⟩ := TracedStep.next_deterministic took ran
      refine ih ⟨sourceNext pc, ?_, ?_, frame⟩ <;> interval_cases pc <;> decide
  exact follows path ⟨2, le_refl _, by decide, rfl⟩

private theorem sourceCovered {raw : SourceProgram} (rows : LoopRows raw)
    (names : LiftSourceNames.ModuleNames) :
    ∀ s, Reachable (sourceStep runtime raw) entry s →
      ∀ ins, raw.fetch s.frame.point = some ins → LiftRename.SiteCondition names runtime s ins := by
  intro s reached ins fetched
  obtain ⟨pc, lower, upper, at_⟩ := reachableRows rows reached
  rw [at_] at fetched
  rw [show (frameAt [value] pc).point = ⟨31, pc⟩ from rfl, rows pc lower upper] at fetched
  obtain rfl := Option.some.inj fetched.symm
  exact ⟨by simp [LiftRename.sourceOperands, LiftRename.referenceOperands], trivial⟩

/-- A real BEAM loop: a forward jump onto a loop header, its fall-through and
the back jump. Both extracted lifts, the comparison pass and a decoded native
loop that yields on every reduction check are checked, and the main theorem
gives the finite refinement and an infinite raw run for the native one. -/
theorem production_loop_yields :
    ∃ (plan : LiftPlan) (raw : SourceProgram) (names : LiftSourceNames.ModuleNames),
      lift_prepare beamProgram = ok (.Ok plan) ∧
      lift_program beamProgram = ok (.Ok (core plan.ctx.atoms.names)) ∧
      lift_planned plan 0#usize = ok (.Ok (function, vec [])) ∧
      lift_finish plan (vec [function]) (vec [vec []]) = ok (.Ok (core plan.ctx.atoms.names)) ∧
      LiftSourceNames.projectModules link plan (fun _ => []) = some (raw, names) ∧
      opt.fold.canon_cmps (core plan.ctx.atoms.names) 0#usize seedFacts =
        ok (0#u32, core plan.ctx.atoms.names, seedFacts) ∧
      ProductionPipeline (fun _ => True) (code plan.ctx.atoms.names) (code plan.ctx.atoms.names) ∧
      let selected := LiftOptimizedLoopNative.selection runtime (code plan.ctx.atoms.names) ssaState
        (ssaSteps plan.ctx.atoms.names)
      let native := LiftOptimizedLoopNative.state 0
      Nonempty (NativeCuts selected native LiftOptimizedLoopNative.events) ∧
      LiftRename.RenamedObservableRefines names (EndToEnd.SelectedTrace selected.group selected.stops native)
        (fun trace => ∃ fuel, (TracedStep.run (sourceStep runtime raw) fuel entry).1 = trace) ∧
      ∃ rawStates rawEvents, InfiniteRun (sourceStep runtime raw) entry rawStates rawEvents ∧
        ∀ visible, VisiblePrefix LiftOptimizedLoopNative.events visible ↔
          ∃ original, VisiblePrefix rawEvents original ∧ LiftRename.trace (LiftRename.forward names) original = visible := by
  obtain ⟨plan, mc, prepared, modules, ctx, funcs, named, literals, atomNames, finished⟩ := compiled
  let atoms := plan.ctx.atoms.names
  have lifted := planned plan mc modules ctx funcs named literals
  have seq := LiftParallel.sequential_at_prepared_base prepared finished
    (fun i inside => by
      change i < 1 at inside
      obtain rfl : i = 0 := Nat.eq_zero_of_le_zero (by omega)
      simp [LiftAssembly.poolPrefix, literals]) (plannedRow lifted)
  obtain ⟨raw, names, projectedSource, _, rows⟩ := rawProjection plan mc modules ctx named
  have stages := pipeline atoms
  rw [projected] at stages
  refine ⟨plan, raw, names, prepared, seq, lifted, finished, projectedSource, canon atoms, stages, ?_⟩
  let selected := LiftOptimizedLoopNative.selection runtime (code atoms) ssaState (ssaSteps atoms)
  have initial := LiftOptimizedLoopNative.initial runtime (code atoms) ssaState (ssaSteps atoms)
  let cuts := LiftOptimizedLoopNative.cuts runtime (code atoms) ssaState (ssaSteps atoms)
  have fits : plan.literals.val.length < 2 ^ 32 := by rw [literals]; decide
  have linked : (LiftVertical.project (target atoms)).RuntimeLinked runtime := by
    rw [projected]
    right
    change (atoms.val[25]? = some "erlang" ∨ _) ∧ (atoms.val[33]? = some "load_nif" ∨ _)
    rw [show atoms.val = echoAtoms from atomNames]
    exact ⟨.inl rfl, .inl rfl⟩
  have compatible : LiftRename.EncodingCompatible (LiftRename.forward names) runtime id :=
    LiftRename.RuntimeCompatible.of_constant_waiting _ _ (fun _ _ => rfl) (fun _ _ _ => rfl)
  have validCall : call.ValidFor (LiftVertical.project (target atoms)) := by
    intro arg member
    obtain rfl := List.mem_singleton.mp member
    exact .int _
  have called : call.entry (LiftVertical.project (target atoms)) = some ⟨31, 0⟩ := by
    rw [projected]
    with_unfolding_all rfl
  have optimizedCall : call.entry (code atoms) = some ⟨31, 0⟩ := by with_unfolding_all rfl
  have representable : LiftVertical.Representable (target atoms) := by
    rw [targetReference]
    exact LiftVertical.reference_representable _
  have aligned : EntryAlignment (core atoms) runtime (folded raw names) (target atoms)
      (LiftRename.state (LiftRename.forward names) entry) (State.initial ⟨31, 0⟩ process [value]) := by
    rw [renamedEntry]
    exact alignment plan mc literals (foldedRows rows names) runtime process [value]
  obtain ⟨_, _, finite, infinite⟩ := production_optimized_native_refines_raw
    (call := call) (foldSites := fun _ => false) (process := process) (entry := entry)
    prepared fits seq finished (plannedRow lifted) (targetProjected atoms) projectedSource
    (by rw [projected]; exact stages) trivial linked validCall called optimizedCall selected initial representable
    aligned compatible (sourceCovered rows names)
  obtain ⟨rawStates, rawEvents, rawRun, related⟩ := infinite LiftOptimizedLoopNative.events cuts
  exact ⟨⟨cuts⟩, finite, rawStates, rawEvents, rawRun, related⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoop
