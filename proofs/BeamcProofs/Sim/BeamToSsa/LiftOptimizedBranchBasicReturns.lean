import BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranchAlignment
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranchProjection
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranchLanding
import BeamcProofs.Sim.BeamToSsa.LiftOptimized
import BeamcProofs.Sim.BeamToSsa.LiftBranchCompile
import BeamcProofs.Sim.BeamToSsa.LiftBranchOptimize
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranchNative
import BeamcProofs.Sim.BeamToSsa.LiftParallel
import BeamcProofs.Sim.BeamToSsa.LiftStopSites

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
local instance progOfLiftOptimizedBranchBasicReturns (n) : LiftMixed.ProgOf (core n) := ⟨none⟩


def layout : SsaToMach.FullTrace.Placement where
  place _ slot := .gpr slot
  slot _ location := match location with
    | .gpr slot => some slot
    | _ => none
  recover _ _ := rfl

theorem plannedRow {plan : LiftPlan}
    (run : lift_planned plan 0#usize = ok (.Ok (function, vec []))) :
    ∀ (i : Usize) f localLits,
      (vec [function]).val[i.val]? = some f → (vec [vec []]).val[i.val]? = some localLits →
      lift_planned plan i = ok (.Ok (f, localLits)) := by
  intro i f localLits row pool
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp row
  change i.val < 1 at inside
  have value : i.val = 0 := by omega
  have zero : i = 0#usize := UScalar.eq_of_val_eq value
  subst i
  obtain rfl := Option.some.inj row.symm
  obtain rfl := Option.some.inj pool.symm
  exact run

theorem sequential {plan : LiftPlan}
    (prepared : lift_prepare beamProgram = ok (.Ok plan))
    (planned : lift_planned plan 0#usize = ok (.Ok (function, vec [])))
    (finished : lift_finish plan (vec [function]) (vec [vec []]) = ok (.Ok (core plan.ctx.atoms.names))) :
    lift_program beamProgram = ok (.Ok (core plan.ctx.atoms.names)) := by
  refine LiftParallel.sequential_at_prepared_base prepared finished ?_ (plannedRow planned)
  intro i inside
  change i < 1 at inside
  obtain rfl : i = 0 := by omega
  simp [LiftAssembly.poolPrefix]

private theorem standardSteps (atoms : alloc.vec.Vec String) (hit : Bool) :
    (∀ i < 4, FullSsa.step runtime (LiftVertical.project (target atoms)) (ssaState hit i) =
      .next [] (ssaState hit (i + 1))) ∧
      FullSsa.step runtime (LiftVertical.project (target atoms)) (ssaState hit 4) =
        .done [.evReturn (.int (answer hit))] (.returned (.int (answer hit))) := by
  obtain ⟨next, done⟩ := targetSteps atoms hit
  exact ⟨fun _ inside => (LiftVertical.step_project (representable atoms) runtime _).symm.trans (next _ inside),
    (LiftVertical.step_project (representable atoms) runtime _).symm.trans done⟩

private def Selection (atoms : alloc.vec.Vec String) :=
  EndToEnd.TraceSelection (x86LTS LiftOptimizedBranchNative.bytes) LiftOptimizedBranchNative.abi runtime
    (x86RedsBackend LiftOptimizedBranchNative.bytes) LiftOptimizedBranchNative.costs
    (SsaToMach.FullTrace.step runtime (LiftVertical.project (target atoms)) layout)

theorem checkedPipeline (atoms : alloc.vec.Vec String)
    {facts after : opt.facts.Facts} {out : ssa.SsaProgram} {lowered : LiftSsaExt.Program}
    (seed : opt.facts.Facts.all_any (core atoms) = ok facts)
    (run : opt.fold.canon_cmps (core atoms) 0#usize facts = ok (0#u32, out, after))
    (projected : LiftSsaExt.program (funIndex := none) out external = some lowered) :
    ProductionPipeline (fun _ => True) (LiftVertical.project (target atoms)) (LiftVertical.project lowered) := by
  obtain ⟨expected, _, before, compared⟩ := canon atoms
  have factEq := Result.ok_injective (seed.symm.trans before)
  subst expected
  have coreEq := congrArg (fun triple : U32 × ssa.SsaProgram × opt.facts.Facts => triple.2.1)
    (Result.ok_injective (run.symm.trans compared))
  dsimp only at coreEq
  subst out
  have lowerEq := Option.some.inj (projected.symm.trans (targetProjected atoms))
  subst lowered
  exact .single (.ofIdentity _ rfl)

/-- A single decoded x86 function follows both exits of the real BEAM
SELECT_VAL. Both production lifters, the extracted optimizer execution,
and the actual comparison, write and return paths enter the main theorem. -/
theorem production_branch_returns :
    ∃ (plan : LiftPlan) (raw : SourceProgram) (ids : LiftSourceNames.ModuleNames),
      lift_prepare beamProgram = ok (.Ok plan) ∧
      lift_program beamProgram = ok (.Ok (core plan.ctx.atoms.names)) ∧
      lift_planned plan 0#usize = ok (.Ok (function, vec [])) ∧
      lift_finish plan (vec [function]) (vec [vec []]) = ok (.Ok (core plan.ctx.atoms.names)) ∧
      LiftSourceNames.projectModules link plan (fun _ => []) = some (raw, ids) ∧
      raw.tables.exports 31 32 1 = .function 2 ∧
      LiftSsaExt.program (funIndex := none) (core plan.ctx.atoms.names) external = some (target plan.ctx.atoms.names) ∧
      LiftVertical.Representable (target plan.ctx.atoms.names) ∧
      (∃ facts next, opt.facts.Facts.all_any (core plan.ctx.atoms.names) = ok facts ∧
        opt.fold.canon_cmps (core plan.ctx.atoms.names) 0#usize facts =
          ok (0#u32, core plan.ctx.atoms.names, next)) ∧
      ∀ hit, ∃ selected : Selection plan.ctx.atoms.names,
        let native := LiftOptimizedBranchNative.state hit 0
        selected.represents (ssaState hit 0) native ∧
        EndToEnd.SelectedTrace selected.group selected.stops native [.evReturn (.int (answer hit))] ∧
        (∃ fuel, (TracedStep.run (sourceStep runtime raw) fuel (beamState hit 0)).1 =
          [.evReturn (.int (answer hit))]) ∧
        LiftRename.RenamedObservableRefines ids (EndToEnd.SelectedTrace selected.group selected.stops native)
          (fun trace => ∃ fuel, (TracedStep.run (sourceStep runtime raw) fuel (beamState hit 0)).1 = trace) ∧
        ∀ events, NativeCuts selected native events →
          ∃ states rawEvents, InfiniteRun (sourceStep runtime raw) (beamState hit 0) states rawEvents ∧
            ∀ visible, VisiblePrefix events visible ↔ ∃ original, VisiblePrefix rawEvents original ∧
              LiftRename.trace (LiftRename.forward ids) original = visible := by
  obtain ⟨plan, mc, prepared, planned, finished, modules, contexts, named, names, literals⟩ := compiles
  obtain ⟨raw, ids, projected, exported, rows⟩ := rawProjection plan mc modules contexts named
  let atoms := plan.ctx.atoms.names
  have fits : plan.literals.val.length < 2 ^ 32 := by rw [literals]; decide
  have seq := sequential prepared planned finished
  obtain ⟨facts, nextFacts, allAny, optimized⟩ := canon atoms
  have pipeline := checkedPipeline atoms allAny optimized (targetProjected atoms)
  have linked : (LiftVertical.project (target atoms)).RuntimeLinked runtime := by
    right
    change (atoms.val[25]? = some "erlang" ∨ _) ∧ (atoms.val[33]? = some "load_nif" ∨ _)
    rw [show atoms.val = echoAtoms from names]
    exact ⟨.inl rfl, .inl rfl⟩
  have compatible : LiftRename.EncodingCompatible (LiftRename.forward ids) runtime id :=
    LiftRename.RuntimeCompatible.of_constant_waiting _ _ (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ _ => rfl)
  refine ⟨plan, raw, ids, prepared, seq, planned, finished, projected, exported, targetProjected atoms,
    representable atoms, ⟨facts, nextFacts, allAny, optimized⟩, ?_⟩
  intro hit
  obtain ⟨steps, done⟩ := standardSteps atoms hit
  let selected := LiftOptimizedBranchNative.selection runtime _ layout hit (ssaState hit) steps done
  obtain ⟨initial, returns⟩ := LiftOptimizedBranchNative.selection_returns runtime _ layout hit (ssaState hit) steps done
  have called : (call hit).entry (LiftVertical.project (target atoms)) = some ⟨31, 0⟩ := by
    with_unfolding_all rfl
  have validCall : (call hit).ValidFor (LiftVertical.project (target atoms)) := by
    intro arg member
    obtain rfl := List.mem_singleton.mp member
    cases hit <;> exact .int _
  have aligned := branchAlignment plan mc literals raw ids rows hit
  obtain ⟨_, _, finite, infinite⟩ := production_optimized_native_refines_raw
    (call := call hit) (foldSites := fun _ => false) (process := process)
    prepared fits seq finished (plannedRow planned) (targetProjected atoms) projected pipeline
    trivial linked validCall called called selected initial (representable atoms) aligned compatible
    (sourceCovered rows ids hit)
  refine ⟨selected, initial, returns, ⟨5, ?_⟩, finite, infinite⟩
  obtain ⟨next, stop⟩ := sourceSteps rows hit
  simp only [TracedStep.run, next 0 (by decide), next 1 (by decide), next 2 (by decide), next 3 (by decide), stop,
    List.nil_append]

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranch
