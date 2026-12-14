import BeamcProofs.Sim.BeamToSsa.LiftOptimizedTailSource
import Mathlib.Tactic.IntervalCases
import BeamcProofs.Sim.BeamToSsa.LiftRenameTrace
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedRelations
import BeamcProofs.Sim.BeamToSsa.LiftTailCallReturnFixture
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedTailStagePaths
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedTailInputs
import BeamcProofs.Sim.BeamToSsa.LiftParallel
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedTailSites

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedTail

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcCore.Lift.ssa.program
open BeamcProofs.Opt.Extracted BeamcProofs.Opt.FullPassSound
open ProgramSimulation (Reachable)
open LiftGuard LiftOptimized LiftReverse
open LiftOptimizedEcho.Fixture (vec echoRawBlocks echoRawBefore echoRawReturn echoRawEntry
  echoEntrySuccessors echoReturnSuccessors)
open LiftOptimizedEcho.Fixture.TailCall
open LiftOptimizedTailStage

/-- Fixture core: claims no program (`LIFT-PLACEMENT-ORIGIN` is vacuous for it). -/
local instance progOfLiftOptimizedTailAlignment (n) : LiftMixed.ProgOf (core n) := ⟨none⟩

def target (names : alloc.vec.Vec String) : LiftSsaExt.Program := .reference (before names)

theorem compacted_quiet_steps (atoms : alloc.vec.Vec String) :
    (∀ i < 4, FullSsa.step runtime (compacted atoms) (pathState runtime process value i) =
      .next [] (pathState runtime process value (i + 1))) ∧
      FullSsa.step runtime (compacted atoms) (pathState runtime process value 4) =
        .done [.evReturn value] (.returned value) := by
  obtain ⟨next, done⟩ := compacted_steps atoms runtime process value
  refine ⟨?_, done⟩
  intro i inside
  rw [next i inside]
  interval_cases i <;> with_unfolding_all rfl

private theorem rawReturnReachable : LiftReachability.Reachable echoRawBlocks 2 :=
  .edge .entry ⟨echoRawEntry, vec [2#u32], 2#u32, rfl, echoEntrySuccessors, by simp [vec], rfl⟩

private def visits : alloc.vec.Vec U32 := vec [0#u32, ssa.verify.NONE, 1#u32]

private theorem rawVisited (i : Nat) :
    BeamcProofs.Ssa.marked visits.val i ↔ LiftReachability.Reachable echoRawBlocks i := by
  have bounds : ∀ i, LiftReachability.Reachable echoRawBlocks i ↔ i = 0 ∨ i = 2 := by
    intro i
    constructor
    · intro reached
      induction reached with
      | entry => exact .inl rfl
      | @edge origin target _ edge ih =>
        obtain ⟨row, successors, id, found, computed, member, valueAt⟩ := edge
        rcases ih with rfl | rfl
        · change some echoRawEntry = some row at found
          obtain rfl := Option.some.inj found.symm
          rw [echoEntrySuccessors] at computed
          obtain rfl := Result.ok_injective computed.symm
          change id ∈ [2#u32] at member
          obtain rfl := List.mem_singleton.mp member
          exact .inr valueAt.symm
        · change some echoRawReturn = some row at found
          obtain rfl := Option.some.inj found.symm
          rw [echoReturnSuccessors] at computed
          obtain rfl := Result.ok_injective computed.symm
          change id ∈ [] at member
          cases member
    · rintro (rfl | rfl)
      · exact .entry
      · exact rawReturnReachable
  rw [bounds]
  rcases i with _ | _ | _ | i
  · change 0#u32 ≠ ssa.verify.NONE ↔ _
    with_unfolding_all decide
  · change ssa.verify.NONE ≠ ssa.verify.NONE ↔ _
    simp
  · change 1#u32 ≠ ssa.verify.NONE ↔ _
    with_unfolding_all decide
  · simp [BeamcProofs.Ssa.marked, BeamcProofs.Ssa.slot, visits, vec]

private theorem return_registers (prep : Prepared) :
    LiftFrame.RegistersAgree (returnCursor prep.plan prep.context) callee.blocks.val[0].params.val
      (sourceState 3).frame.regs (calleeBody runtime process value).frame.regs := by
  constructor
  · intro i range id binding
    change i < 3 at range
    change ([some 1#u32, none, none] : List (Option U32))[i]? = some (some id) at binding
    interval_cases i
    · obtain rfl := Option.some.inj (Option.some.inj binding.symm)
      with_unfolding_all rfl
    · cases binding
    · cases binding
  · intro i range
    change i < 0 at range
    omega
  · intro i range id binding
    change i < 3 at range
    change ([some 1#u32, none, none] : List (Option U32))[i]? = some (some id) at binding
    interval_cases i
    · with_unfolding_all rfl
    · cases binding
    · cases binding
  · intro i range
    change i < 0 at range
    omega
  · intro i range
    change i < 0 at range
    omega
  · intro i range
    change i < 0 at range
    omega

private theorem callee_label (prep : Prepared) :
    LiftMixed.PendingBlockLabel (core prep.plan.ctx.atoms.names) (sourceState 2).frame
      (calleeBody runtime process value).frame := by
  obtain ⟨lifted, module, emitted, cursor⟩ := returnEmitted prep.plan prep.context
  let context := (Frontend.moduleContext link beamModule []).get (by with_unfolding_all rfl)
  refine ⟨{
    fn := callee
    lifted := lifted
    context := context
    block := 1#usize
    bytecode := 7#usize
    state := returnCursor prep.plan prep.context
    base := 3
    offset := 0
    current := 2#u32
    dense := 1#u32
    original := echoRawReturn
    prefixRow := echoRawBefore
    row := callee.blocks.val[1]
    entry := callee.blocks.val[0]
    visited := visits
    sameModule := by rw [module]; with_unfolding_all rfl
    sourcePc := by with_unfolding_all rfl
    emission := cursor
    active := rfl
    prefixAt := rfl
    originalAt := by rw [emitted]; rfl
    reachable := by rw [emitted]; exact rawReturnReachable
    visitedWidth := by rw [emitted]; rfl
    visitedRows := by rw [emitted]; exact rawVisited
    rank := by with_unfolding_all rfl
    sourceMod := by with_unfolding_all rfl
    functionMod := by with_unfolding_all rfl
    linked := by with_unfolding_all rfl
    rowAt := rfl
    entryAt := rfl
    instructionPrefix := List.nil_prefix
    widthLower := by decide
    widthUpper := by decide
    offsetEq := rfl
    targetPc := by with_unfolding_all rfl
    registers := return_registers prep
    registerWidth := ⟨rfl, by change 3 ≤ U32.max; scalar_tac⟩
    handlers := ⟨.nil, rfl, rfl⟩
    contextOrigin := fun _ h => nomatch h },
    6#usize, beamModule.code.val[6], rfl, rfl, by with_unfolding_all rfl,
    by rw [module]; rfl, rfl⟩

private theorem before_quiet (atomNames : alloc.vec.Vec String) :
    ∀ i < 5, LiftSsaExt.step runtime (target atomNames) (pathState runtime process value i) =
      .next [] (pathState runtime process value (i + 1)) := by
  obtain ⟨steps, _⟩ := before_steps atomNames runtime process value
  intro i inside
  rw [target, LiftSsaExt.step_reference, steps i inside]
  interval_cases i <;> with_unfolding_all rfl

private def TailPair (s t : State Unit) : Prop :=
  (s = sourceState 1 ∧ t = callerBody runtime process value) ∨
  (s = sourceState 2 ∧ t = calleeBody runtime process value) ∨
  (s = sourceState 3 ∧ t = calleeBody runtime process value)

private theorem callee_entry (prep : Prepared) :
    LiftMixed.CalleeEntry (core prep.plan.ctx.atoms.names) (target prep.plan.ctx.atoms.names)
      (sourceState 2).frame (calleeStart runtime process value).frame (some 3) := by
  let exit : FullSsa.Edge := ⟨5, [(2, .param 1)]⟩
  refine ⟨(calleeBody runtime process value).frame, 2, ?_, .inr (callee_label prep), ?_⟩
  · refine .check (cost := 1) (by with_unfolding_all rfl) ?_
    exact .jump (edge := exit) (writes := [(2, value)])
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) (.done _)
  · intro length exactWidth
    exact Option.some.inj exactWidth

theorem aligned (prep : Prepared) (raw : SourceProgram) (names : LiftSourceNames.ModuleNames)
    (rows : SourceRows raw) :
    EntryAlignment (core prep.plan.ctx.atoms.names) runtime (folded raw names) (target prep.plan.ctx.atoms.names)
      (LiftRename.state (LiftRename.forward names) (sourceState 0)) (start process value) := by
  rw [renamed_start]
  let namesTable := prep.plan.ctx.atoms.names
  have fetched := folded_rows rows names
  obtain ⟨sourceNext, sourceEnd⟩ := source_steps fetched
  have ssaNext := before_quiet namesTable
  have targetEnd : FullSsa.step runtime (before namesTable) (calleeBody runtime process value) =
      .done [.evReturn value] (.returned value) := (before_steps namesTable runtime process value).2
  have callerLabel : LiftMixed.PendingBlockLabel (core namesTable)
      (sourceState 0).frame (callerBody runtime process value).frame :=
    LiftOptimizedTailSites.call_site .transfer prep.plan prep.context value (LiftOptimizedEcho.Fixture.TailCursor.transfer_labels prep)
  obtain ⟨caller, _, _, _, _, _⟩ := callerLabel
  have pending := callee_label prep
  have calleeLabel := pending
  obtain ⟨callee, _, _, _, _, _⟩ := calleeLabel
  refine ⟨sourceState 1, callerBody runtime process value, 1, 2, [], [],
    .cons (sourceNext 0 (by decide)) (.nil _), rfl,
    .cons (ssaNext 0 (by decide)) (.cons (ssaNext 1 (by decide)) (.nil _)), rfl,
    ⟨CoupledCoverage.ofContinuingSites TailPair (.inl ⟨rfl, rfl⟩) ?_ ?_ ?_ ?_⟩⟩
  · intro s _ _ _ _ _ _ _ _ _ _ _ reached _ _ atCall
    obtain ⟨i, _, hi, rfl⟩ := reachable_index (fun i h => ⟨[], sourceNext i h⟩) ⟨_, _, sourceEnd⟩
      (i := 1) (by decide) reached
    interval_cases i <;> rw [fetched _ (by decide)] at atCall <;> cases atCall
  · rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨.inl ⟨caller⟩, .nil, by with_unfolding_all rfl⟩
    · exact ⟨.inr (.inr (.inl pending)), .nil, by with_unfolding_all rfl⟩
    · exact ⟨.inl ⟨callee⟩, .nil, by with_unfolding_all rfl⟩
  · rintro _ _ s' events _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) takes
    · obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic takes (sourceNext 1 (by decide))
      have callSite : LiftMixed.LocalStepSite runtime (folded raw names) (target namesTable)
          (sourceState 1) (callerBody runtime process value) caller (some 3) :=
        .call .direct (sourcePc := 6) (targetPc := 3) (args := [.reg 0]) (operands := [.param 3])
          (values := [value]) (fetched 1 (by decide)) (by with_unfolding_all rfl)
          rfl rfl trivial .tail (callee_entry prep)
      exact ⟨3, [], calleeBody runtime process value, .placed caller callSite,
        .cons (ssaNext 2 (by decide)) (.cons (ssaNext 3 (by decide))
          (.cons (ssaNext 4 (by decide)) (.nil _))), fun _ => .inr (.inl ⟨rfl, rfl⟩)⟩
    · obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic takes (sourceNext 2 (by decide))
      exact ⟨0, [], calleeBody runtime process value, .blockLabel pending (fetched 2 (by decide)),
        .nil _, fun _ => .inr (.inr ⟨rfl, rfl⟩)⟩
    · rw [sourceEnd] at takes
      cases takes
  · rintro _ _ _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) stopped
    · exact (stopped _ _ (sourceNext 1 (by decide))).elim
    · exact (stopped _ _ (sourceNext 2 (by decide))).elim
    · rw [sourceEnd]
      exact .done (.refl _) rfl ((LiftSsaExt.step_reference runtime (before namesTable) _).trans targetEnd) rfl

theorem planned_rows (prep : Prepared)
    (callerRun : lift_planned prep.plan 0#usize = ok (.Ok (caller, vec [])))
    (calleeRun : lift_planned prep.plan 1#usize = ok (.Ok (callee, vec []))) :
    ∀ (i : Usize) f localLits,
      functions.val[i.val]? = some f → pools.val[i.val]? = some localLits →
      lift_planned prep.plan i = ok (.Ok (f, localLits)) := by
  intro i f localLits row pool
  have inside := (List.getElem?_eq_some_iff.mp row).1
  change i.val < 2 at inside
  have choice : i.val = 0 ∨ i.val = 1 := by omega
  rcases choice with index | index
  · obtain rfl : i = 0#usize := UScalar.eq_of_val_eq index
    obtain rfl := Option.some.inj row.symm
    obtain rfl := Option.some.inj pool.symm
    exact callerRun
  · obtain rfl : i = 1#usize := UScalar.eq_of_val_eq index
    obtain rfl := Option.some.inj row.symm
    obtain rfl := Option.some.inj pool.symm
    exact calleeRun

theorem sequential (prep : Prepared)
    (callerRun : lift_planned prep.plan 0#usize = ok (.Ok (caller, vec [])))
    (calleeRun : lift_planned prep.plan 1#usize = ok (.Ok (callee, vec [])))
    (finished : lift_finish prep.plan functions pools = ok (.Ok (core prep.plan.ctx.atoms.names))) :
    lift_program beamProgram = ok (.Ok (core prep.plan.ctx.atoms.names)) := by
  refine LiftParallel.sequential_at_prepared_base prep.ready finished ?_ (planned_rows prep callerRun calleeRun)
  intro i inside
  change i < 2 at inside
  interval_cases i
  · simp [LiftAssembly.poolPrefix]
  · rw [LiftAssembly.poolPrefix, prep.noLiterals]
    with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedTail
