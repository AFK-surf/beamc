import BeamcProofs.Sim.BeamToSsa.LiftTypeSolution
import BeamcProofs.Top.LiftHopF0FallthroughSite

/-! # The type analysis of a prepared function

`prepared_solution` places `LiftTypeSolution.pruned_solution` in the lifter's pipeline: which state the analysis
ran on, and that the emitter reads its result on ordered blocks. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftTypeFlow

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim.BeamToSsa.LiftPreparedFrames

theorem blocks_ordered {base : FnLift} (length : base.bstart.val.length = base.bend.val.length)
    (contiguous : LiftF0Split.Contiguous base.bstart base.bend)
    (before : LiftF0Split.StartsBeforeEnds base.bstart base.bend) : BlocksOrdered base := by
  refine ⟨fun b first at' => ?_, fun b b' limit first less limitAt firstAt => ?_⟩
  · have inside : b < base.bend.val.length := length ▸ (List.getElem?_eq_some_iff.mp at').1
    exact ⟨_, List.getElem?_eq_getElem inside⟩
  · obtain ⟨n, rfl⟩ : ∃ n, b' = b + 1 + n := ⟨b' - (b + 1), by omega⟩
    induction n generalizing first with
    | zero =>
      have ended := contiguous b first firstAt
      rw [limitAt] at ended
      exact le_of_eq (congrArg UScalar.val (Option.some.inj ended))
    | succ n ih =>
      have inside : b + 1 + n < base.bstart.val.length := by
        have := (List.getElem?_eq_some_iff.mp firstAt).1
        omega
      have prior := List.getElem?_eq_getElem inside
      exact (ih _ (by omega) prior).trans
        (Nat.le_of_lt (before (b + 1 + n) _ first prior (contiguous (b + 1 + n) first firstAt)))

/-- **The type analysis behind a prepared function.** `effects` is the lifter's state after `compute_effects`,
`pruned` the state the type analysis leaves; the emitter's rows are the pruned ones, on the same blocks. -/
theorem prepared_solution {input : LiftInput} {info : ssa.program.FuncInfo} {ready : FnLift}
    (small : input.m.code.val.length ≤ U32.max) (prepared : LiftFunction.Prepared input info ready) :
    ∃ (layout effects pruned : FnLift), layout.effs.val = [] ∧
      FnLift.compute_effects layout input = ok (.Ok (), effects) ∧
      FnLift.prune_guard_failures effects input = ok (.Ok (), pruned) ∧ ready.effs = pruned.effs ∧
      BlocksOrdered effects ∧ LiftSplitLabels.AtLabels input.m.code effects.bstart ∧
      layout.lay = effects.lay ∧ ready.lay = effects.lay ∧ effects.fi = info ∧
      ready.bstart = effects.bstart ∧ ready.bend = effects.bend ∧ ready.label_block = effects.label_block := by
  obtain ⟨labels, split, layout, effects, pruned, handlers, _, splitRun, layoutRun, effectsRun, pruneRun,
    handlerRun, liveRun⟩ := prepared
  obtain ⟨-, -, lengths, before, count⟩ :=
    LiftF0Split.split_ends_labels (self := LiftFunction.initialState input info labels) rfl rfl splitRun
  have contiguous := LiftF0Split.split_contiguous (self := LiftFunction.initialState input info labels) rfl rfl splitRun
  have atLabels := LiftSplitLabels.split_labels (self := LiftFunction.initialState input info labels) rfl splitRun
  have splitShape : split = { LiftFunction.initialState input info labels with
      bstart := split.bstart, bend := split.bend, label_block := split.label_block } := by
    unfold FnLift.split_blocks at splitRun
    obtain ⟨⟨_, _, _, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp splitRun
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    rfl
  have layoutShape := LiftEmissionGrowth.Worker.compute_layout_shape split input _ layoutRun
  have effectsShape : effects = { layout with effs := effects.effs } := by
    unfold FnLift.compute_effects at effectsRun
    obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp effectsRun
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    rfl
  have pruneShape := LiftPreparedFrames.guard_pruning_frame pruneRun
  have starts : effects.bstart = split.bstart := by rw [effectsShape, layoutShape]
  have ends : effects.bend = split.bend := by rw [effectsShape, layoutShape]
  have prunedStarts : pruned.bstart = effects.bstart := by rw [pruneShape]
  have fresh : pruned.entry_state.val = [] := by
    rw [pruneShape, effectsShape, layoutShape, splitShape]
    rfl
  have handlersShape := (LiftHandlerAnalysis.analysis_facts fresh
    (by rw [prunedStarts, starts]; exact count.trans small) handlerRun).1
  have liveShape : ready = { handlers with live := ready.live } := by
    unfold FnLift.liveness at liveRun
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp liveRun
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [← Result.ok_injective run]
  refine ⟨layout, effects, pruned, ?_, effectsRun, pruneRun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [layoutShape, splitShape]; rfl
  · rw [liveShape, handlersShape]
  · refine blocks_ordered ?_ ?_ ?_
    · rw [starts, ends]; exact lengths
    · rw [starts, ends]; exact contiguous
    · rw [starts, ends]; exact before
  · rw [starts]; exact atLabels
  · rw [effectsShape]
  · rw [liveShape, handlersShape, pruneShape]
  · rw [effectsShape, layoutShape, splitShape]; rfl
  · rw [liveShape, handlersShape, pruneShape]
  · rw [liveShape, handlersShape, pruneShape]
  · rw [liveShape, handlersShape, pruneShape]

end BeamcProofs.Sim.BeamToSsa.LiftTypeFlow
