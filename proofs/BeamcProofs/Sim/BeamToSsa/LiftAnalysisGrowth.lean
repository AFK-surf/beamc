import BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth

namespace BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth

set_option maxRecDepth 2048
set_option maxHeartbeats 3000000

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

emission_growth liveness split_blocks compute_effects
emission_growth propagate propagate_edges_loop.body propagate_edges_loop propagate_edges handler_instruction handler_reaches_block_end_loop.body handler_reaches_block_end_loop handler_reaches_block_end handler_block handler_analysis_loop.body handler_analysis_loop handler_analysis

emission_growth propagate_instruction_types propagate_types_loop.body propagate_types_loop propagate_types

namespace Worker

/-- The layout pass only sets the register layout. -/
theorem compute_layout_shape (self : FnLift) (input : LiftInput) :
    Post (FnLift.compute_layout self input) (fun out => out = { self with lay := out.lay }) := by
  intro out run
  unfold FnLift.compute_layout at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run <;> (obtain rfl := Result.ok_injective run; rfl)

/-- The search for a guarded failure only reads the state. -/
theorem prune_search (self : FnLift) (g : Usize) :
    Post (FnLift.prune_guard_failures_loop0 self g) (fun out => ∃ found,
      out = (self.new_lits, self.lit_base, self.fi, self.lay, self.bstart, self.bend, self.label_block, self.effs,
        self.entry_state, self.live, self.blocks, self.val_types, self.ssa_of, self.param_regs, self.regs,
        self.cur, self.hstack, found)) := by
  unfold FnLift.prune_guard_failures_loop0
  refine post_loop (body := fun g => FnLift.prune_guard_failures_loop0.body self g) (invariant := fun _ => True)
    trivial ?_
  intro g _ step stepped
  unfold FnLift.prune_guard_failures_loop0.body at stepped
  dsimp only at stepped
  split at stepped
  · obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    split at stepped
    · obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain rfl := Result.ok_injective stepped
      trivial
    · obtain rfl := Result.ok_injective stepped
      exact ⟨g, rfl⟩
  · obtain rfl := Result.ok_injective stepped
    exact ⟨g, rfl⟩

/-- Dropping the edges of total BIFs only changes the effect rows. -/
theorem prune_edges (self : FnLift) (i : Usize) :
    Post (FnLift.prune_guard_failures_loop1_loop0 self i) (fun out => ∃ effs : alloc.vec.Vec ssa.lift.Eff,
      out = (self.new_lits, self.lit_base, self.fi, self.lay, self.bstart, self.bend, self.label_block, effs,
        self.entry_state, self.live, self.blocks, self.val_types, self.ssa_of, self.param_regs, self.regs,
        self.cur, self.hstack)) := by
  unfold FnLift.prune_guard_failures_loop1_loop0
  refine post_loop (body := fun cursor => FnLift.prune_guard_failures_loop1_loop0.body cursor.1 cursor.2)
    (invariant := fun (cursor : FnLift × Usize) => cursor.1 = { self with effs := cursor.1.effs }) rfl ?_
  rintro ⟨current, i⟩ same step stepped
  change current = { self with effs := current.effs } at same
  dsimp only at stepped
  unfold FnLift.prune_guard_failures_loop1_loop0.body at stepped
  dsimp only at stepped
  split at stepped
  · obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain rfl := Result.ok_injective stepped
    change { current with effs := _ } = _
    rw [same]
  · obtain rfl := Result.ok_injective stepped
    refine ⟨current.effs, ?_⟩
    rw [same]

/-- Pruning guard failures only rewrites effect rows and propagates types. -/
theorem prune_guard_failures (self : FnLift) (input : LiftInput) {floor : Nat} {origin : FnLift}
    (held : Keeps floor origin self) :
    Post (FnLift.prune_guard_failures self input) (fun out => Keeps floor origin out.2 ∧ count self ≤ count out.2) := by
  intro out run
  unfold FnLift.prune_guard_failures at run
  obtain ⟨found, searched, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨g, rfl⟩ := prune_search self 0#usize _ searched
  simp only [uncurry_apply_pair] at run
  split at run
  · obtain rfl := Result.ok_injective run
    exact ⟨held, le_refl _⟩
  · simp only [lift, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨label, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases label with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain rfl := Result.ok_injective run
      exact ⟨held, le_refl _⟩
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      unfold FnLift.prune_guard_failures_loop1 at run
      refine post_loop
        (invariant := fun (cursor : FnLift × alloc.vec.Vec (Option (alloc.vec.Vec U16)) × alloc.vec.Vec Usize × Usize) =>
          Keeps floor origin cursor.1 ∧ count self ≤ count cursor.1)
        (property := fun out => Keeps floor origin out.2 ∧ count self ≤ count out.2)
        ⟨held, le_refl _⟩ ?_ out run
      rintro ⟨current, entries, work, wi⟩ ⟨kept, grown⟩ step stepped
      change Keeps floor origin current at kept
      change count self ≤ count current at grown
      dsimp only at stepped
      unfold FnLift.prune_guard_failures_loop1.body at stepped
      dsimp only at stepped
      split at stepped
      · simp only [lift, bind_ok] at stepped
        obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨⟨result, next, _, _⟩, propagated, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨nextKept, nextGrown⟩ := propagate_types current _ _ _ _ _ kept _ propagated
        cases result with
        | Ok _ =>
          simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at stepped
          obtain rfl := Result.ok_injective stepped
          exact ⟨nextKept, grown.trans nextGrown.1⟩
        | Err _ =>
          simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at stepped
          obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
          obtain rfl := Result.ok_injective stepped
          exact ⟨nextKept, grown.trans nextGrown.1⟩
      · obtain ⟨fields, pruned, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
        obtain ⟨_, rfl⟩ := prune_edges current 0#usize _ pruned
        simp only [uncurry_apply_pair] at stepped
        obtain rfl := Result.ok_injective stepped
        exact ⟨kept, grown⟩

end Worker

end BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth
