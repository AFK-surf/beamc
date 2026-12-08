import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailDirectCall
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailCalleeSite
import BeamcProofs.Sim.BeamToSsa.LiftParallel


namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTail

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcCore.Lift.ssa.program
open BeamcProofs.Opt.Extracted BeamcProofs.Opt.FullPassSound
open ProgramSimulation (Reachable)
open LiftGuard LiftMixed LiftOptimized LiftReverse LiftReachableFrames
open LiftOptimizedEcho.Fixture (vec echoRawBefore echoRawEntry echoEntrySuccessors)
open LiftOptimizedEcho.Fixture.NonTailSum
open LiftOptimizedNonTailNative (value argument result)
open LiftOptimizedNonTailStages (external before before_projected)
open LiftOptimizedEcho.Fixture.TailCall (mergedCallee compactedCallee merge_callee compact_callee)

/-- The suspended frames point at the post-call addition. Any returned value
replaces X0, and the saved Y0 still agrees with the caller's SSA argument. -/
private theorem saved_frame (prep : Prepared)
    (compiled : lift_program beamProgram = ok (.Ok (core prep.plan.ctx.atoms.names)))
    {source : SourceProgram} (rows : SourceRows source) :
    SavedFramesAgree (core prep.plan.ctx.atoms.names) (target prep.plan.ctx.atoms.names) beamResume ssaResume := by
  obtain ⟨call, placed, _, entered⟩ := placed_call prep compiled rows
  have stack : call.saved (ssaState 3) :: [] = [ssaResume] := congrArg State.stack entered
  exact (List.cons.inj stack).1 ▸ placed.saved

private theorem callee_entry (prep : Prepared) :
    CalleeEntry (core prep.plan.ctx.atoms.names) (target prep.plan.ctx.atoms.names)
      (sourceState 5).frame (ssaState 4).frame (some 3) := by
  let edge : FullSsa.Edge := ⟨8, [(2, .param 1)]⟩
  refine ⟨(ssaState 6).frame, 2, ?_, .inr (callee_label prep), ?_⟩
  · refine .check (cost := 1) (by with_unfolding_all rfl) ?_
    exact .jump (edge := edge) (writes := [(2, argument)])
      (by with_unfolding_all rfl) rfl (.done _)
  · intro count eqCount
    exact Option.some.inj eqCount

private def pairedIndex : Nat → Nat
  | 1 | 2 | 3 => 2
  | 4 => 3
  | 5 | 6 => 6
  | 7 => 7
  | _ => 8

private def width : Nat → Nat
  | 3 | 6 | 7 => 1
  | 4 => 3
  | _ => 0

private theorem paired_agree (prep : Prepared)
    (compiled : lift_program beamProgram = ok (.Ok (core prep.plan.ctx.atoms.names)))
    {source : SourceProgram} (rows : SourceRows source) (i : Nat) (afterLabel : 1 ≤ i) (within : i ≤ 9) :
    StatesAgree (core prep.plan.ctx.atoms.names) (target prep.plan.ctx.atoms.names)
      (sourceState i) (ssaState (pairedIndex i)) := by
  interval_cases i
  · exact ⟨.inl ⟨caller_placement prep .allocate⟩, .nil, rfl⟩
  · exact ⟨.inl ⟨caller_placement prep .save⟩, .nil, rfl⟩
  · exact ⟨.inl ⟨caller_placement prep .argument⟩, .nil, rfl⟩
  · exact ⟨.inl ⟨caller_placement prep .call⟩, .nil, rfl⟩
  · exact ⟨.inr (.inr (callee_label prep)), .cons (saved_frame prep compiled rows) .nil, rfl⟩
  · exact ⟨.inl ⟨callee_placement prep⟩, .cons (saved_frame prep compiled rows) .nil, rfl⟩
  · exact ⟨.inl ⟨caller_placement prep .combine⟩, .nil, rfl⟩
  · exact ⟨.inl ⟨caller_placement prep .deallocate⟩, .nil, rfl⟩
  · exact ⟨.inl ⟨caller_placement prep .returning⟩, .nil, rfl⟩

private theorem paired_site (prep : Prepared)
    (compiled : lift_program beamProgram = ok (.Ok (core prep.plan.ctx.atoms.names)))
    {source : SourceProgram} (rows : SourceRows source) (i : Nat) (afterLabel : 1 ≤ i) (within : i < 9) :
    ContinuingSite runtime source (target prep.plan.ctx.atoms.names) (core prep.plan.ctx.atoms.names)
      (sourceState i) (ssaState (pairedIndex i)) (some (width i)) := by
  have beforeEnd (site : CallerSite) : (caller_placement prep site).bytecode < 10#usize := by
    cases site <;> exact caller_within _
  interval_cases i
  · refine .placed (caller_placement prep .allocate) (.registers (.reset (ins := allocate) ?_
      (.inl rfl) (rows 1 (by decide)) (stop := 10#usize) rfl (beforeEnd .allocate) rfl))
    rw [caller_bytecode]
    rfl
  · refine .placed (caller_placement prep .save) (.registers (.move
      (src := .x 0#u32) (dst := .y 0#u32) (id := 1#u32) (ins := save) (value := value) ?_
      rfl rfl (rows 2 (by decide)) rfl (by decide : 0 < 3) (by decide : 0 < 1) (by decide : 3 ≤ 1024) rfl
      (stop := 10#usize) rfl (beforeEnd .save) rfl))
    rw [caller_bytecode]
    rfl
  · exact .placed (caller_placement prep .argument) (FramePlacement.small_literal_step (s := sourceState 3)
      (t := ssaState (pairedIndex 3)) (caller_placement prep .argument)
      (LiftSsaExt.program_reference (before_projected _)) (by change [0, 1].Nodup; decide)
      (by change (rawRows true).val.length < _; with_unfolding_all decide) rfl (caller_within .argument)
      (caller_dispatch prep .argument) (next := CallerSite.call.index) rfl rfl rfl rfl (dst := 3#u32)
      (integer := 27#i64) (by with_unfolding_all rfl) (sourceDst := 0) (rows 3 (by decide))
      (by with_unfolding_all rfl) (caller_registers prep .call) (caller_sized prep .call) ⟨.nil, rfl, rfl⟩)
  · obtain ⟨call, placed, sourceEntry, targetEntry⟩ := placed_call prep compiled rows
    refine placed.continuing (caller_placement prep .call) ?_ (.inl (placed.ordinary rfl))
    rw [sourceEntry]
    exact targetEntry ▸ callee_entry prep
  · exact .blockLabel (callee_label prep) (rows 5 (by decide))
  · exact .placed (callee_placement prep) (.returning (id := 1#u32) (value := argument)
      rfl (by decide : 0 < 3) (rows 6 (by decide)) (by with_unfolding_all rfl) rfl (by decide))
  · exact .placed (caller_placement prep .combine) (FramePlacement.arithmetic_step (s := sourceState 7)
      (t := ssaState (pairedIndex 7)) (caller_placement prep .combine) (LiftSsaExt.program_reference (before_projected _)) (by change [0, 1].Nodup; decide)
      (by change (rawRows true).val.length < _; with_unfolding_all decide) rfl (caller_within .combine)
      (caller_dispatch prep .combine) (next := CallerSite.deallocate.index) rfl rfl rfl rfl (kind := .Add)
      (dst := 5#u32) (lhs := 1#u32) (rhs := 4#u32) rfl
      (by with_unfolding_all rfl)
      (src := [.reg 1024, .reg 0]) (sourceDst := 0) (left := 42) (right := 27) (rows 7 (by decide)) rfl
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) (caller_registers prep .deallocate)
      (caller_sized prep .deallocate) ⟨.nil, rfl, rfl⟩)
  · refine .placed (caller_placement prep .deallocate) (.registers (.reset (ins := deallocate) ?_
      (.inr rfl) (rows 8 (by decide)) (stop := 10#usize) rfl (beforeEnd .deallocate) rfl))
    rw [caller_bytecode]
    rfl

private theorem target_segment (atoms : alloc.vec.Vec String) (i : Nat) (afterLabel : 1 ≤ i) (within : i < 9) :
    Segment (LiftSsaExt.step runtime (target atoms)) (ssaState (pairedIndex i)) (width i) []
      (ssaState (pairedIndex (i + 1))) := by
  have step := target_steps atoms
  interval_cases i
  · exact .nil _
  · exact .nil _
  · exact .cons (step 2 (by decide)) (.nil _)
  · exact .cons (step 3 (by decide)) (.cons (step 4 (by decide)) (.cons (step 5 (by decide)) (.nil _)))
  · exact .nil _
  · exact .cons (step 6 (by decide)) (.nil _)
  · exact .cons (step 7 (by decide)) (.nil _)
  · exact .nil _

private def Pairs (s t : State Unit) : Prop :=
  ∃ i, 1 ≤ i ∧ i ≤ 9 ∧ s = sourceState i ∧ t = ssaState (pairedIndex i)

theorem aligned (prep : Prepared)
    (compiled : lift_program beamProgram = ok (.Ok (core prep.plan.ctx.atoms.names)))
    (raw : SourceProgram) (names : LiftSourceNames.ModuleNames)
    (rows : SourceRows raw) :
    EntryAlignment (core prep.plan.ctx.atoms.names) runtime (folded raw names) (target prep.plan.ctx.atoms.names)
      (LiftRename.state (LiftRename.forward names) (sourceState 0)) (ssaState 0) := by
  rw [initial_rename]
  let atoms := prep.plan.ctx.atoms.names
  have fetched := folded_rows rows names
  obtain ⟨sourceNext, sourceEnd⟩ := source_steps fetched
  have targetNext := target_steps atoms
  refine ⟨sourceState 1, ssaState 2, 1, 2, [], [],
    .cons (sourceNext 0 (by decide)) (.nil _), rfl,
    .cons (targetNext 0 (by decide)) (.cons (targetNext 1 (by decide)) (.nil _)), rfl,
    ⟨CoupledCoverage.ofContinuingSites Pairs ⟨1, by decide, by decide, rfl, rfl⟩ ?_ ?_ ?_ ?_⟩⟩
  · intro s _ _ _ _ _ _ _ _ _ reached _ callAt
    obtain ⟨i, _, hi, rfl⟩ := reachable_index (fun i h => ⟨[], sourceNext i h⟩) ⟨_, _, sourceEnd⟩
      (i := 1) (by decide) reached
    interval_cases i <;> rw [fetched _ (by decide)] at callAt <;> cases callAt
  · rintro _ _ ⟨i, afterLabel, within, rfl, rfl⟩
    exact paired_agree prep compiled fetched i afterLabel within
  · rintro _ _ s' events _ _ ⟨i, afterLabel, within, rfl, rfl⟩ carries
    have continues : i < 9 := by
      by_contra! endReached
      obtain rfl : i = 9 := by omega
      rw [sourceEnd] at carries
      cases carries
    obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic carries (sourceNext i continues)
    exact ⟨width i, [], _, paired_site prep compiled fetched i afterLabel continues,
      target_segment atoms i afterLabel continues, fun _ => ⟨i + 1, by omega, by omega, rfl, rfl⟩⟩
  · rintro _ _ _ _ ⟨i, _, within, rfl, rfl⟩ stopped
    have terminal : i = 9 := by
      by_contra differs
      exact stopped _ _ (sourceNext i (by omega))
    subst i
    rw [sourceEnd]
    exact .done (.refl _) rfl (target_finished atoms) rfl

theorem planned_rows (prep : Prepared)
    (callerRun : lift_planned prep.plan 0#usize = ok (.Ok (caller, vec [])))
    (calleeRun : lift_planned prep.plan 1#usize = ok (.Ok (callee, vec []))) :
    ∀ (i : Usize) f localLits,
      functions.val[i.val]? = some f → pools.val[i.val]? = some localLits →
      lift_planned prep.plan i = ok (.Ok (f, localLits)) := by
  intro i f lits row pool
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
  interval_cases i <;> simp [LiftAssembly.poolPrefix, pools, LiftOptimizedEcho.Fixture.TailCall.pools, vec]

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTail
