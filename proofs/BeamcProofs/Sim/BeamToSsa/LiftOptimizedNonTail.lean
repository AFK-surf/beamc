import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailSites
import BeamcProofs.Sim.BeamToSsa.LiftPreparedLabels
import BeamcProofs.Sim.BeamToSsa.LiftContinuationTransfer


namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTail

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcCore.Lift.ssa.program
open BeamcProofs.Opt.Extracted BeamcProofs.Opt.FullPassSound
open ProgramSimulation (Reachable)
open LiftGuard LiftMixed LiftOptimized LiftReverse LiftReachableFrames
open LiftOptimizedEcho.Fixture (vec echoRawBefore echoRawEntry echoEntrySuccessors)
open LiftOptimizedEcho.Fixture.NonTailSum
open LiftOptimizedNonTailNative (value argument result)
open LiftOptimizedNonTailStages (external before before_projected compacted optimized_differs pathState)
open LiftOptimizedEcho.Fixture.TailCall (mergedCallee compactedCallee merge_callee compact_callee)

/-- The production CALL at the caller's live cursor. Its checks concern the
compiler state, the bytecode, and the emitted row. -/
private noncomputable def call_cursor (prep : Prepared)
    (compiled : lift_program beamProgram = ok (.Ok (core prep.plan.ctx.atoms.names)))
    {source : SourceProgram} (rows : SourceRows source) :
    DirectCallCursor source (target prep.plan.ctx.atoms.names) (s := sourceState 4) (t := ssaState 3)
      (caller_placement prep .call) where
  external := external
  boxed := .of_program compiled
  projected := LiftSsaExt.program_reference (before_projected _)
  uniqueFunctionIds := by change [0, 1].Nodup; decide
  fits := by
    change (rawRows true).val.length < _
    with_unfolding_all decide
  labels := by
    have labelled := LiftReachableFrames.LocalLabels.of_program compiled prep.ready (by change [0, 1].Nodup; decide)
      (k := 0) (mc := prep.context) (by rw [prep.contextAt]; rfl) (by decide)
    change LiftReachableFrames.LocalLabels _ (input prep).mc.label_func.val caller.mod_atom.val
    rw [checkedInput, show caller.mod_atom.val = prep.context.mod_atom.val by
      rw [prep.moduleName]; rfl]
    exact labelled
  ins := call
  arity := 1#u64
  label := 4#u32
  operation := .callLocal 12 [.reg 0] (.keep 0)
  bytecode := by rw [caller_bytecode]; rfl
  opcode := rfl
  shape := rfl
  decoded := by with_unfolding_all rfl
  sourceAt := rows 4 (by decide)
  resumePc := by with_unfolding_all rfl
  stop := 10#usize
  stopAt := rfl
  within := caller_within .call
  uncaught := rfl
  xBank := ⟨by change 0 < 3; decide, by change 1 ≤ 3; decide⟩
  valuesFit := by change 4 + 1 < 2 ^ 32; decide
  landing := fun _ _ _ _ _ _ _ active => nomatch active

/-- The generic call construction reaches the exact callee entry states. -/
private theorem placed_call (prep : Prepared)
    (compiled : lift_program beamProgram = ok (.Ok (core prep.plan.ctx.atoms.names)))
    {source : SourceProgram} (rows : SourceRows source) :
    ∃ call, PlacedDirectCall (core prep.plan.ctx.atoms.names) source (target prep.plan.ctx.atoms.names)
        (sourceState 4) (ssaState 3) call ∧
      call.sourceState runtime (sourceState 4) = sourceState 5 ∧
      call.targetState runtime (ssaState 3) = ssaState 4 := by
  have left := (source_steps rows).1 4 (by decide)
  have right := target_steps prep.plan.ctx.atoms.names 3 (by decide)
  obtain ⟨call, _, _, _, _, placed⟩ := (call_cursor prep compiled rows).placed left
  obtain ⟨_, _, sourceAt, targetAt, sourceRead, targetRead⟩ := placed.rows
  obtain ⟨beam, ssa⟩ := call.steps runtime source _ _ _ sourceAt targetAt sourceRead targetRead (fun _ => placed.clear)
  exact ⟨call, placed, (TracedStep.next_deterministic beam left).2, (TracedStep.next_deterministic ssa right).2⟩

/-- The suspended frames point at the post-call addition. Any returned value
replaces X0, and the saved Y0 still agrees with the caller's SSA argument. -/
private theorem saved_frame (prep : Prepared)
    (compiled : lift_program beamProgram = ok (.Ok (core prep.plan.ctx.atoms.names)))
    {source : SourceProgram} (rows : SourceRows source) :
    SavedFramesAgree (core prep.plan.ctx.atoms.names) (target prep.plan.ctx.atoms.names) beamResume ssaResume := by
  obtain ⟨call, placed, _, entered⟩ := placed_call prep compiled rows
  have stack : call.saved (ssaState 3) :: [] = [ssaResume] := congrArg State.stack entered
  exact (List.cons.inj stack).1 ▸ placed.saved

private theorem optimized_callee_return (prep : Prepared)
    (compiled : lift_program beamProgram = ok (.Ok (core prep.plan.ctx.atoms.names)))
    {source : SourceProgram} (rows : SourceRows source) :
    FullSsa.step runtime (compacted prep.plan.ctx.atoms.names) (pathState true runtime process value 5) =
      .next [] (pathState true runtime process value 6) := by
  let atoms := prep.plan.ctx.atoms.names
  let optimized := LiftSsaExt.Program.reference (compacted atoms)
  let stopped := pathState true runtime process value 5
  obtain ⟨mergedStack, compactedStack⟩ := LiftOptimizedNonTailStages.saved_call_relocations atoms runtime process value
  obtain ⟨call, placed, _, _⟩ := placed_call prep compiled rows
  have guard := placed.guarded ((source_steps rows).1 4 (by decide)) (target_steps atoms 3 (by decide))
  obtain ⟨_, _, _, pushed, frames⟩ := guard.site.match_step ⟨.nil, rfl⟩ guard.sourceStep
  rw [guard.destination frames] at pushed
  have paired : ContinuationStates (SavedFramesAgree (core atoms) (target atoms)) (target atoms) optimized
      [LiftOptimizedNonTailStages.relocation false, LiftOptimizedNonTailStages.relocation true]
      (sourceState 6) stopped :=
    ⟨SavedFramesAcross.relocate_stack (SavedFramesAcross.relocate_stack pushed.saved mergedStack) compactedStack, rfl⟩
  have site : ContinuationSite (core atoms) (SavedFramesAgree (core atoms) (target atoms)) (target atoms) optimized
      [LiftOptimizedNonTailStages.relocation false, LiftOptimizedNonTailStages.relocation true]
      runtime source (sourceState 6) stopped (.returning argument) :=
    .returning (fun h => h) (rows 6 (by decide)) (operand := .param 1)
      (by with_unfolding_all rfl) rfl rfl (by decide)
  obtain ⟨next, _, run, _, _, _, caller, rest, dst, _, _, stack, slot, resumed, _⟩ :=
    site.match_step paired ((source_steps rows).1 6 (by decide))
  change [ssaResume] = caller :: rest at stack
  obtain ⟨rfl, rfl⟩ := List.cons.inj stack
  have sameSlot : 5 = dst := List.singleton_inj.mp slot
  subst dst
  have identified : next = pathState true runtime process value 6 := by
    rw [resumed, LiftSsaExt.Program.returnCaller_reference]
    rfl
  exact (LiftSsaExt.step_reference _ _ _).symm.trans (identified ▸ run)

private theorem optimized_steps (prep : Prepared)
    (compiled : lift_program beamProgram = ok (.Ok (core prep.plan.ctx.atoms.names)))
    {source : SourceProgram} (rows : SourceRows source) :
    ∀ i < 7, FullSsa.step runtime (compacted prep.plan.ctx.atoms.names) (pathState true runtime process value i) =
      .next [] (pathState true runtime process value (i + 1)) := by
  intro i inside
  by_cases returning : i = 5
  · subst i
    exact optimized_callee_return prep compiled rows
  simp only [value]
  rw [(LiftOptimizedNonTailStages.compacted_steps prep.plan.ctx.atoms.names runtime process 42).1 i inside]
  interval_cases i <;> with_unfolding_all rfl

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
      (dst := 5#u32) (lhs := 1#u32) (rhs := 4#u32) (args := vec [1#u32, 4#u32]) rfl rfl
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

private theorem aligned (prep : Prepared)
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

private theorem planned_rows (prep : Prepared)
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

private theorem sequential (prep : Prepared)
    (callerRun : lift_planned prep.plan 0#usize = ok (.Ok (caller, vec [])))
    (calleeRun : lift_planned prep.plan 1#usize = ok (.Ok (callee, vec [])))
    (finished : lift_finish prep.plan functions pools = ok (.Ok (core prep.plan.ctx.atoms.names))) :
    lift_program beamProgram = ok (.Ok (core prep.plan.ctx.atoms.names)) := by
  refine LiftParallel.sequential_at_prepared_base prep.ready finished ?_ (planned_rows prep callerRun calleeRun)
  intro i inside
  change i < 2 at inside
  interval_cases i <;> simp [LiftAssembly.poolPrefix, pools, LiftOptimizedEcho.Fixture.TailCall.pools, vec]

/-- The caller combines its saved 42 with the callee's returned 27. The
verified merge and compaction of the callee retain the non-tail return,
and the decoded native path returns the same sum. -/
theorem production_call_combines_results :
    ∃ (prep : Prepared) (raw : SourceProgram) (names : LiftSourceNames.ModuleNames),
      lift_program beamProgram = ok (.Ok (core prep.plan.ctx.atoms.names)) ∧
      lift_planned prep.plan 0#usize = ok (.Ok (caller, vec [])) ∧
      lift_planned prep.plan 1#usize = ok (.Ok (callee, vec [])) ∧
      lift_finish prep.plan functions pools = ok (.Ok (core prep.plan.ctx.atoms.names)) ∧
      LiftSourceNames.projectModules link prep.plan (fun _ => []) = some (raw, names) ∧
      raw.fetch ⟨31, 6⟩ = some (.reference (.callLocal 12 [.reg 0] (.keep 0))) ∧
      raw.fetch ⟨31, 7⟩ = some (.reference (.exec .add [.reg 1024, .reg 0] [0])) ∧
      (sourceState 7).frame.regs 0 = some argument ∧
      (sourceState 7).frame.regs 1024 = some value ∧
      LiftSsaExt.program (core prep.plan.ctx.atoms.names) external = some (target prep.plan.ctx.atoms.names) ∧
      opt.rewrite.merge_blocks callee = ok (1#u32, mergedCallee) ∧
      opt.rewrite.remove_unreachable mergedCallee = ok compactedCallee ∧
      compacted prep.plan.ctx.atoms.names ≠ before prep.plan.ctx.atoms.names ∧
      ProductionPipeline (fun _ => True) (before prep.plan.ctx.atoms.names) (compacted prep.plan.ctx.atoms.names) ∧
      ∃ selected : EndToEnd.TraceSelection (x86LTS LiftOptimizedNonTailNative.bytes)
          LiftOptimizedNonTailNative.abi runtime (x86RedsBackend LiftOptimizedNonTailNative.bytes)
          LiftOptimizedNonTailNative.costs
          (SsaToMach.FullTrace.step runtime (compacted prep.plan.ctx.atoms.names) LiftOptimizedTailNative.layout),
        let native := LiftOptimizedNonTailNative.state 0
        selected.represents (ssaState 0) native ∧
        EndToEnd.SelectedTrace selected.group selected.stops native [.evReturn result] ∧
        (∃ fuel, (TracedStep.run (sourceStep runtime raw) fuel (sourceState 0)).1 = [.evReturn result]) ∧
        LiftRename.RenamedObservableRefines names (EndToEnd.SelectedTrace selected.group selected.stops native)
          (fun trace => ∃ fuel, (TracedStep.run (sourceStep runtime raw) fuel (sourceState 0)).1 = trace) ∧
        ∀ events, NativeCuts selected native events →
          ∃ states rawEvents, InfiniteRun (sourceStep runtime raw) (sourceState 0) states rawEvents ∧
            ∀ visible, VisiblePrefix events visible ↔ ∃ original, VisiblePrefix rawEvents original ∧
              LiftRename.trace (LiftRename.forward names) original = visible := by
  obtain ⟨prep, callerRun, calleeRun, finished⟩ := compiles
  obtain ⟨raw, names, projected, _, rows⟩ := raw_projection prep
  let atoms := prep.plan.ctx.atoms.names
  have seq := sequential prep callerRun calleeRun finished
  have projectedSSA : LiftSsaExt.program (core atoms) external = some (target atoms) :=
    LiftSsaExt.program_reference (before_projected atoms)
  have stages := LiftOptimizedNonTailStages.pipeline atoms
  refine ⟨prep, raw, names, seq, callerRun, calleeRun, finished, projected, rows 4 (by decide), rows 7 (by decide),
    rfl, rfl, projectedSSA, merge_callee, compact_callee, optimized_differs atoms, stages, ?_⟩
  have done := (LiftOptimizedNonTailStages.compacted_steps atoms runtime process 42).2
  let selected := LiftOptimizedNonTailNative.selection runtime _ _ (optimized_steps prep seq rows) done
  obtain ⟨initial, returns⟩ := LiftOptimizedNonTailNative.selection_returns runtime _ _
    (optimized_steps prep seq rows) done
  have fits : prep.plan.literals.val.length < 2 ^ 32 := by rw [prep.noLiterals]; decide
  have runtimeLinked : (before atoms).RuntimeLinked runtime := by
    right
    change atoms.val[25]? = some "erlang" ∧ atoms.val[34]? = some "load_nif"
    rw [show atoms.val = LiftOptimizedEcho.Fixture.NonTailSum.atoms from prep.atomNames]
    exact ⟨rfl, rfl⟩
  have compatible : LiftRename.EncodingCompatible (LiftRename.forward names) runtime id :=
    LiftRename.RuntimeCompatible.of_constant_waiting _ _ (fun _ _ => rfl) (fun _ _ _ => rfl)
  have validCall : exported.ValidFor (before atoms) := by
    intro arg member
    obtain rfl := List.mem_singleton.mp member
    exact .int _
  have called : exported.entry (before atoms) = some ⟨31, 0⟩ := by with_unfolding_all rfl
  have after : exported.entry (compacted atoms) = some ⟨31, 0⟩ := by with_unfolding_all rfl
  obtain ⟨_, _, finite, infinite⟩ := production_optimized_native_refines_raw
    (call := exported) (foldSites := fun _ => false) (process := process)
    prep.ready fits seq finished (planned_rows prep callerRun calleeRun) projectedSSA projected stages
    trivial runtimeLinked validCall called after selected initial (LiftVertical.reference_representable _)
    (aligned prep seq raw names rows) compatible (source_covered rows names)
  refine ⟨selected, initial, returns, ⟨10, ?_⟩, finite, infinite⟩
  obtain ⟨sourceNext, sourceEnd⟩ := source_steps rows
  simp only [TracedStep.run, sourceNext 0 (by decide), sourceNext 1 (by decide), sourceNext 2 (by decide),
    sourceNext 3 (by decide), sourceNext 4 (by decide), sourceNext 5 (by decide), sourceNext 6 (by decide),
    sourceNext 7 (by decide), sourceNext 8 (by decide), sourceEnd, List.nil_append]

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTail
