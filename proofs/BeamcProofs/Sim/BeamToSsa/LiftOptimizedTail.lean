import BeamcProofs.Sim.BeamToSsa.LiftOptimizedTailStage
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedTailNative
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

private def link : Frontend.Linkage := ⟨atoms, fun _ _ _ => false⟩
private def runtime : Runtime Unit where
  atoms := ⟨25, 34⟩
  tryClauseAtom := 0
  exceptionExitAtom := 0
  infinityAtom := 0
  timeoutValueAtom := 0
  allAtom := 0
  invokeBif := fun w _ => (.returned .nil, w)
  send := fun w _ _ m => (.returned m, w)
  wait := fun w _ _ => (.blocked, w)

private def process : Process Unit := ⟨⟨0, 0, 1, 0⟩, 10, #[], {}, ()⟩
private def value := LiftOptimizedTailNative.value
private def call : ExportedCall := ⟨31, 32, [value]⟩
private def target (names : alloc.vec.Vec String) : LiftSsaExt.Program := .reference (before names)

private def sourceState : Nat → State Unit
  | 0 => State.initial ⟨31, 2⟩ process [value]
  | 1 => State.initial ⟨31, 3⟩ process [value]
  | 2 => State.initial ⟨31, 6⟩ { process with reds := 9 } [value]
  | _ => State.initial ⟨31, 7⟩ { process with reds := 9 } [value]

private def sourceRow : Nat → SourceInstruction
  | 0 => .reference (.jump 3)
  | 1 => .reference (.callLocal 6 [.reg 0] .tail)
  | 2 => .reference (.jump 7)
  | _ => .reference (.ret (.reg 0))

private def SourceRows (source : SourceProgram) : Prop :=
  ∀ i ≤ 3, source.fetch (sourceState i).frame.point = some (sourceRow i)

private theorem source_steps {source : SourceProgram} (rows : SourceRows source) :
    (∀ i < 3, sourceStep runtime source (sourceState i) = .next [] (sourceState (i + 1))) ∧
      sourceStep runtime source (sourceState 3) = .done [.evReturn value] (.returned value) := by
  constructor
  · intro i inside
    interval_cases i <;>
      rw [source_fetch_reference runtime source _ (rows _ (by decide))] <;> with_unfolding_all rfl
  · rw [source_fetch_reference runtime source _ (rows _ (by decide))]
    with_unfolding_all rfl

private theorem raw_projection (prep : Prepared) :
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

private def folded (raw : SourceProgram) (names : LiftSourceNames.ModuleNames) :=
  LiftIndirect.foldClosureTails (fun _ => false) (LiftSourceNames.canonicalModules names raw)

private theorem folded_rows {raw : SourceProgram} (rows : SourceRows raw)
    (names : LiftSourceNames.ModuleNames) : SourceRows (folded raw names) := by
  intro i inside
  have canonical :
      (LiftSourceNames.canonicalModules names raw).fetch (sourceState i).frame.point =
        some (sourceRow i) := by
    rw [LiftSourceNames.canonical_fetch, rows i inside]
    interval_cases i <;> rfl
  refine (LiftIndirect.folded_fetch (selected := fun _ => false) canonical).trans ?_
  interval_cases i <;> rfl

private theorem renamed_start (names : LiftSourceNames.ModuleNames) :
    LiftRename.state (LiftRename.forward names) (sourceState 0) = sourceState 0 := by
  have regs : LiftRename.regs (LiftRename.forward names) (sourceState 0).frame.regs =
      (sourceState 0).frame.regs := by
    funext i
    cases i <;> rfl
  change { sourceState 0 with frame := { (sourceState 0).frame with
    regs := LiftRename.regs (LiftRename.forward names) (sourceState 0).frame.regs } } = _
  rw [regs]

private theorem source_covered {raw : SourceProgram} (rows : SourceRows raw)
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
    handlers := ⟨.nil, rfl, rfl⟩ },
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

private theorem aligned (prep : Prepared) (raw : SourceProgram) (names : LiftSourceNames.ModuleNames)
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
  · intro s _ _ _ _ _ _ _ _ _ reached _ atCall
    obtain ⟨i, _, hi, rfl⟩ := reachable_index (fun i h => ⟨[], sourceNext i h⟩) ⟨_, _, sourceEnd⟩
      (i := 1) (by decide) reached
    interval_cases i <;> rw [fetched _ (by decide)] at atCall <;> cases atCall
  · rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨.inl ⟨caller⟩, .nil, by with_unfolding_all rfl⟩
    · exact ⟨.inr (.inr pending), .nil, by with_unfolding_all rfl⟩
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

private theorem planned_rows (prep : Prepared)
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

private theorem sequential (prep : Prepared)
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

/-- A real CALL_ONLY transfers control to the other compiled function.
The actual merge and unreachable-block cleanup precede selection of one
decoded x86 routine with a tail jump and the original return address. -/
theorem production_tail_call_returns :
    ∃ (prep : Prepared) (raw : SourceProgram) (names : LiftSourceNames.ModuleNames),
      lift_program beamProgram = ok (.Ok (core prep.plan.ctx.atoms.names)) ∧
      lift_planned prep.plan 0#usize = ok (.Ok (caller, vec [])) ∧
      lift_planned prep.plan 1#usize = ok (.Ok (callee, vec [])) ∧
      lift_finish prep.plan functions pools = ok (.Ok (core prep.plan.ctx.atoms.names)) ∧
      LiftSourceNames.projectModules link prep.plan (fun _ => []) = some (raw, names) ∧
      raw.fetch ⟨31, 3⟩ = some (.reference (.callLocal 6 [.reg 0] .tail)) ∧
      LiftSsaExt.program (core prep.plan.ctx.atoms.names) external = some (target prep.plan.ctx.atoms.names) ∧
      opt.rewrite.merge_blocks callee = ok (1#u32, mergedCallee) ∧
      opt.rewrite.remove_unreachable mergedCallee = ok compactedCallee ∧
      compacted prep.plan.ctx.atoms.names ≠ before prep.plan.ctx.atoms.names ∧
      ProductionPipeline (fun _ => True) (before prep.plan.ctx.atoms.names) (compacted prep.plan.ctx.atoms.names) ∧
      ∃ selected : EndToEnd.TraceSelection (x86LTS LiftOptimizedTailNative.bytes) LiftOptimizedTailNative.abi runtime
          (x86RedsBackend LiftOptimizedTailNative.bytes) LiftOptimizedTailNative.costs
          (SsaToMach.FullTrace.step runtime (compacted prep.plan.ctx.atoms.names) LiftOptimizedTailNative.layout),
        let native := LiftOptimizedTailNative.state 0
        selected.represents (start process value) native ∧
        EndToEnd.SelectedTrace selected.group selected.stops native [.evReturn value] ∧
        (∃ fuel, (TracedStep.run (sourceStep runtime raw) fuel (sourceState 0)).1 = [.evReturn value]) ∧
        LiftRename.RenamedObservableRefines names (EndToEnd.SelectedTrace selected.group selected.stops native)
          (fun trace => ∃ fuel, (TracedStep.run (sourceStep runtime raw) fuel (sourceState 0)).1 = trace) ∧
        ∀ events, NativeCuts selected native events →
          ∃ states rawEvents, InfiniteRun (sourceStep runtime raw) (sourceState 0) states rawEvents ∧
            ∀ visible, VisiblePrefix events visible ↔ ∃ original, VisiblePrefix rawEvents original ∧
              LiftRename.trace (LiftRename.forward names) original = visible := by
  obtain ⟨prep, callerRun, calleeRun, finished⟩ := compiles
  obtain ⟨raw, names, projected, _, rows⟩ := raw_projection prep
  let atomNames := prep.plan.ctx.atoms.names
  have seq := sequential prep callerRun calleeRun finished
  have projectedSSA : LiftSsaExt.program (core atomNames) external = some (target atomNames) :=
    LiftSsaExt.program_reference (before_projected atomNames)
  have stages := pipeline atomNames
  refine ⟨prep, raw, names, seq, callerRun, calleeRun, finished, projected, rows 1 (by decide), projectedSSA,
    merge_callee, compact_callee, optimized_differs atomNames, stages, ?_⟩
  obtain ⟨next, done⟩ := compacted_steps atomNames runtime process value
  have quiet i (inside : i < 4) :
      FullSsa.step runtime (compacted atomNames) (pathState runtime process value i) =
        .next [] (pathState runtime process value (i + 1)) := by
    rw [next i inside]
    interval_cases i <;> with_unfolding_all rfl
  let selected := LiftOptimizedTailNative.selection runtime _ _ quiet done
  obtain ⟨initial, returns⟩ :=
    LiftOptimizedTailNative.selection_returns runtime _ _ quiet done
  have fits : prep.plan.literals.val.length < 2 ^ 32 := by rw [prep.noLiterals]; decide
  have linked : (before atomNames).RuntimeLinked runtime := by
    right
    change atomNames.val[25]? = some "erlang" ∧ atomNames.val[34]? = some "load_nif"
    rw [show atomNames.val = atoms from prep.atomNames]
    exact ⟨rfl, rfl⟩
  have compatible : LiftRename.EncodingCompatible (LiftRename.forward names) runtime id :=
    LiftRename.RuntimeCompatible.of_constant_waiting _ _ (fun _ _ => rfl) (fun _ _ _ => rfl)
  have validCall : call.ValidFor (before atomNames) := by
    intro arg member
    obtain rfl := List.mem_singleton.mp member
    exact .int _
  have called : call.entry (before atomNames) = some ⟨31, 0⟩ := by with_unfolding_all rfl
  have after : call.entry (compacted atomNames) = some ⟨31, 0⟩ := by with_unfolding_all rfl
  obtain ⟨_, _, finite, infinite⟩ := production_optimized_native_refines_raw
    (call := call) (foldSites := fun _ => false) (process := process)
    prep.ready fits seq finished (planned_rows prep callerRun calleeRun) projectedSSA projected stages
    trivial linked validCall called after selected initial (LiftVertical.reference_representable _)
    (aligned prep raw names rows) compatible (source_covered rows names)
  refine ⟨selected, initial, returns, ⟨4, ?_⟩, finite, infinite⟩
  obtain ⟨sourceNext, sourceEnd⟩ := source_steps rows
  simp only [TracedStep.run, sourceNext 0 (by decide), sourceNext 1 (by decide),
    sourceNext 2 (by decide), sourceEnd, List.nil_append]

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedTail
