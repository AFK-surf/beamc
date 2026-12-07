import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailCompile
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailStages
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailNative
import BeamcProofs.Sim.BeamToSsa.LiftContinuationTransfer
import BeamcProofs.Sim.BeamToSsa.LiftDirectCallSites
import BeamcProofs.Sim.BeamToSsa.LiftReachableFrames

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
private def exported : ExportedCall := ⟨31, 32, [value]⟩
private def target (atoms : alloc.vec.Vec String) : LiftSsaExt.Program := .reference (before atoms)

private def initialRegs (x : FullVal) : RegFile := fun i => [x][i]?
private def savedRegs : RegFile := (initialRegs value).write 1024 value
private def beamArgRegs : RegFile := savedRegs.write 0 argument
private def ssaArgRegs : RegFile := ((initialRegs value).write 2 value).write 4 argument

private def callerBeamFrame (site : CallerSite) : Frame :=
  ⟨⟨31, site.index.val⟩,
    match site with
    | .allocate | .save => initialRegs value
    | .argument => savedRegs
    | .call => beamArgRegs
    | .combine => beamArgRegs.write 0 argument
    | .deallocate | .returning => (beamArgRegs.write 0 argument).write 0 result,
    [], none⟩

private def CallerSite.offset : CallerSite → Nat
  | .allocate | .save | .argument => 0
  | .call => 1
  | .combine => 2
  | .deallocate | .returning => 3

private def callerSsaFrame (site : CallerSite) : Frame :=
  ⟨⟨31, 2 + CallerSite.offset site⟩,
    match site with
    | .allocate | .save | .argument => (initialRegs value).write 2 value
    | .call => ssaArgRegs
    | .combine => ssaArgRegs.write 5 argument
    | .deallocate | .returning => (ssaArgRegs.write 5 argument).write 6 result,
    [], none⟩

private def beamResume : Continuation := ⟨{ callerBeamFrame .call with point := ⟨31, 7⟩ }, 0, none⟩

private def ssaResume : Continuation := ⟨{ callerSsaFrame .call with point := ⟨31, 4⟩ }, 0, some [5]⟩

private def beamBody (site : CallerSite) : State Unit :=
  ⟨callerBeamFrame site, [], if site.index.val < 7 then process else { process with reds := 9 }⟩

private def sourceState : Nat → State Unit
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

private def ssaState : Nat → State Unit :=
  pathState false runtime process value

private def sourceRow : Nat → FullBeam.Instr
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

private def SourceRows (source : SourceProgram) : Prop :=
  ∀ i ≤ 9, source.fetch (sourceState i).frame.point = some (.reference (sourceRow i))

private theorem source_steps {source : SourceProgram} (rows : SourceRows source) :
    (∀ i < 9, sourceStep runtime source (sourceState i) = .next [] (sourceState (i + 1))) ∧
    sourceStep runtime source (sourceState 9) = .done [.evReturn result] (.returned result) := by
  constructor
  · intro i inside
    interval_cases i <;>
      rw [source_fetch_reference runtime source _ (rows _ (by decide))] <;> with_unfolding_all rfl
  · rw [source_fetch_reference runtime source _ (rows _ (by decide))]
    with_unfolding_all rfl

private theorem target_steps (atoms : alloc.vec.Vec String) :
    ∀ i < 8, LiftSsaExt.step runtime (target atoms) (ssaState i) = .next [] (ssaState (i + 1)) := by
  intro i inside
  simp only [target, LiftSsaExt.step_reference, ssaState, value]
  rw [(LiftOptimizedNonTailStages.before_steps atoms runtime process 42).1 i inside]
  interval_cases i <;> with_unfolding_all rfl

private theorem target_finished (atoms : alloc.vec.Vec String) :
    LiftSsaExt.step runtime (target atoms) (ssaState 8) = .done [.evReturn result] (.returned result) :=
  (LiftSsaExt.step_reference _ _ _).trans (LiftOptimizedNonTailStages.before_steps atoms runtime process 42).2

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
        some (.reference (sourceRow i)) := by
    rw [LiftSourceNames.canonical_fetch, rows i inside]
    interval_cases i <;> rfl
  refine (LiftIndirect.folded_fetch (selected := fun _ => false) canonical).trans ?_
  interval_cases i <;> rfl

private theorem initial_rename (names : LiftSourceNames.ModuleNames) :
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
  interval_cases i <;> constructor
  all_goals first
    | (solve | simp [sourceRow, LiftRename.sourceOperands, LiftRename.referenceOperands])
    | trivial
    | exact ⟨.move, rfl, fun _ _ => LiftRename.PrimCompatible.move _ _ _ _ _⟩
    | exact ⟨.add, rfl, fun _ read => by
        have equal : some [value, argument] = _ := read
        obtain rfl := Option.some.inj equal.symm
        rfl⟩

private def context : Frontend.Context :=
  (Frontend.moduleContext link beamModule []).get (by with_unfolding_all rfl)

private def visited : alloc.vec.Vec U32 := vec [0#u32, ssa.verify.NONE, 1#u32]

private theorem reachable_body (isCaller : Bool) : LiftReachability.Reachable (rawRows isCaller) 2 :=
  .edge .entry ⟨echoRawEntry, vec [2#u32], 2#u32, rfl, echoEntrySuccessors, by simp [vec], rfl⟩

private theorem visited_rows (isCaller : Bool) (i : Nat) :
    BeamcProofs.Ssa.marked visited.val i ↔ LiftReachability.Reachable (rawRows isCaller) i := by
  have bounds : ∀ i, LiftReachability.Reachable (rawRows isCaller) i ↔ i = 0 ∨ i = 2 := by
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
        · change some (original isCaller) = some row at found
          obtain rfl := Option.some.inj found.symm
          rw [body_successors] at computed
          obtain rfl := Result.ok_injective computed.symm
          change id ∈ [] at member
          cases member
    · rintro (rfl | rfl)
      · exact .entry
      · exact reachable_body isCaller
  rw [bounds]
  rcases i with _ | _ | _ | i
  · change 0#u32 ≠ ssa.verify.NONE ↔ _
    with_unfolding_all decide
  · change ssa.verify.NONE ≠ ssa.verify.NONE ↔ _
    simp
  · change 1#u32 ≠ ssa.verify.NONE ↔ _
    with_unfolding_all decide
  · simp [BeamcProofs.Ssa.marked, BeamcProofs.Ssa.slot, visited, vec]

private theorem caller_registers (prep : Prepared) (site : CallerSite) :
    LiftFrame.RegistersAgree (site.cursor (input prep)) caller.blocks.val[0].params.val
      (callerBeamFrame site).regs (callerSsaFrame site).regs := by
  cases site
  all_goals
    constructor
    · intro i inside id bound
      change i < 3 at inside
      interval_cases i <;> cases bound
      with_unfolding_all rfl
    · intro i inside id bound
      change i < 1 at inside
      obtain rfl : i = 0 := by omega
      first | (solve | cases bound) | (cases bound; with_unfolding_all rfl)

private noncomputable def caller_placement (prep : Prepared) (site : CallerSite) :
    FramePlacement (core prep.plan.ctx.atoms.names) (callerBeamFrame site) (callerSsaFrame site) := by
  let lifted := Classical.choose (caller_sites prep)
  have ⟨same, blocks, emits⟩ := Classical.choose_spec (caller_sites prep)
  exact {
    fn := caller
    lifted := lifted
    context := context
    block := 1#usize
    bytecode := site.index
    state := site.cursor (input prep)
    base := 0
    offset := CallerSite.offset site
    current := 2#u32
    dense := 1#u32
    original := original true
    prefixRow := site.prefixRow
    row := caller.blocks.val[1]
    entry := caller.blocks.val[0]
    visited := visited
    sameModule := by rw [same]; rfl
    sourcePc := by cases site <;> with_unfolding_all rfl
    emission := emits site
    active := by cases site <;> rfl
    prefixAt := by cases site <;> rfl
    originalAt := by rw [blocks]; rfl
    reachable := by rw [blocks]; exact reachable_body true
    visitedWidth := by rw [blocks]; rfl
    visitedRows := by rw [blocks]; exact visited_rows true
    rank := by with_unfolding_all rfl
    sourceMod := by cases site <;> rfl
    functionMod := by with_unfolding_all rfl
    linked := by with_unfolding_all rfl
    rowAt := rfl
    entryAt := rfl
    instructionPrefix := by cases site <;> first | exact List.nil_prefix | exact ⟨_, rfl⟩
    widthLower := by decide
    widthUpper := by decide
    offsetEq := by cases site <;> rfl
    targetPc := by cases site <;> with_unfolding_all rfl
    registers := caller_registers prep site
    registerWidth := by cases site <;> exact ⟨rfl, by change 4 ≤ U32.max; scalar_tac⟩
    handlers := by cases site <;> exact ⟨.nil, rfl, rfl⟩ }

private noncomputable def callee_placement (prep : Prepared) :
    FramePlacement (core prep.plan.ctx.atoms.names) (sourceState 6).frame (ssaState 6).frame := by
  let lifted := Classical.choose (callee_site prep)
  have ⟨same, blocks, emits⟩ := Classical.choose_spec (callee_site prep)
  exact {
    fn := callee
    lifted := lifted
    context := context
    block := 1#usize
    bytecode := 13#usize
    state := calleeCursor (input prep)
    base := 6
    offset := 0
    current := 2#u32
    dense := 1#u32
    original := original false
    prefixRow := echoRawBefore
    row := callee.blocks.val[1]
    entry := callee.blocks.val[0]
    visited := visited
    sameModule := by rw [same]; rfl
    sourcePc := by with_unfolding_all rfl
    emission := emits
    active := rfl
    prefixAt := rfl
    originalAt := by rw [blocks]; rfl
    reachable := by rw [blocks]; exact reachable_body false
    visitedWidth := by rw [blocks]; rfl
    visitedRows := by rw [blocks]; exact visited_rows false
    rank := by with_unfolding_all rfl
    sourceMod := rfl
    functionMod := by with_unfolding_all rfl
    linked := by with_unfolding_all rfl
    rowAt := rfl
    entryAt := rfl
    instructionPrefix := List.nil_prefix
    widthLower := by decide
    widthUpper := by decide
    offsetEq := rfl
    targetPc := by with_unfolding_all rfl
    registers := by
      constructor
      · intro i inside id bound
        change i < 3 at inside
        change ([some 1#u32, none, none] : List (Option U32))[i]? = some (some id) at bound
        interval_cases i <;> cases bound
        with_unfolding_all rfl
      · intro i inside
        change i < 0 at inside
        omega
    registerWidth := ⟨rfl, by change 3 ≤ U32.max; scalar_tac⟩
    handlers := ⟨.nil, rfl, rfl⟩ }

private theorem callee_label (prep : Prepared) :
    PendingBlockLabel (core prep.plan.ctx.atoms.names) (sourceState 5).frame (ssaState 6).frame := by
  refine ⟨callee_placement prep, 12#usize, beamModule.code.val[12], rfl, rfl, rfl, ?_, rfl⟩
  change (Classical.choose (callee_site prep)).input.m.code.val[12]? = _
  rw [(Classical.choose_spec (callee_site prep)).1]
  rfl

private theorem caller_bytecode (prep : Prepared) (site : CallerSite) :
    (caller_placement prep site).lifted.input.m = beamModule :=
  congrArg (fun l => l.m) (Classical.choose_spec (caller_sites prep)).1

/-- The production CALL at the caller's live cursor. Its checks concern the
compiler state, the bytecode, and the emitted row. -/
private noncomputable def call_cursor (prep : Prepared)
    (compiled : lift_program beamProgram = ok (.Ok (core prep.plan.ctx.atoms.names)))
    {source : SourceProgram} (rows : SourceRows source) :
    DirectCallCursor beamProgram source (target prep.plan.ctx.atoms.names) (s := sourceState 4) (t := ssaState 3)
      (caller_placement prep .call) where
  external := external
  compiled := compiled
  projected := LiftSsaExt.program_reference (before_projected _)
  uniqueFunctionIds := by change [0, 1].Nodup; decide
  fits := by
    change (Classical.choose (caller_sites prep)).emitted.blocks.val.length < _
    rw [(Classical.choose_spec (caller_sites prep)).2.1]
    with_unfolding_all decide
  labels := by
    intro _ _ f _ row
    rcases List.mem_cons.mp (List.mem_of_getElem? row) with rfl | member
    · rfl
    · rw [List.mem_singleton.mp member]
      rfl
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
  within := by change CallerSite.call.index < 10#usize; decide
  noHandler := rfl
  uncaught := rfl
  xBank := ⟨by change 0 < 3; decide, by change 1 ≤ 3; decide⟩
  names := by
    refine ⟨?_, by change 4 < 2 ^ 32; decide⟩
    intro i id bound
    change ([some 3#u32, none, none, some 1#u32] : List (Option U32))[i]? = some (some id) at bound
    have inside := (List.getElem?_eq_some_iff.mp bound).1
    change i < 4 at inside
    change id.val < 4
    interval_cases i <;> cases bound <;> decide
  retained := by
    refine retained_call_row (ins := call) (arity := 1#u64) (label := 4#u32) (id := 1#u32)
      (args := vec [3#u32]) (dsts := vec [4#u32]) (dst := 4#u32)
      (by rw [caller_bytecode]; rfl) rfl rfl (by decide) rfl rfl rfl (by change 4 < 2 ^ 32; decide) ?_ rfl rfl rfl ?_ ?_
    · change (Classical.choose (caller_sites prep)).input.mc.label_func.val[4]? = _
      rw [(Classical.choose_spec (caller_sites prep)).1]
      change prep.context.label_func.val[4]? = _
      rw [prep.labelFuncs]
      with_unfolding_all rfl
    · intro i arg atArg
      have inside := (List.getElem?_eq_some_iff.mp atArg).1
      change i < 1 at inside
      obtain rfl : i = 0 := by omega
      cases atArg
      rfl
    · exact ⟨[.Add 5#u32 1#u32 4#u32 none], rfl⟩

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
  obtain ⟨beam, ssa⟩ := call.steps runtime source _ _ _ sourceAt targetAt sourceRead targetRead (by simp [placed.plain])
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
    change site.index < 10#usize
    cases site <;> decide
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
  · exact .placed (caller_placement prep .argument) (.literalMove (value := argument)
      (sourceDst := 0) (targetDst := 4) (rows 3 (by decide)) (by with_unfolding_all rfl)
      ⟨caller_placement prep .call⟩)
  · obtain ⟨call, placed, sourceEntry, targetEntry⟩ := placed_call prep compiled rows
    refine placed.continuing (caller_placement prep .call) ?_
    rw [sourceEntry]
    exact targetEntry ▸ callee_entry prep
  · exact .blockLabel (callee_label prep) (rows 5 (by decide))
  · exact .placed (callee_placement prep) (.returning (id := 1#u32) (value := argument)
      rfl (by decide : 0 < 3) (rows 6 (by decide)) (by with_unfolding_all rfl) rfl (by decide))
  · exact .placed (caller_placement prep .combine) (.arithmetic .Add
      (src := [.reg 1024, .reg 0]) (operands := [.param 3, .param 6])
      (sourceDst := 0) (targetDst := 6) (lhs := 42) (rhs := 27)
      (rows 7 (by decide)) (by with_unfolding_all rfl) rfl rfl ⟨caller_placement prep .deallocate⟩)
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
