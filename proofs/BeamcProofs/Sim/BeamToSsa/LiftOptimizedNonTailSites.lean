import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailFixture
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailCompile
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailStages
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailNative
import BeamcProofs.Sim.BeamToSsa.LiftFrameAdvance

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
open BeamcCore.Lift.ssa.lift (FnLift)

def link : Frontend.Linkage := ⟨atoms, fun _ _ _ => false⟩

def runtime : Runtime Unit where
  atoms := ⟨25, 34⟩
  tryClauseAtom := 0
  exceptionExitAtom := 0
  infinityAtom := 0
  timeoutValueAtom := 0
  allAtom := 0
  invokeBif := fun w _ => (.returned .nil, w)
  send := fun w _ _ m => (.returned m, w)
  wait := fun w _ _ => (.blocked, w)

def process : Process Unit := ⟨⟨0, 0, 1, 0⟩, 10, #[], {}, ()⟩
def exported : ExportedCall := ⟨31, 32, [value]⟩
def target (atoms : alloc.vec.Vec String) : LiftSsaExt.Program := .reference (before atoms)

def initialRegs (x : FullVal) : RegFile := fun i => [x][i]?
def savedRegs : RegFile := (initialRegs value).write 1024 value
def beamArgRegs : RegFile := savedRegs.write 0 argument
def ssaArgRegs : RegFile := ((initialRegs value).write 2 value).write 4 argument

def callerBeamFrame (site : CallerSite) : Frame :=
  ⟨⟨31, site.index.val⟩,
    match site with
    | .allocate | .save => initialRegs value
    | .argument => savedRegs
    | .call => beamArgRegs
    | .combine => beamArgRegs.write 0 argument
    | .deallocate | .returning => (beamArgRegs.write 0 argument).write 0 result,
    [], none⟩

def CallerSite.offset : CallerSite → Nat
  | .allocate | .save | .argument => 0
  | .call => 1
  | .combine => 2
  | .deallocate | .returning => 3

def callerSsaFrame (site : CallerSite) : Frame :=
  ⟨⟨31, 2 + CallerSite.offset site⟩,
    match site with
    | .allocate | .save | .argument => (initialRegs value).write 2 value
    | .call => ssaArgRegs
    | .combine => ssaArgRegs.write 5 argument
    | .deallocate | .returning => (ssaArgRegs.write 5 argument).write 6 result,
    [], none⟩

def beamResume : Continuation := ⟨{ callerBeamFrame .call with point := ⟨31, 7⟩ }, 0, none⟩

def ssaResume : Continuation := ⟨{ callerSsaFrame .call with point := ⟨31, 4⟩ }, 0, some [5]⟩

def beamBody (site : CallerSite) : State Unit :=
  ⟨callerBeamFrame site, [], if site.index.val < 7 then process else { process with reds := 9 }⟩

def sourceState : Nat → State Unit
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

def ssaState : Nat → State Unit :=
  pathState false runtime process value

def sourceRow : Nat → FullBeam.Instr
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

def SourceRows (source : SourceProgram) : Prop :=
  ∀ i ≤ 9, source.fetch (sourceState i).frame.point = some (.reference (sourceRow i))

theorem source_steps {source : SourceProgram} (rows : SourceRows source) :
    (∀ i < 9, sourceStep runtime source (sourceState i) = .next [] (sourceState (i + 1))) ∧
    sourceStep runtime source (sourceState 9) = .done [.evReturn result] (.returned result) := by
  constructor
  · intro i inside
    interval_cases i <;>
      rw [source_fetch_reference runtime source _ (rows _ (by decide))] <;> with_unfolding_all rfl
  · rw [source_fetch_reference runtime source _ (rows _ (by decide))]
    with_unfolding_all rfl

theorem target_steps (atoms : alloc.vec.Vec String) :
    ∀ i < 8, LiftSsaExt.step runtime (target atoms) (ssaState i) = .next [] (ssaState (i + 1)) := by
  intro i inside
  simp only [target, LiftSsaExt.step_reference, ssaState, value]
  rw [(LiftOptimizedNonTailStages.before_steps atoms runtime process 42).1 i inside]
  interval_cases i <;> with_unfolding_all rfl

theorem target_finished (atoms : alloc.vec.Vec String) :
    LiftSsaExt.step runtime (target atoms) (ssaState 8) = .done [.evReturn result] (.returned result) :=
  (LiftSsaExt.step_reference _ _ _).trans (LiftOptimizedNonTailStages.before_steps atoms runtime process 42).2

theorem raw_projection (prep : Prepared) :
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

def folded (raw : SourceProgram) (names : LiftSourceNames.ModuleNames) :=
  LiftIndirect.foldClosureTails (fun _ => false) (LiftSourceNames.canonicalModules names raw)

theorem folded_rows {raw : SourceProgram} (rows : SourceRows raw)
    (names : LiftSourceNames.ModuleNames) : SourceRows (folded raw names) := by
  intro i inside
  have canonical :
      (LiftSourceNames.canonicalModules names raw).fetch (sourceState i).frame.point =
        some (.reference (sourceRow i)) := by
    rw [LiftSourceNames.canonical_fetch, rows i inside]
    interval_cases i <;> rfl
  refine (LiftIndirect.folded_fetch (selected := fun _ => false) canonical).trans ?_
  interval_cases i <;> rfl

theorem initial_rename (names : LiftSourceNames.ModuleNames) :
    LiftRename.state (LiftRename.forward names) (sourceState 0) = sourceState 0 := by
  have regs : LiftRename.regs (LiftRename.forward names) (sourceState 0).frame.regs =
      (sourceState 0).frame.regs := by
    funext i
    cases i <;> rfl
  change { sourceState 0 with frame := { (sourceState 0).frame with
    regs := LiftRename.regs (LiftRename.forward names) (sourceState 0).frame.regs } } = _
  rw [regs]

theorem source_covered {raw : SourceProgram} (rows : SourceRows raw)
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

def context : Frontend.Context :=
  (Frontend.moduleContext link beamModule []).get (by with_unfolding_all rfl)

def visited : alloc.vec.Vec U32 := vec [0#u32, ssa.verify.NONE, 1#u32]

theorem reachable_body (isCaller : Bool) : LiftReachability.Reachable (rawRows isCaller) 2 :=
  .edge .entry ⟨echoRawEntry, vec [2#u32], 2#u32, rfl, echoEntrySuccessors, by simp [vec], rfl⟩

theorem visited_rows (isCaller : Bool) (i : Nat) :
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

theorem caller_registers (prep : Prepared) (site : CallerSite) :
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

theorem caller_within (site : CallerSite) : site.index < 10#usize := by
  cases site <;> decide

theorem caller_sized (prep : Prepared) (site : CallerSite) : LiftFrame.RegistersSized (site.cursor (input prep)) := by
  cases site <;> exact ⟨rfl, by change 4 ≤ U32.max; scalar_tac⟩

/-- The body block's registers follow from the function entry through the
production edge into the block. -/
theorem allocate_registers (prep : Prepared) :
    LiftFrame.RegistersAgree (CallerSite.allocate.cursor (input prep)) caller.blocks.val[0].params.val
      (callerBeamFrame .allocate).regs (callerSsaFrame .allocate).regs :=
  (callerLift prep).entry_registers (state := callerEntry (input prep)) (target := initialRegs value)
    ⟨fun i inside id bound => by change i < 3 at inside; interval_cases i <;> cases bound; rfl,
      fun i inside id bound => by obtain rfl : i = 0 := (by change i < 1 at inside; omega); cases bound⟩
    rfl (caller_entry_edge prep) (caller_info_schedule prep) (caller_body_started prep) rfl rfl rfl
    (edge_entry_writes (params := [1#u32]) (args := [0#u32]) (values := [(2, value)]) (by decide) rfl rfl)

/-- The first body bytecode is placed from the actual emission schedule. -/
noncomputable def allocate_placement (prep : Prepared) :
    FramePlacement (core prep.plan.ctx.atoms.names) (callerBeamFrame .allocate) (callerSsaFrame .allocate) where
    fn := caller
    lifted := callerLift prep
    context := context
    block := 1#usize
    bytecode := CallerSite.allocate.index
    state := CallerSite.allocate.cursor (input prep)
    base := 0
    offset := 0
    current := 2#u32
    dense := 1#u32
    original := original true
    prefixRow := CallerSite.allocate.prefixRow
    row := caller.blocks.val[1]
    entry := caller.blocks.val[0]
    visited := visited
    sameModule := by with_unfolding_all rfl
    sourcePc := by with_unfolding_all rfl
    emission := caller_start prep
    active := rfl
    prefixAt := rfl
    originalAt := rfl
    reachable := reachable_body true
    visitedWidth := rfl
    visitedRows := visited_rows true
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
    registers := allocate_registers prep
    registerWidth := caller_sized prep .allocate
    handlers := ⟨.nil, rfl, rfl⟩

noncomputable def save_placement (prep : Prepared) :
    FramePlacement (core prep.plan.ctx.atoms.names) (callerBeamFrame .save) (callerSsaFrame .save) :=
  (allocate_placement prep).advance (next := CallerSite.save.index) (nextRow := CallerSite.save.prefixRow) rfl
    (caller_within .allocate) (caller_dispatch prep .allocate) rfl rfl rfl (by with_unfolding_all rfl) rfl rfl
    (caller_registers prep .save) (caller_sized prep .save) ⟨.nil, rfl, rfl⟩

noncomputable def argument_placement (prep : Prepared) :
    FramePlacement (core prep.plan.ctx.atoms.names) (callerBeamFrame .argument) (callerSsaFrame .argument) :=
  (save_placement prep).advance (next := CallerSite.argument.index) (nextRow := CallerSite.argument.prefixRow) rfl
    (caller_within .save) (caller_dispatch prep .save) rfl rfl rfl (by with_unfolding_all rfl) rfl rfl
    (caller_registers prep .argument) (caller_sized prep .argument) ⟨.nil, rfl, rfl⟩

noncomputable def call_placement (prep : Prepared) :
    FramePlacement (core prep.plan.ctx.atoms.names) (callerBeamFrame .call) (callerSsaFrame .call) :=
  (argument_placement prep).advance (next := CallerSite.call.index) (nextRow := CallerSite.call.prefixRow) rfl
    (caller_within .argument) (caller_dispatch prep .argument) rfl rfl rfl (by with_unfolding_all rfl) rfl rfl
    (caller_registers prep .call) (caller_sized prep .call) ⟨.nil, rfl, rfl⟩

noncomputable def combine_placement (prep : Prepared) :
    FramePlacement (core prep.plan.ctx.atoms.names) (callerBeamFrame .combine) (callerSsaFrame .combine) :=
  (call_placement prep).advance (next := CallerSite.combine.index) (nextRow := CallerSite.combine.prefixRow) rfl
    (caller_within .call) (caller_dispatch prep .call) rfl rfl rfl (by with_unfolding_all rfl) rfl rfl
    (caller_registers prep .combine) (caller_sized prep .combine) ⟨.nil, rfl, rfl⟩

noncomputable def deallocate_placement (prep : Prepared) :
    FramePlacement (core prep.plan.ctx.atoms.names) (callerBeamFrame .deallocate) (callerSsaFrame .deallocate) :=
  (combine_placement prep).advance (next := CallerSite.deallocate.index) (nextRow := CallerSite.deallocate.prefixRow) rfl
    (caller_within .combine) (caller_dispatch prep .combine) rfl rfl rfl (by with_unfolding_all rfl) rfl rfl
    (caller_registers prep .deallocate) (caller_sized prep .deallocate) ⟨.nil, rfl, rfl⟩

noncomputable def returning_placement (prep : Prepared) :
    FramePlacement (core prep.plan.ctx.atoms.names) (callerBeamFrame .returning) (callerSsaFrame .returning) :=
  (deallocate_placement prep).advance (next := CallerSite.returning.index) (nextRow := CallerSite.returning.prefixRow) rfl
    (caller_within .deallocate) (caller_dispatch prep .deallocate) rfl rfl rfl (by with_unfolding_all rfl) rfl rfl
    (caller_registers prep .returning) (caller_sized prep .returning) ⟨.nil, rfl, rfl⟩

/-- Each later body bytecode is placed as the successor of the previous one. -/
noncomputable def caller_placement (prep : Prepared) : (site : CallerSite) →
    FramePlacement (core prep.plan.ctx.atoms.names) (callerBeamFrame site) (callerSsaFrame site)
  | .allocate => allocate_placement prep | .save => save_placement prep | .argument => argument_placement prep
  | .call => call_placement prep | .combine => combine_placement prep
  | .deallocate => deallocate_placement prep | .returning => returning_placement prep

noncomputable def callee_placement (prep : Prepared) :
    FramePlacement (core prep.plan.ctx.atoms.names) (sourceState 6).frame (ssaState 6).frame where
    fn := callee
    lifted := calleeLift prep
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
    sameModule := by with_unfolding_all rfl
    sourcePc := by with_unfolding_all rfl
    emission := callee_start prep
    active := rfl
    prefixAt := rfl
    originalAt := rfl
    reachable := reachable_body false
    visitedWidth := rfl
    visitedRows := visited_rows false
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
    handlers := ⟨.nil, rfl, rfl⟩

theorem callee_label (prep : Prepared) :
    PendingBlockLabel (core prep.plan.ctx.atoms.names) (sourceState 5).frame (ssaState 6).frame := by
  exact ⟨callee_placement prep, 12#usize, beamModule.code.val[12], rfl, rfl, rfl, rfl, rfl⟩

theorem caller_bytecode (prep : Prepared) (site : CallerSite) :
    (caller_placement prep site).lifted.input.m = beamModule := by
  cases site <;> rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTail
