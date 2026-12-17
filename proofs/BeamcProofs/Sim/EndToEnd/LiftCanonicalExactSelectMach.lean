import Batteries.Tactic.OpenPrivate
import BeamcProofs.Sim.EndToEnd.LiftCompactedExactSelect
import BeamcProofs.Sim.EndToEnd.LiftExactSelectMach

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.EndToEnd

open Aeneas Aeneas.Std Result BeamcCore.Mach BeamcCore.Opt beamc_core
open BeamcCore.Lift.ssa.program (lift_program_functions)
open BeamcProofs.Mach.SelectRefinement (AlignedBlock)
open BeamcProofs.Opt.Extracted
open BeamcProofs.Spec FullMachine
open BeamcProofs.Spec.Mach (Star)
open BeamcProofs.Sim (LabelAt IsGpr MState machLTS)
open BeamToSsa
open private prepared_entry_lookup from BeamcProofs.Sim.BeamToSsa.LiftSourceNames

/-- The dispatch emitted at an actual terminator by the production linear
selector. The successor labels are in the continuation of that stream. -/
structure LinearExactSelection (f : ssa.SsaFunction) (row : Nat) (block : ssa.SsaBlock)
    (selector : ssa.ValId) (cases : alloc.vec.Vec ssa.SwitchCase)
    (fallback : U32) (args : alloc.vec.Vec ssa.ValId) where
  functionInput : mach.Sel
  emitted : mach.Sel
  liveness : lower_rt.Liveness
  safepointOffsets : Slice U32
  safepoints : Usize
  emittedBlocks : mach.select_function_blocks functionInput liveness safepointOffsets safepoints =
    ok (.Ok emitted)
  function : functionInput.f = f
  index : Usize
  aligned : AlignedBlock f emitted.ops.val index
  blockIndex : index.val = row
  sourceBlock : aligned.selected.block = block
  before : mach.Sel
  compared : mach.Sel
  output : mach.Sel
  key : U8
  arms : List (I32 × U32)
  selectorFunction : before.f = f
  position : before.cur_b = index ∧ before.cur_k = block.instrs.len
  hot : before.in_cold = false
  tagged : mach.vtype before selector = ok .Term
  loaded : mach.get before selector before.ri.s1 = ok (.Ok key, before)
  linearPath : mach.switch_opt.select before key .Exact cases.deref fallback args.deref =
    ok (.Ok false, before)
  comparedCases : mach.switch_opt.emit_linear_cases before .Exact key before.ri.s0 cases.deref =
    ok (.Ok (), compared)
  defaultMoves : mach.edge_moves compared fallback args.deref = ok (.Ok (), compared)
  selected : mach.sel_term before (.Switch selector .Exact cases fallback args) = ok (.Ok (), output)
  blockOutput : mach.Sel.into_state output = ok aligned.selected.after
  ordered : List.Forall₂ DirectIntegerArm cases.val arms
  keyRegister : IsGpr key
  targets : ∀ label, label = fallback ∨ label ∈ arms.map Prod.snd →
    ∃ pc, LabelAt emitted.ops.val label pc

/-- The terminator result is a prefix of the actual function's emitted
block stream. The suffix is recovered from ordered block selection. -/
theorem LinearExactSelection.emitted_stream {f row block selector cases fallback args}
    (selected : LinearExactSelection f row block selector cases fallback args) :
    ∃ tail, selected.emitted.ops.val = selected.output.ops.val ++ tail := by
  obtain ⟨tail, code⟩ := selected.aligned.prefixEq
  have ops := congrArg mach.SelectionState.ops (ok_injective selected.blockOutput)
  change selected.output.ops = selected.aligned.selected.after.ops at ops
  exact ⟨tail, by rwa [ops]⟩

private theorem select_destination_related {α β : Type} {input : I64}
    {source : List (FullVal × α)} {target : List (FullVal × β)} {otherwise : α} {fallback : β}
    {relate : α → β → Prop}
    (paired : List.Forall₂ (fun a b => a.1 = b.1 ∧ relate a.2 b.2) source target)
    (default : relate otherwise fallback) :
    relate (LiftSsaExt.selectDestination .Exact (.int input.val) source otherwise)
      (LiftSsaExt.selectDestination .Exact (.int input.val) target fallback) := by
  induction paired with
  | nil => exact default
  | cons matched _ ih =>
    have ⟨key, label⟩ := matched
    simp only [LiftSsaExt.selectDestination, List.find?_cons, key]
    split <;> first | exact label | exact ih

/-- Both successors belong to the same production lift. A source label
can still be pending while the linked state is already at its block PC. -/
def ExactSelectSuccessor {World : Type} (core : ssa.SsaProgram) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] (f : ssa.SsaFunction) (base : Nat)
    (beam lifted : State World) (sourcePc : Nat) (label : U32) : Prop :=
  let sourceFrame := (beam.atPc sourcePc).frame
  let targetFrame := (lifted.atPc (CoreToFullSsa.blockPc f base label.val)).frame
  LiftMixed.FrameSite core sourceFrame targetFrame ∨ LiftMixed.PendingBlockLabel core sourceFrame targetFrame

/-- A register-selected table with at least two arms requires the extended
semantics at this actual linked PC. -/
theorem linked_multi_arm_outside_projection {core : ssa.SsaProgram} {external : Exports}
    {f : ssa.SsaFunction} {program : LiftSsaExt.Program} {base row : Nat} {block : ssa.SsaBlock}
    {selector : ssa.ValId} {cases : alloc.vec.Vec ssa.SwitchCase}
    {fallback : U32} {args : alloc.vec.Vec ssa.ValId}
    (placed : CoreToFullSsa.ModuleFunctionAt core f base)
    (member : f ∈ core.functions.val) (linked : LiftSsaExt.program (funIndex := none) core external = some program)
    (atBlock : f.blocks.val[row]? = some block)
    (control : block.term = .Switch selector .Exact cases fallback args)
    (atLeastTwo : 2 ≤ cases.val.length) :
    ¬ LiftVertical.Representable program := by
  obtain ⟨_, edges, _, _, ordered, _, fetched⟩ :=
    LiftBranchSites.linked_switch member placed linked atBlock control
  have size : 2 ≤ edges.length := ordered.length_eq ▸ atLeastTwo
  intro coverage
  have lower := coverage _ _ fetched
  cases edges with
  | nil => simp at size
  | cons first rest =>
    cases rest with
    | nil => simp at size
    | cons second more =>
      simp [CoreToFullSsa.operand, LiftVertical.lowerBlock] at lower

/-- The canonical BEAM SELECT_VAL, the lifted block, its retained optimizer
output, and the linear production Mach selector all agree on the chosen
successor. Both integer hits and fallback use the same theorem. -/
theorem ProductionCompaction.canonical_exact_select_to_mach {World : Type}
    (runtime : Runtime World) (build : ProductionCompaction) [LiftMixed.ProgOf build.original]
    {link : Frontend.Linkage} {literals : Nat → List (Option FullVal)}
    {raw sourceModule : LiftGuard.SourceProgram} {names : LiftSourceNames.ModuleNames}
    {moduleIndex : Nat} {moduleNames : LiftSourceNames.Names}
    {beamState liftedState : State World} {native : MState} {input : I64} {word : U64}
    {instruction : LiftGuard.SourceSelect} {sourceCases : List (FullVal × Nat)}
    {base afterBase row : Nat} {beforeBlock entry : ssa.SsaBlock} {selector : ssa.ValId}
    {cases : alloc.vec.Vec ssa.SwitchCase} {fallback : U32} {args : alloc.vec.Vec ssa.ValId}
    (site : CompactedExactSwitch build.source build.target row selector cases fallback args)
    (mach : LinearExactSelection build.target site.rowAfter site.block selector site.casesAfter
      site.fallbackAfter args)
    (projected : LiftSourceNames.projectModules link build.plan literals = some (raw, names))
    (moduleRange : moduleIndex < build.plan.prog.modules.val.length)
    (moduleRun : LiftSourceNames.preparedModule link build.plan literals moduleIndex =
      some (beamState.frame.point.modAtom, sourceModule, moduleNames))
    (sourceAt : sourceModule.fetch beamState.frame.point = some (.select instruction))
    (kind : instruction.kind = .Exact)
    (sourceRead : instruction.operand.read beamState.frame.regs = some (.int input.val))
    (sourceKeys : instruction.readCases beamState.frame.regs = some sourceCases)
    (agreement : LiftMixed.StatesAgree build.original build.lifted beamState liftedState)
    (sourceTable : List.Forall₂ (fun a b => a.1 = LiftSsaExt.switchKey b.key ∧
      ExactSelectSuccessor build.original build.source base beamState liftedState a.2 b.target)
      sourceCases cases.val)
    (sourceDefault : ExactSelectSuccessor build.original build.source base beamState liftedState
      instruction.fallback fallback)
    (sourceForward : ∀ pc, pc = instruction.fallback ∨ pc ∈ sourceCases.map Prod.snd →
      beamState.frame.point.pc < pc)
    (beforePlaced : CoreToFullSsa.ModuleFunctionAt build.original build.source base)
    (afterPlaced : CoreToFullSsa.ModuleFunctionAt build.optimized build.target afterBase)
    (entryAt : build.source.blocks.val.head? = some entry)
    (beforeAt : build.source.blocks.val[row]? = some beforeBlock)
    (beforeTerm : beforeBlock.term = .Switch selector .Exact cases fallback args)
    (atLeastTwo : 2 ≤ cases.val.length)
    (beforePC : liftedState.frame.point = ⟨build.source.mod_atom.val,
      CoreToFullSsa.blockPc build.source base row + beforeBlock.instrs.val.length⟩)
    (selectorRead : (CoreToFullSsa.operand entry.params.val selector).read liftedState.frame.regs =
      some (.int input.val))
    (emptyArgs : ∀ arm ∈ cases.val, arm.args.val = []) (emptyDefault : args.val = [])
    (forwardBefore : ∀ label, label = fallback ∨ label ∈ cases.val.map ssa.SwitchCase.target →
      liftedState.frame.point.pc < CoreToFullSsa.blockPc build.source base label.val)
    (forwardAfter : ∀ label, label = site.fallbackAfter ∨ label ∈ mach.arms.map Prod.snd →
      CoreToFullSsa.blockPc build.target afterBase site.rowAfter + site.block.instrs.val.length <
        CoreToFullSsa.blockPc build.target afterBase label.val)
    (nativePC : native.pc = mach.before.ops.val.length)
    (nativeInput : native.regs mach.key.val = word.bv)
    (encoded : beamc_core.abi.encode_small input = ok (some word)) :
    let sourcePc := LiftSsaExt.selectDestination .Exact (.int input.val) sourceCases instruction.fallback
    let oldLabel := exactBlockChoice input cases.val fallback
    let newLabel := exactBlockChoice input site.casesAfter.val site.fallbackAfter
    let optimized := liftedState.atPc
      (CoreToFullSsa.blockPc build.target afterBase site.rowAfter + site.block.instrs.val.length)
    lift_program_functions build.beam build.plan.ctx build.plan.literals =
      ok (.Ok build.original.functions, build.original.literals) ∧
    (¬ LiftVertical.Representable build.lifted) ∧ (¬ LiftVertical.Representable build.compacted) ∧
    LiftMixed.StatesAgree build.original build.lifted (beamState.atPc sourcePc)
      (liftedState.atPc (CoreToFullSsa.blockPc build.source base oldLabel.val)) ∧
    CompactedLabel site.layout oldLabel newLabel ∧
    LiftGuard.sourceStep runtime (LiftSourceNames.canonicalModules names raw) beamState =
      .next [] (beamState.atPc sourcePc) ∧
    LiftSsaExt.step runtime build.lifted liftedState =
      .next [] (liftedState.atPc (CoreToFullSsa.blockPc build.source base oldLabel.val)) ∧
    LiftSsaExt.step runtime build.compacted optimized =
      .next [] (optimized.atPc (CoreToFullSsa.blockPc build.target afterBase newLabel.val)) ∧
    ∃ finish : MState, Star (machLTS mach.emitted.ops.val) native [] finish ∧
      finish.regs = native.regs ∧ finish.mem = native.mem ∧
      LabelAt mach.emitted.ops.val newLabel finish.pc := by
  let optimized := liftedState.atPc
    (CoreToFullSsa.blockPc build.target afterBase site.rowAfter + site.block.instrs.val.length)
  have sourceMatches : ExactSelectSuccessor build.original build.source base beamState liftedState
      (LiftSsaExt.selectDestination .Exact (.int input.val) sourceCases instruction.fallback)
      (exactBlockChoice input cases.val fallback) :=
    select_destination_related (input := input)
      (List.forall₂_map_right_iff.mpr sourceTable) sourceDefault
  have relocated : CompactedLabel site.layout (exactBlockChoice input cases.val fallback)
      (exactBlockChoice input site.casesAfter.val site.fallbackAfter) :=
    select_destination_related (input := input) (List.forall₂_map_left_iff.mpr
      (List.forall₂_map_right_iff.mpr (site.ordered.imp fun _ _ h =>
        ⟨congrArg LiftSsaExt.switchKey h.1.symm, h.2.2⟩))) site.defaultEdge
  have moduleFetch := (prepared_entry_lookup projected moduleRange moduleRun).2.2.2
  have canonicalAt : (LiftSourceNames.canonicalModules names raw).fetch beamState.frame.point =
      some (.select instruction) := by
    have fetched := moduleFetch beamState.frame.point.pc
    change raw.fetch beamState.frame.point =
      (sourceModule.fetch beamState.frame.point).map (LiftSourceNames.resolveRecords _) at fetched
    rw [LiftSourceNames.canonical_fetch, fetched, sourceAt]
    rfl
  have beamStep := source_exact_select_step runtime canonicalAt kind sourceRead sourceKeys sourceForward
  have liftedStep := linked_exact_switch_step runtime build.linked
    (List.mem_of_getElem? build.selected) beforePlaced entryAt beforeAt beforeTerm beforePC selectorRead
    emptyArgs emptyDefault (forwardBefore _ (exactBlockChoice_mem input cases.val fallback))
  obtain ⟨newEntry, newHead, sameEntry⟩ := site.entry entryAt
  have optimizedPC : optimized.frame.point = ⟨build.target.mod_atom.val,
      CoreToFullSsa.blockPc build.target afterBase site.rowAfter + site.block.instrs.val.length⟩ := by
    simp [optimized, State.atPc, beforePC, site.same_module]
  have optimizedRead :
      (CoreToFullSsa.operand newEntry.params.val selector).read optimized.frame.regs = some (.int input.val) := by
    simpa [optimized, State.atPc, sameEntry] using selectorRead
  obtain ⟨tail, inStream⟩ := mach.emitted_stream
  have labels : ∀ label, label = site.fallbackAfter ∨ label ∈ mach.arms.map Prod.snd →
      ∃ pc, LabelAt (mach.output.ops.val ++ tail) label pc := by
    rw [← inStream]
    exact mach.targets
  obtain ⟨endMach, stepped, ran, regs, mem, label⟩ := linked_exact_switch_selects runtime
    build.linkedOptimized build.optimized_member afterPlaced newHead site.blockAt site.control
    optimizedPC optimizedRead nativeInput encoded mach.ordered emptyDefault (by simpa [optimized, State.atPc] using forwardAfter)
    mach.hot mach.tagged mach.loaded mach.linearPath mach.comparedCases mach.defaultMoves mach.selected
    nativePC mach.keyRegister labels
  rw [← inStream] at ran label
  have coupled : LiftMixed.StatesAgree build.original build.lifted
      (beamState.atPc (LiftSsaExt.selectDestination .Exact (.int input.val) sourceCases instruction.fallback))
      (liftedState.atPc (CoreToFullSsa.blockPc build.source base (exactBlockChoice input cases.val fallback).val)) := by
    refine ⟨?_, agreement.saved, agreement.process⟩
    rcases sourceMatches with placed | pending
    · exact .inl placed
    · exact .inr (.inr (.inl pending))
  have outsideBefore := linked_multi_arm_outside_projection beforePlaced
    (List.mem_of_getElem? build.selected) build.linked beforeAt beforeTerm atLeastTwo
  have outsideAfter := linked_multi_arm_outside_projection afterPlaced build.optimized_member
    build.linkedOptimized site.blockAt site.control (site.ordered.length_eq ▸ atLeastTwo)
  exact ⟨build.function_rows, outsideBefore, outsideAfter, coupled, relocated, beamStep,
    liftedStep, stepped, endMach, ran, regs, mem, label⟩

end BeamcProofs.Sim.EndToEnd
