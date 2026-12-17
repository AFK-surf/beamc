import BeamcProofs.Sim.EndToEnd.LiftOptimizerCompactionSites
import BeamcProofs.Sim.EndToEnd.LiftCanonicalSuspension

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.EndToEnd

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcCore.Lift.ssa.program (LiftPlan lift_prepare lift_program lift_program_functions)
open Spec FullMachine
open BeamToSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Extracted.ProgramSimulation (Steps)

open private source_step_terminal from BeamcProofs.Sim.EndToEnd.CompilerSource

variable {World : Type}

/-- Both extended links come from the real compiler inputs and the
production single-function compaction writeback. -/
structure ProductionCompaction where
  beam : BeamcCore.Lift.beam.BeamProgram
  plan : LiftPlan
  original : ssa.SsaProgram
  optimized : ssa.SsaProgram
  externals : Exports
  lifted : LiftSsaExt.Program
  compacted : LiftSsaExt.Program
  index : Usize
  source : ssa.SsaFunction
  target : ssa.SsaFunction
  prepared : lift_prepare beam = ok (.Ok plan)
  compiled : lift_program beam = ok (.Ok original)
  selected : original.functions.val[index.val]? = some source
  removed : opt.rewrite.remove_unreachable source = ok target
  writeback : optimized = { original with functions := original.functions.set index target }
  linked : LiftSsaExt.program (funIndex := none) original externals = some lifted
  linkedOptimized : LiftSsaExt.program (funIndex := none) optimized externals = some compacted

/-- The source projection and compiled function table use the same actual
prepared plan. -/
theorem production_lift_function_rows {beam : BeamcCore.Lift.beam.BeamProgram}
    {plan : LiftPlan} {original : ssa.SsaProgram}
    (prepared : lift_prepare beam = ok (.Ok plan))
    (compiled : lift_program beam = ok (.Ok original)) :
    lift_program_functions beam plan.ctx plan.literals = ok (.Ok original.functions, original.literals) := by
  obtain ⟨actual, prepared', _, rows, _⟩ := LiftProgram.lift_program_tables compiled
  have same := core.result.Result.Ok.inj (ok_injective (prepared.symm.trans prepared'))
  subst actual
  exact rows

theorem ProductionCompaction.function_rows (build : ProductionCompaction) :
    lift_program_functions build.beam build.plan.ctx build.plan.literals =
      ok (.Ok build.original.functions, build.original.literals) :=
  production_lift_function_rows build.prepared build.compiled

/-- The canonical-source part of `canonicalExtended`, starting from the
actual linked SSA execution rather than a selected ISA trace. -/
theorem canonical_of_lifted_final (runtime : Runtime World)
    {plan : LiftPlan} {original : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf original] {lifted : LiftSsaExt.Program}
    {link : Frontend.Linkage} {literals : Nat → List (Option FullVal)}
    {raw : LiftGuard.SourceProgram} {names : LiftSourceNames.ModuleNames} {foldSites : Point → Bool}
    {sourceStart entry : State World} {fuel : Nat} {events : Trace} {final : Final}
    (projected : LiftSourceNames.projectModules link plan literals = some (raw, names))
    (agreement : LiftMixed.StatesAgree original lifted sourceStart entry)
    (coverage : LiftReverse.Coverage original runtime
      (LiftIndirect.foldClosureTails foldSites (LiftSourceNames.canonicalModules names raw))
      lifted sourceStart (some entry))
    (ran : TracedStep.run (LiftSsaExt.step runtime lifted) fuel entry =
      (events, some (.inl final))) :
    ∃ n observed, TracedStep.run
      (LiftGuard.sourceStep runtime (LiftSourceNames.canonicalModules names raw)) n sourceStart =
        (observed, some (.inl final)) ∧ eraseInternalEvents observed = eraseInternalEvents events := by
  obtain ⟨source, sourceEq, tail⟩ := LiftTrace.production_source_tail_refines
    (runtime := runtime) (initial := sourceStart) (selected := foldSites) projected
  have folded : source = LiftIndirect.foldClosureTails foldSites
      (LiftSourceNames.canonicalModules names raw) := by
    simpa [LiftTrace.productionSource, projected] using sourceEq.symm
  subst source
  have finite := (LiftReverse.folded_refines_reachable agreement coverage).trans tail
  obtain ⟨observed, ⟨n, run⟩, same⟩ := finite (eraseInternalEvents events)
    ⟨events, ⟨fuel, congrArg Prod.fst ran⟩, rfl⟩
  exact ⟨n, observed,
    match_terminal (source_step_terminal runtime _) (LiftSsaExt.step_terminal runtime _) run ran same,
    same⟩

private theorem linked_production_terminal {core : ssa.SsaProgram} {external : Exports}
    {p : LiftSsaExt.Program} {f : ssa.SsaFunction} {base row : Nat}
    {entry exit : ssa.SsaBlock} {control : ssa.SsaTerm} {block : LiftSsaExt.Block}
    (linked : LiftSsaExt.program (funIndex := none) core external = some p) (member : f ∈ core.functions.val)
    (placed : CoreToFullSsa.ModuleFunctionAt core f base) (head : f.blocks.val.head? = some entry)
    (atExit : f.blocks.val[row]? = some exit) (terminal : exit.term = control)
    (lowered : ∀ link, LiftSsaExt.termBlock f base entry.params.val control link = some block) :
    p.fetch ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base row + exit.instrs.val.length⟩ =
      some block := by
  obtain ⟨_, _, actualHead, blocks, fetched, _⟩ :=
    LiftSsaExt.linked_rows_at linked member placed _ _ atExit
  obtain rfl := Option.some.inj (head.symm.trans actualHead)
  rw [terminal, lowered (CoreToFullSsa.programLink (funIndex := none) core)] at blocks
  cases blocks
  exact fetched

private theorem return_term_block (f : ssa.SsaFunction) (base : Nat) (params : List ssa.ValId)
    {values : alloc.vec.Vec ssa.ValId} {register : ssa.ValId} (singleton : values.val = [register])
    (link : CoreToFullSsa.Link) :
    LiftSsaExt.termBlock f base params (.Return values) link =
      some (.reference (.control (.retMany [CoreToFullSsa.operand params register]))) := by
  simp [LiftSsaExt.termBlock, LiftSsaExt.term, CoreToFullSsa.term, singleton]

/-- A terminator without block edges keeps its row payload at the retained coordinate. -/
private theorem ProductionCompaction.relocated_terminal (build : ProductionCompaction)
    {layout : RemoveUnreachable.Layout build.source build.target} {base row : Nat}
    {entry exit : ssa.SsaBlock} {control : ssa.SsaTerm} {block : LiftSsaExt.Block}
    {before after : Point}
    (placed : CoreToFullSsa.ModuleFunctionAt build.optimized build.target base)
    (head : build.source.blocks.val.head? = some entry) (atExit : build.source.blocks.val[row]? = some exit)
    (terminal : exit.term = control)
    (fixed : ∀ ids, ssa.verify.remap_term control ids = ok control)
    (lowered : ∀ f link, LiftSsaExt.termBlock f base entry.params.val control link = some block)
    (point : before = ⟨build.source.mod_atom.val, CoreToFullSsa.blockPc build.source base row + exit.instrs.val.length⟩)
    (related : RetainedCoordinate layout base before after) :
    build.compacted.fetch after = some block := by
  obtain ⟨other, dense, observed, column, read, inside, mapped, live, current, targetPoint⟩ := related.mapped
  have position := congrArg Point.pc (point.symm.trans current)
  have above : other ≤ row := (LiftLayout.edge_before_terminator_iff _ base atExit
    (List.getElem?_eq_some_iff.mp read).1).mp (by dsimp only at position; omega)
  have below : row ≤ other := (LiftLayout.edge_before_terminator_iff _ base read
    (List.getElem?_eq_some_iff.mp atExit).1).mp (by dsimp only at position; omega)
  have same := Nat.le_antisymm above below
  subst other
  cases Option.some.inj (read.symm.trans atExit)
  have offset : column = exit.instrs.val.length := by dsimp only at position; omega
  obtain ⟨newId, output, _, indexed, outAt, _, _, rewritten, renumbered⟩ := layout.retained atExit live
  cases Option.some.inj (indexed.symm.trans mapped)
  have ⟨width, _⟩ := RemoveUnreachable.remapped_instruction_rows rewritten
  rw [terminal, fixed] at renumbered
  have newTerm : output.term = control := (Result.ok_injective renumbered).symm
  have oldEntry : build.source.blocks.val[0]? = some entry := by rwa [List.head?_eq_getElem?] at head
  obtain ⟨newEntry, entryAt, _, sameParams⟩ := layout.entry oldEntry
  have newHead : build.target.blocks.val.head? = some newEntry := by rwa [List.head?_eq_getElem?]
  have targetAt : build.optimized.functions.val[build.index.val]? = some build.target := by
    rw [build.writeback]
    exact (alloc.vec.Vec.set_val_eq .. ▸ List.getElem?_set_self
      (List.getElem?_eq_some_iff.mp build.selected).1)
  have fetched := linked_production_terminal build.linkedOptimized (List.mem_of_getElem? targetAt)
    placed newHead outAt newTerm (by simpa only [sameParams] using lowered build.target)
  rw [width] at fetched
  rwa [targetPoint, offset]

/-- A production return keeps its value operand at the relocated exit. -/
theorem ProductionCompaction.relocated_return (build : ProductionCompaction)
    {layout : RemoveUnreachable.Layout build.source build.target} {base row : Nat}
    {entry exit : ssa.SsaBlock} {values : alloc.vec.Vec ssa.ValId} {register : ssa.ValId}
    {before after : Point}
    (placed : CoreToFullSsa.ModuleFunctionAt build.optimized build.target base)
    (head : build.source.blocks.val.head? = some entry) (atExit : build.source.blocks.val[row]? = some exit)
    (returns : exit.term = .Return values) (singleton : values.val = [register])
    (point : before = ⟨build.source.mod_atom.val, CoreToFullSsa.blockPc build.source base row + exit.instrs.val.length⟩)
    (related : RetainedCoordinate layout base before after) :
    build.compacted.fetch after =
      some (.reference (.control (.retMany [CoreToFullSsa.operand entry.params.val register]))) := by
  exact build.relocated_terminal placed head atExit returns (fun _ => rfl)
    (fun f => return_term_block f base _ singleton) point related

/-- A certified linked run through the actual pass gives an exact return
of the canonical BEAM source and both linked programs. The optimized
trace agrees exactly with the original lift trace. -/
theorem ProductionCompaction.canonical_return (runtime : Runtime World)
    (build : ProductionCompaction) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf build.original]
    {link : Frontend.Linkage} {literals : Nat → List (Option FullVal)}
    {raw : LiftGuard.SourceProgram} {names : LiftSourceNames.ModuleNames} {foldSites : Point → Bool}
    {base row : Nat} {sourceStart entry optimizedEntry endS endT : State World}
    {entryBlock exit : ssa.SsaBlock} {values : alloc.vec.Vec ssa.ValId} {register : ssa.ValId}
    {events : Trace} {value : FullVal}
    (projected : LiftSourceNames.projectModules link build.plan literals = some (raw, names))
    (agreement : LiftMixed.StatesAgree build.original build.lifted sourceStart entry)
    (coverage : LiftReverse.Coverage build.original runtime
      (LiftIndirect.foldClosureTails foldSites (LiftSourceNames.canonicalModules names raw))
      build.lifted sourceStart (some entry))
    (identity : build.target = build.source → entry = optimizedEntry ∧ endS = endT)
    (prefixRun : Steps (LiftSsaExt.step runtime build.lifted) entry events endS)
    (covered : ∀ layout : RemoveUnreachable.Layout build.source build.target,
      CompactionTrace layout base runtime build.lifted build.compacted entry optimizedEntry events endS endT)
    (beforePlaced : CoreToFullSsa.ModuleFunctionAt build.original build.source base)
    (afterPlaced : CoreToFullSsa.ModuleFunctionAt build.optimized build.target base)
    (head : build.source.blocks.val.head? = some entryBlock)
    (exitAt : build.source.blocks.val[row]? = some exit)
    (exitPoint : endS.frame.point =
      ⟨build.source.mod_atom.val, CoreToFullSsa.blockPc build.source base row + exit.instrs.val.length⟩)
    (returns : exit.term = .Return values) (singleton : values.val = [register])
    (read : (CoreToFullSsa.operand entryBlock.params.val register).read endS.frame.regs = some value)
    (top : endS.stack = []) :
    lift_program_functions build.beam build.plan.ctx build.plan.literals =
      ok (.Ok build.original.functions, build.original.literals) ∧
    ∃ sourceFuel liftFuel optimizedFuel sourceEvents,
      TracedStep.run (LiftGuard.sourceStep runtime (LiftSourceNames.canonicalModules names raw))
        sourceFuel sourceStart = (sourceEvents, some (.inl (.returned value))) ∧
      TracedStep.run (LiftSsaExt.step runtime build.lifted) liftFuel entry =
        (events ++ [.evReturn value], some (.inl (.returned value))) ∧
      TracedStep.run (LiftSsaExt.step runtime build.compacted) optimizedFuel optimizedEntry =
        (events ++ [.evReturn value], some (.inl (.returned value))) ∧
      eraseInternalEvents sourceEvents = eraseInternalEvents (events ++ [.evReturn value]) := by
  let operand := CoreToFullSsa.operand entryBlock.params.val register
  have ret : build.lifted.fetch endS.frame.point = some (.reference (.control (.retMany [operand]))) := by
    rw [exitPoint]
    exact linked_production_terminal build.linked (List.mem_of_getElem? build.selected)
      beforePlaced head exitAt returns (return_term_block _ base _ singleton)
  have relocatedRet (changed : build.target ≠ build.source) :
      build.compacted.fetch endT.frame.point = some (.reference (.control (.retMany [operand]))) := by
    obtain ⟨layout⟩ := (RemoveUnreachable.production_layout build.removed).resolve_left changed
    exact build.relocated_return afterPlaced head exitAt returns singleton exitPoint (covered layout).steps.2.location
  obtain ⟨liftFuel, optimizedFuel, lifted, optimized⟩ := remove_unreachable_linked_return_term runtime
    (.singleton operand) build.removed build.linked build.linkedOptimized build.selected build.writeback identity prefixRun
    covered ret relocatedRet read top
  obtain ⟨sourceFuel, sourceEvents, source, same⟩ :=
    canonical_of_lifted_final runtime projected agreement coverage lifted
  exact ⟨build.function_rows, sourceFuel, liftFuel, optimizedFuel, sourceEvents, source, lifted, optimized, same⟩

private theorem raise_term_block (f : ssa.SsaFunction) (base : Nat) (params : List ssa.ValId)
    {tag : U64} {cls : ExcClass} (decoded : LiftSsaExt.exceptionClass tag = some cls)
    (reason : ssa.ValId) (link : CoreToFullSsa.Link) :
    LiftSsaExt.termBlock f base params (.Raise tag reason) link =
      some (.reference (.control (.throwException cls (CoreToFullSsa.operand params reason) (.constant .nil)))) := by
  simp [LiftSsaExt.termBlock, LiftSsaExt.term, decoded]

private theorem linked_uncaught_step (runtime : Runtime World) (p : LiftSsaExt.Program)
    (state : State World) {cls : ExcClass} {reason : FullSsa.Operand} {value : FullVal}
    (fetched : p.fetch state.frame.point =
      some (.reference (.control (.throwException cls reason (.constant .nil)))))
    (read : reason.read state.frame.regs = some value)
    (handlers : state.frame.handlers = []) (stack : state.stack = []) :
    LiftSsaExt.step runtime p state =
      .done [.evExit ⟨cls, value, .nil⟩] (.exited ⟨cls, value, .nil⟩) := by
  rw [LiftSsaExt.throw_exception_step runtime p state fetched read rfl, State.raise]
  rcases state with ⟨⟨point, regs, active, caught⟩, saved, process⟩
  cases handlers
  cases stack
  rw [unwind.eq_def]

/-- An uncaught production raise gives the same exception in canonical BEAM
and both linked layouts. Compaction preserves the complete SSA event trace. -/
theorem ProductionCompaction.canonical_uncaught (runtime : Runtime World)
    (build : ProductionCompaction) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf build.original]
    {link : Frontend.Linkage} {literals : Nat → List (Option FullVal)}
    {raw : LiftGuard.SourceProgram} {names : LiftSourceNames.ModuleNames} {foldSites : Point → Bool}
    {base row : Nat} {sourceStart entry optimizedEntry endS endT : State World}
    {entryBlock exit : ssa.SsaBlock} {tag : U64} {register : ssa.ValId}
    {cls : ExcClass} {events : Trace} {value : FullVal}
    (projected : LiftSourceNames.projectModules link build.plan literals = some (raw, names))
    (agreement : LiftMixed.StatesAgree build.original build.lifted sourceStart entry)
    (coverage : LiftReverse.Coverage build.original runtime
      (LiftIndirect.foldClosureTails foldSites (LiftSourceNames.canonicalModules names raw))
      build.lifted sourceStart (some entry))
    (identity : build.target = build.source → entry = optimizedEntry ∧ endS = endT)
    (prefixRun : Steps (LiftSsaExt.step runtime build.lifted) entry events endS)
    (covered : ∀ layout : RemoveUnreachable.Layout build.source build.target,
      CompactionTrace layout base runtime build.lifted build.compacted entry optimizedEntry events endS endT)
    (beforePlaced : CoreToFullSsa.ModuleFunctionAt build.original build.source base)
    (afterPlaced : CoreToFullSsa.ModuleFunctionAt build.optimized build.target base)
    (head : build.source.blocks.val.head? = some entryBlock)
    (exitAt : build.source.blocks.val[row]? = some exit)
    (exitPoint : endS.frame.point =
      ⟨build.source.mod_atom.val, CoreToFullSsa.blockPc build.source base row + exit.instrs.val.length⟩)
    (raises : exit.term = .Raise tag register) (decoded : LiftSsaExt.exceptionClass tag = some cls)
    (read : (CoreToFullSsa.operand entryBlock.params.val register).read endS.frame.regs = some value)
    (handlers : endS.frame.handlers = []) (stack : endS.stack = []) :
    let exc : Exception := ⟨cls, value, .nil⟩
    lift_program_functions build.beam build.plan.ctx build.plan.literals =
      ok (.Ok build.original.functions, build.original.literals) ∧
    ∃ sourceFuel liftFuel optimizedFuel sourceEvents,
      TracedStep.run (LiftGuard.sourceStep runtime (LiftSourceNames.canonicalModules names raw))
        sourceFuel sourceStart = (sourceEvents, some (.inl (.exited exc))) ∧
      TracedStep.run (LiftSsaExt.step runtime build.lifted) liftFuel entry =
        (events ++ [.evExit exc], some (.inl (.exited exc))) ∧
      TracedStep.run (LiftSsaExt.step runtime build.compacted) optimizedFuel optimizedEntry =
        (events ++ [.evExit exc], some (.inl (.exited exc))) ∧
      eraseInternalEvents sourceEvents = eraseInternalEvents (events ++ [.evExit exc]) := by
  let exc : Exception := ⟨cls, value, .nil⟩
  let operand := CoreToFullSsa.operand entryBlock.params.val register
  have fetched : build.lifted.fetch endS.frame.point =
      some (.reference (.control (.throwException cls operand (.constant .nil)))) := by
    rw [exitPoint]
    exact linked_production_terminal build.linked (List.mem_of_getElem? build.selected)
      beforePlaced head exitAt raises (raise_term_block _ base _ decoded register)
  have sourceDone := linked_uncaught_step runtime build.lifted endS fetched read handlers stack
  have targetDone : LiftSsaExt.step runtime build.compacted endT = .done [.evExit exc] (.exited exc) := by
    rcases RemoveUnreachable.production_layout build.removed with unchanged | available
    · have sameCore := compaction_identity_writeback build.selected build.writeback unchanged
      have sameProgram : build.compacted = build.lifted :=
        Option.some.inj ((sameCore ▸ build.linkedOptimized).symm.trans build.linked)
      rw [sameProgram, ← (identity unchanged).2]
      exact sourceDone
    · obtain ⟨layout⟩ := available
      have related := (covered layout).steps.2
      have relocated := build.relocated_terminal afterPlaced head exitAt raises (fun _ => rfl)
        (fun f => raise_term_block f base _ decoded register) exitPoint related.location
      exact linked_uncaught_step runtime build.compacted endT relocated
        (related.regs.symm ▸ read) (related.handlers.symm ▸ handlers) (related.stack.symm ▸ stack)
  have prefixBoth := remove_unreachable_linked_trace runtime build.removed build.linked build.linkedOptimized
    build.selected build.writeback identity prefixRun covered
  obtain ⟨liftFuel, optimizedFuel, lifted, optimized⟩ := prefixBoth.terminal sourceDone targetDone
  obtain ⟨sourceFuel, sourceEvents, source, same⟩ :=
    canonical_of_lifted_final runtime projected agreement coverage lifted
  exact ⟨build.function_rows, sourceFuel, liftFuel, optimizedFuel, sourceEvents, source, lifted, optimized, same⟩

private theorem atPc_self (state : State World) : state.atPc state.frame.point.pc = state := by
  rcases state with ⟨⟨⟨_, _⟩, _, _, _⟩, _, _⟩
  rfl

/-- A blocking WAIT reaches a genuine suspension in all three machines.
The compacted SSA suspension keeps the original suspended state with its
new wait PC, even when the production pass takes the identity branch. -/
theorem ProductionCompaction.canonical_wait (runtime : Runtime World)
    (build : ProductionCompaction) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf build.original]
    {link : Frontend.Linkage} {literals : Nat → List (Option FullVal)}
    {raw : LiftGuard.SourceProgram} {names : LiftSourceNames.ModuleNames} {foldSites : Point → Bool}
    {base pc relocatedSuccess : Nat}
    {sourceStart entry optimizedEntry atWait suspended : State World} {prefixEvents events : Trace}
    (projected : LiftSourceNames.projectModules link build.plan literals = some (raw, names))
    (agreement : LiftMixed.StatesAgree build.original build.lifted sourceStart entry)
    (coverage : LiftReverse.Coverage build.original runtime
      (LiftIndirect.foldClosureTails foldSites (LiftSourceNames.canonicalModules names raw))
      build.lifted sourceStart (some entry))
    (identity : build.target = build.source → entry = optimizedEntry ∧ pc = atWait.frame.point.pc)
    (prefixRun : Steps (LiftSsaExt.step runtime build.lifted) entry prefixEvents atWait)
    (covered : ∀ layout : RemoveUnreachable.Layout build.source build.target,
      CompactionTrace layout base runtime build.lifted build.compacted entry optimizedEntry
        prefixEvents atWait (atWait.atPc pc))
    (blocked : LiftSsaExt.step runtime build.lifted atWait = .blocked events suspended)
    (parked : suspended.frame.point.pc = atWait.frame.point.pc)
    (relocatedWait : build.target ≠ build.source →
      LiftSsaExt.step runtime build.compacted (atWait.atPc pc) =
        relocateReceiveStep relocatedSuccess pc (LiftSsaExt.step runtime build.lifted atWait)) :
    lift_program_functions build.beam build.plan.ctx build.plan.literals =
      ok (.Ok build.original.functions, build.original.literals) ∧
    LiftTrace.productionSource link build.plan literals foldSites =
      some (LiftIndirect.foldClosureTails foldSites (LiftSourceNames.canonicalModules names raw)) ∧
    ∃ (sourceFuel liftFuel optimizedFuel : Nat) (sourceEvents : Trace) (sourceWait : State World),
      SuspendedTrace (LiftGuard.sourceStep runtime (LiftSourceNames.canonicalModules names raw))
        sourceFuel sourceStart sourceEvents sourceWait ∧
      SuspendedTrace (LiftSsaExt.step runtime build.lifted) liftFuel entry
        (prefixEvents ++ events) suspended ∧
      SuspendedTrace (LiftSsaExt.step runtime build.compacted) optimizedFuel optimizedEntry
        (prefixEvents ++ events) (suspended.atPc pc) ∧
      eraseInternalEvents sourceEvents = eraseInternalEvents (prefixEvents ++ events) := by
  have noOp (same : build.target = build.source) : entry = optimizedEntry ∧ atWait = atWait.atPc pc := by
    obtain ⟨sameEntry, samePc⟩ := identity same
    exact ⟨sameEntry, by rw [samePc, atPc_self]⟩
  have prefixBoth := remove_unreachable_linked_trace runtime build.removed build.linked build.linkedOptimized
    build.selected build.writeback noOp prefixRun covered
  have waitAfter : LiftSsaExt.step runtime build.compacted (atWait.atPc pc) =
      .blocked events (suspended.atPc pc) := by
    by_cases unchanged : build.target = build.source
    · have sameCore := compaction_identity_writeback build.selected build.writeback unchanged
      have sameProgram : build.lifted = build.compacted :=
        Option.some.inj (build.linked.symm.trans (by rw [← sameCore]; exact build.linkedOptimized))
      have samePc := (identity unchanged).2
      have waitEq : atWait.atPc pc = atWait := by rw [samePc, atPc_self]
      have parkEq : suspended.atPc pc = suspended := by rw [samePc, ← parked, atPc_self]
      rw [← sameProgram, waitEq, parkEq]
      exact blocked
    · rw [relocatedWait unchanged, blocked]
      rfl
  obtain ⟨liftFuel, liftWait⟩ := (SuspendedTrace.blocked blocked).prepend prefixBoth.source
  obtain ⟨optimizedFuel, optimizedWait⟩ := (SuspendedTrace.blocked waitAfter).prepend prefixBoth.target
  obtain ⟨foldFuel, foldedEvents, foldedWait, folded, same⟩ := lifted_suspension_to_folded
    (coverage.couple agreement) liftFuel sourceStart entry ⟨[], .refl _⟩ ⟨[], .refl _⟩ agreement liftWait
  obtain ⟨sourceFuel, sourceEvents, sourceWait, canonical, visible, _⟩ :=
    folded_suspension_to_canonical folded (LiftTailSource.States.refl _ _)
  exact ⟨build.function_rows, by simp [LiftTrace.productionSource, projected],
    sourceFuel, liftFuel, optimizedFuel, sourceEvents, sourceWait,
    canonical, liftWait, optimizedWait, visible.trans same⟩

end BeamcProofs.Sim.EndToEnd
