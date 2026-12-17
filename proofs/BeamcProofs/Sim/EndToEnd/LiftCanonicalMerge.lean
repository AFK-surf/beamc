import Batteries.Tactic.OpenPrivate
import BeamcProofs.Sim.EndToEnd.LiftCanonicalCompaction
import BeamcProofs.Sim.EndToEnd.LiftOptimizerMergeTrace
import BeamcProofs.Sim.EndToEnd.LiftOptimizerHandlerMerge

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.EndToEnd

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcCore.Lift.ssa.program (LiftPlan lift_prepare lift_program lift_program_functions)
open Spec FullMachine
open BeamToSsa
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Extracted.MergeBlocksEntry
open BeamcProofs.Opt.Extracted.ProgramSimulation (Steps)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.Opt.FullPassSound.Gvn (RewrittenBlocks)
open BeamcProofs.Ssa (bind_eq_ok)

open private linked_production_terminal return_term_block raise_term_block linked_uncaught_step
  from BeamcProofs.Sim.EndToEnd.LiftCanonicalCompaction
open private kept_row_prefix from BeamcProofs.Sim.EndToEnd.LiftOptimizerHandlerMerge
open private linked_return_value from BeamcProofs.Sim.EndToEnd.LiftOptimizerCompactionSites

variable {World : Type}

/-- The real preparation, lifted program, and single-function merge
writeback used to obtain the two extended links. -/
structure ProductionMerge where
  beam : BeamcCore.Lift.beam.BeamProgram
  plan : LiftPlan
  original : ssa.SsaProgram
  optimized : ssa.SsaProgram
  externals : Exports
  lifted : LiftSsaExt.Program
  merged : LiftSsaExt.Program
  index : Usize
  source : ssa.SsaFunction
  target : ssa.SsaFunction
  count : U32
  prepared : lift_prepare beam = ok (.Ok plan)
  compiled : lift_program beam = ok (.Ok original)
  selected : original.functions.val[index.val]? = some source
  mergedBlocks : opt.rewrite.merge_blocks source = ok (count, target)
  writeback : optimized = { original with functions := original.functions.set index target }
  linked : LiftSsaExt.program (funIndex := none) original externals = some lifted
  linkedOptimized : LiftSsaExt.program (funIndex := none) optimized externals = some merged

theorem ProductionMerge.function_rows (build : ProductionMerge) :
    lift_program_functions build.beam build.plan.ctx build.plan.literals =
      ok (.Ok build.original.functions, build.original.literals) :=
  production_lift_function_rows build.prepared build.compiled

/-- The two top-level outcomes with a single SSA value operand. -/
inductive MergeExit where
  | returned
  | uncaught (cls : ExcClass)

def MergeExit.matches (exit : MergeExit) (register : ssa.ValId) (term : ssa.SsaTerm) : Prop :=
  match exit with
  | .returned => ∃ values, term = .Return values ∧ values.val = [register]
  | .uncaught cls => ∃ tag, term = .Raise tag register ∧ LiftSsaExt.exceptionClass tag = some cls

def MergeExit.operation (exit : MergeExit) (operand : FullSsa.Operand) : FullSsa.Term :=
  match exit with
  | .returned => .retMany [operand]
  | .uncaught cls => .throwException cls operand (.constant .nil)

def MergeExit.final (exit : MergeExit) (value : FullVal) : Final :=
  match exit with
  | .returned => .returned value
  | .uncaught cls => .exited ⟨cls, value, .nil⟩

def MergeExit.events (exit : MergeExit) (value : FullVal) : Trace :=
  match exit with
  | .returned => [.evReturn value]
  | .uncaught cls => [.evExit ⟨cls, value, .nil⟩]

private theorem MergeExit.no_jump {exit : MergeExit} {id : ssa.ValId} {term : ssa.SsaTerm}
    (matched : exit.matches id term) (next : ssa.BlockId) (args : alloc.vec.Vec ssa.ValId) :
    term ≠ .Jump next args := by
  cases exit <;> obtain ⟨_, rfl, _⟩ := matched <;> simp

private theorem MergeExit.lower {exit : MergeExit} {id : ssa.ValId} {term : ssa.SsaTerm}
    (matched : exit.matches id term) (f : ssa.SsaFunction) (base : Nat)
    (params : List ssa.ValId) (link : CoreToFullSsa.Link) :
    LiftSsaExt.termBlock f base params term link =
      some (.reference (.control (exit.operation (CoreToFullSsa.operand params id)))) := by
  cases exit with
  | returned =>
    obtain ⟨_, rfl, singleton⟩ := matched
    exact return_term_block f base params singleton link
  | uncaught cls =>
    obtain ⟨_, rfl, decoded⟩ := matched
    exact raise_term_block f base params decoded id link

theorem MergeExit.substituted {exit : MergeExit} {id : ssa.ValId} {term out : ssa.SsaTerm}
    {aliases : Slice ssa.ValId} (matched : exit.matches id term)
    (run : opt.ir.term_subst_uses term aliases = ok out) :
    exit.matches (aliases.val[id.val]?.getD id) out := by
  cases exit with
  | returned =>
    obtain ⟨original, rfl, singleton⟩ := matched
    change original.slice.val = [id] at singleton
    simp only [opt.ir.term_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok] at run
    obtain ⟨values, substituted, shape⟩ := (bind_eq_ok _ _ _).mp run
    have reads := RewriteSubst.operand_rows substituted
    exact ⟨⟨values⟩, (ok_injective shape).symm, by
      simpa only [alloc.vec.Vec.val, singleton, List.map_cons, List.map_nil] using reads⟩
  | uncaught cls =>
    obtain ⟨tag, rfl, decoded⟩ := matched
    simp only [opt.ir.term_subst_uses, RewriteSubst.lookup, bind_ok] at run
    have shape := (ok_injective run).symm
    exact ⟨tag, shape, decoded⟩

private theorem MergeExit.step (runtime : Runtime World) (exit : MergeExit)
    {program : LiftSsaExt.Program} {state : State World} {operand : FullSsa.Operand} {value : FullVal}
    (fetch : program.fetch state.frame.point = some (.reference (.control (exit.operation operand))))
    (read : operand.read state.frame.regs = some value)
    (top : state.stack = []) (handlers : ∀ cls, exit = .uncaught cls → state.frame.handlers = []) :
    LiftSsaExt.step runtime program state = .done (exit.events value) (exit.final value) := by
  cases exit with
  | returned => exact linked_return_value runtime (.singleton _) fetch read top
  | uncaught cls => exact linked_uncaught_step runtime program state fetch read (handlers cls rfl) top

/-- A non-jump exit ends its production splice chain. Its new terminator
is the resolved substitution of the original terminator. -/
private theorem merged_terminal {source rewritten target : ssa.SsaFunction}
    {preds : alloc.vec.Vec U32} {rows : alloc.vec.Vec ssa.SsaBlock} {chains : Nat → List Nat}
    {aliases : Slice ssa.ValId}
    (before : Spliced source preds rows chains) (after : Spliced rewritten preds target.blocks chains)
    (rewrittenRows : RewrittenBlocks aliases source.blocks rewritten.blocks)
    {oldRow newRow : Nat} {site out : ssa.SsaBlock}
    (atSite : source.blocks.val[oldRow]? = some site) (atOut : target.blocks.val[newRow]? = some out)
    (member : oldRow ∈ chains newRow)
    (notJump : ∀ next args, site.term ≠ .Jump next args) :
    opt.ir.term_subst_uses site.term aliases = ok out.term := by
  obtain ⟨earlier, suffix, split⟩ := List.append_of_mem member
  have last : (chains newRow).getLast? = some oldRow := by
    cases suffix with
    | nil => rw [split]; simp
    | cons successor rest =>
      obtain ⟨block, target, args, atBlock, jump, _⟩ :=
        List.isChain_iff_forall_rel_of_append_cons_cons.mp (before.links newRow) split
      cases Option.some.inj (atBlock.symm.trans atSite)
      exact (notJump target args jump).elim
  rcases after.shape newRow out atOut with ⟨empty, _⟩ |
      ⟨rest, tailRow, tail, _, chain, lastOf, atTail, term, _⟩
  · simp [empty] at member
  rw [chain, lastOf] at last
  cases Option.some.inj last
  obtain ⟨updated, atUpdated, substituted⟩ := rewrittenRows.2 _ _ atSite
  cases Option.some.inj (atUpdated.symm.trans atTail)
  exact term ▸ substituted.term

/-- A covered canonical source execution and the two real links terminate
with the same return or uncaught exception. For a splicing merge the
output terminator is fetched from the last member of the actual chain,
using the production representative of its operand. -/
theorem ProductionMerge.canonical_exit (runtime : Runtime World) (build : ProductionMerge) [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf build.original]
    {link : Frontend.Linkage} {literals : Nat → List (Option FullVal)}
    {raw : LiftGuard.SourceProgram} {names : LiftSourceNames.ModuleNames} {foldSites : Point → Bool}
    {base oldRow : Nat} {sourceStart entry optimizedEntry endS endT : State World}
    {entryBlock site : ssa.SsaBlock} {register : ssa.ValId}
    {events : Trace} {value : FullVal} (exit : MergeExit)
    (projected : LiftSourceNames.projectModules link build.plan literals = some (raw, names))
    (agreement : LiftMixed.StatesAgree build.original build.lifted sourceStart entry)
    (coverage : LiftReverse.Coverage build.original runtime
      (LiftIndirect.foldClosureTails foldSites (LiftSourceNames.canonicalModules names raw))
      build.lifted sourceStart (some entry))
    (identity : build.target = build.source → entry = optimizedEntry ∧ endS = endT)
    (prefixRun : Steps (LiftSsaExt.step runtime build.lifted) entry events endS)
    (covered : ∀ (plan : MergeBlocks.Output build.source build.target build.count)
      (chains : Nat → List Nat) (rewritten : ssa.SsaFunction) (aliases : Slice ssa.ValId),
      opt.rewrite.apply_subst { build.source with blocks := plan.rows } plan.table.slice =
        ok (build.target, aliases) →
      Spliced build.source plan.preds plan.rows chains →
      Spliced rewritten plan.preds build.target.blocks chains →
      ∃ (optimizedEvents : Trace) (newRow : Nat) (out : ssa.SsaBlock),
        MergeTrace aliases entryBlock.params.val runtime build.lifted build.merged entry optimizedEntry
          events optimizedEvents endS endT ∧
        oldRow ∈ chains newRow ∧ build.target.blocks.val[newRow]? = some out ∧
        endT.frame.point =
          ⟨build.target.mod_atom.val, CoreToFullSsa.blockPc build.target base newRow + out.instrs.val.length⟩)
    (beforePlaced : CoreToFullSsa.ModuleFunctionAt build.original build.source base)
    (afterPlaced : CoreToFullSsa.ModuleFunctionAt build.optimized build.target base)
    (entryAt : build.source.blocks.val[0]? = some entryBlock)
    (atSite : build.source.blocks.val[oldRow]? = some site)
    (beforePoint : endS.frame.point =
      ⟨build.source.mod_atom.val, CoreToFullSsa.blockPc build.source base oldRow + site.instrs.val.length⟩)
    (matched : exit.matches register site.term)
    (read : (CoreToFullSsa.operand entryBlock.params.val register).read endS.frame.regs = some value)
    (topS : endS.stack = []) (topT : endT.stack = [])
    (uncaughtS : ∀ cls, exit = .uncaught cls → endS.frame.handlers = [])
    (uncaughtT : ∀ cls, exit = .uncaught cls → endT.frame.handlers = []) :
    lift_program_functions build.beam build.plan.ctx build.plan.literals =
      ok (.Ok build.original.functions, build.original.literals) ∧
    ∃ (sourceFuel liftFuel optimizedFuel : Nat) (sourceEvents optimizedEvents : Trace),
      TracedStep.run (LiftGuard.sourceStep runtime (LiftSourceNames.canonicalModules names raw))
        sourceFuel sourceStart = (sourceEvents, some (.inl (exit.final value))) ∧
      TracedStep.run (LiftSsaExt.step runtime build.lifted) liftFuel entry =
        (events ++ exit.events value, some (.inl (exit.final value))) ∧
      TracedStep.run (LiftSsaExt.step runtime build.merged) optimizedFuel optimizedEntry =
        (optimizedEvents ++ exit.events value, some (.inl (exit.final value))) ∧
      eraseInternalEvents (events ++ exit.events value) =
        eraseInternalEvents (optimizedEvents ++ exit.events value) ∧
      eraseInternalEvents sourceEvents = eraseInternalEvents (optimizedEvents ++ exit.events value) := by
  have sourceHead : build.source.blocks.val.head? = some entryBlock := by rwa [List.head?_eq_getElem?]
  have fetchBefore : build.lifted.fetch endS.frame.point =
      some (.reference (.control (exit.operation (CoreToFullSsa.operand entryBlock.params.val register)))) := by
    rw [beforePoint]
    exact linked_production_terminal build.linked (List.mem_of_getElem? build.selected)
      beforePlaced sourceHead atSite rfl (MergeExit.lower matched _ _ _)
  have leftDone := exit.step runtime fetchBefore read topS uncaughtS
  have replay : ∃ liftFuel optimizedFuel optimizedEvents,
      TracedStep.run (LiftSsaExt.step runtime build.lifted) liftFuel entry =
        (events ++ exit.events value, some (.inl (exit.final value))) ∧
      TracedStep.run (LiftSsaExt.step runtime build.merged) optimizedFuel optimizedEntry =
        (optimizedEvents ++ exit.events value, some (.inl (exit.final value))) ∧
      eraseInternalEvents (events ++ exit.events value) =
        eraseInternalEvents (optimizedEvents ++ exit.events value) := by
    by_cases splicing : 0#u32 < build.count
    · obtain ⟨plan, chains, rewritten, aliases, applied, _, originalChains, rewrittenRows, mergedChains⟩ :=
        merge_blocks_substituted_source build.mergedBlocks splicing
      obtain ⟨optimizedEvents, newRow, out, traced, member, outAt, pointAfter⟩ :=
        covered plan chains rewritten aliases applied originalChains mergedChains
      have substituted := merged_terminal originalChains mergedChains rewrittenRows atSite outAt member (MergeExit.no_jump matched)
      have outMatches := MergeExit.substituted matched substituted
      have stays := originalChains.entry_kept plan.predCounts (List.getElem?_eq_some_iff.mp entryAt).1
      obtain ⟨newEntry, _, atNewEntry, _, sameParams, _⟩ :=
        kept_row_prefix mergedChains rewrittenRows entryAt stays
      have targetHead : build.target.blocks.val.head? = some newEntry := by rwa [List.head?_eq_getElem?]
      have targetAt : build.optimized.functions.val[build.index.val]? = some build.target := by
        rw [build.writeback]
        exact alloc.vec.Vec.set_val_eq .. ▸ List.getElem?_set_self (List.getElem?_eq_some_iff.mp build.selected).1
      have fetchAfter := linked_production_terminal build.linkedOptimized (List.mem_of_getElem? targetAt)
        afterPlaced targetHead outAt rfl (MergeExit.lower outMatches _ base _)
      rw [sameParams, ← pointAfter] at fetchAfter
      obtain ⟨segments, related⟩ := traced.steps
      have rightRead := (related register).symm.trans read
      have rightDone := exit.step runtime fetchAfter rightRead topT uncaughtT
      obtain ⟨n, m, lifted, optimized, visible⟩ := segments.terminal leftDone rightDone rfl
      exact ⟨n, m, optimizedEvents, lifted, optimized, visible⟩
    · have same := merge_blocks_unchanged build.mergedBlocks splicing
      obtain ⟨initialEq, endEq⟩ := identity same
      have sameCore := compaction_identity_writeback build.selected build.writeback same
      have linkEq : build.lifted = build.merged :=
        Option.some.inj (build.linked.symm.trans (by rw [← sameCore]; exact build.linkedOptimized))
      have both : MergeSegment runtime build.lifted build.merged events events entry optimizedEntry endS endT := by
        rw [← linkEq, ← initialEq, ← endEq]
        exact ⟨prefixRun, prefixRun, rfl⟩
      have rightDone : LiftSsaExt.step runtime build.merged endT =
        .done (exit.events value) (exit.final value) := by
        rwa [← linkEq, ← endEq]
      obtain ⟨n, m, lifted, optimized, visible⟩ := both.terminal leftDone rightDone rfl
      exact ⟨n, m, events, lifted, optimized, visible⟩
  obtain ⟨liftFuel, optimizedFuel, optimizedEvents, lifted, optimized, visible⟩ := replay
  obtain ⟨sourceFuel, sourceEvents, source, same⟩ :=
    canonical_of_lifted_final runtime projected agreement coverage lifted
  exact ⟨build.function_rows, sourceFuel, liftFuel, optimizedFuel, sourceEvents, optimizedEvents,
    source, lifted, optimized, visible, same.trans visible⟩

end BeamcProofs.Sim.EndToEnd
