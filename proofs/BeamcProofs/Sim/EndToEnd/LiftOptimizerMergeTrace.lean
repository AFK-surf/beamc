import Batteries.Tactic.OpenPrivate
import BeamcProofs.Opt.Extracted.MergeBlocksSubstituted
import BeamcProofs.Sim.EndToEnd.LiftOptimizerCompactionSites
import BeamcProofs.Sim.EndToEnd.LiftOptimizerMergeSites

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.EndToEnd

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine
open BeamToSsa.LiftSsaExt
open BeamcProofs.Opt.Extracted
open MergeBlocksEntry
open ProgramSimulation (Steps)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)

open private linked_return_value from BeamcProofs.Sim.EndToEnd.LiftOptimizerCompactionSites

variable {World : Type}

theorem MergeSegment.append {runtime : Runtime World} {before after : Program}
    {s t s' t' s'' t'' : State World} {left right suffixLeft suffixRight : Trace}
    (first : MergeSegment runtime before after left right s t s' t')
    (second : MergeSegment runtime before after suffixLeft suffixRight s' t' s'' t'') :
    MergeSegment runtime before after (left ++ suffixLeft) (right ++ suffixRight) s t s'' t'' := by
  refine ⟨first.source.append second.source, first.target.append second.target, ?_⟩
  rw [eraseInternalEvents_append, eraseInternalEvents_append, first.visible, second.visible]

/-- In the fused TRY layout only the source executes the trampoline.
Its edge writes the original block parameters before either reader consumes
the exception. The target already reads their resolved representatives. -/
theorem MergeSegment.fused_try_landing (runtime : Runtime World) {before after : Program}
    {s t : State World} {aliases : Slice ssa.ValId} {entry : List ssa.ValId} {edge : FullSsa.Edge}
    {bindings : List (Nat × FullVal)} {slots : List Nat} {oldHandler newHandler : Handler}
    {exception : Exception}
    (atJump : before.fetch s.frame.point =
      some (.reference (.control (.condBr (.constant (.bool true)) edge edge))))
    (read : edge.arguments.mapM (fun (dst, operand) => (operand.read s.frame.regs).map (dst, ·)) = some bindings)
    (left : before.fetch ⟨s.currentModule, edge.target⟩ = some (.landing .tryHandler slots))
    (right : after.fetch t.frame.point = some (.landing .tryHandler slots))
    (oldPending : s.frame.caught = some (oldHandler, exception))
    (newPending : t.frame.caught = some (newHandler, exception))
    (oldKind : oldHandler.kind = .tryHandler) (newKind : newHandler.kind = .tryHandler)
    (agree : RewriteSubst.Values aliases entry entry
      (bindings.foldl (fun regs (dst, value) => regs.write dst value) s.frame.regs) t.frame.regs)
    (paired : MergeWriteSlots aliases entry slots)
    (arity : slots.length = (landingValues runtime .tryHandler exception).length) :
    ∃ events s' t', MergeSegment runtime before after events [] s t s' t' ∧
      RewriteSubst.Values aliases entry entry s'.frame.regs t'.frame.regs ∧
      s'.frame.caught = none ∧ t'.frame.caught = none := by
  obtain ⟨events, atReader, prefixRun, regs, pending, point⟩ :=
    MergeSegment.hidden_jump (before := before) (after := after) (t := t) runtime atJump read
  have sourceCode : before.fetch atReader.frame.point = some (.landing .tryHandler slots) := by
    rwa [point]
  have sourcePending : atReader.frame.caught = some (oldHandler, exception) := pending.trans oldPending
  have bound : RewriteSubst.Values aliases entry entry atReader.frame.regs t.frame.regs := regs ▸ agree
  obtain ⟨s', t', landed, values, caughtS, caughtT⟩ :=
    MergeSegment.landing runtime sourceCode right sourcePending newPending oldKind newKind bound paired arity
  exact ⟨events, s', t', by simpa only [List.append_nil] using prefixRun.append landed, values, caughtS, caughtT⟩

/-- Compose certified linked segments and retain the resolved value relation
at the endpoint. A segment can include a source-only jump that defines
forwarded parameters before the two frames can be compared. -/
inductive MergeTrace (aliases : Slice ssa.ValId) (entry : List ssa.ValId) (runtime : Runtime World)
    (before after : Program) : State World → State World → Trace → Trace → State World → State World → Prop where
  | refl {s t} (related : RewriteSubst.Values aliases entry entry s.frame.regs t.frame.regs) :
    MergeTrace aliases entry runtime before after s t [] [] s t
  | next {s t s' t' endS endT left right restLeft restRight}
      (segment : MergeSegment runtime before after left right s t s' t')
      (suffix : MergeTrace aliases entry runtime before after s' t' restLeft restRight endS endT) :
    MergeTrace aliases entry runtime before after s t (left ++ restLeft) (right ++ restRight) endS endT

theorem MergeTrace.steps {aliases : Slice ssa.ValId} {entry : List ssa.ValId}
    {runtime : Runtime World} {before after : Program} {s t endS endT : State World} {left right : Trace}
    (run : MergeTrace aliases entry runtime before after s t left right endS endT) :
    MergeSegment runtime before after left right s t endS endT ∧
      RewriteSubst.Values aliases entry entry endS.frame.regs endT.frame.regs := by
  induction run with
  | refl related => exact ⟨⟨Steps.refl _, Steps.refl _, rfl⟩, related⟩
  | next segment _ ih => exact ⟨segment.append ih.1, ih.2⟩

theorem MergeTrace.append {aliases : Slice ssa.ValId} {entry : List ssa.ValId}
    {runtime : Runtime World} {before after : Program} {s t midS midT endS endT : State World}
    {left right restLeft restRight : Trace}
    (first : MergeTrace aliases entry runtime before after s t left right midS midT)
    (second : MergeTrace aliases entry runtime before after midS midT restLeft restRight endS endT) :
    MergeTrace aliases entry runtime before after s t (left ++ restLeft) (right ++ restRight) endS endT := by
  induction first with
  | refl _ => exact second
  | next segment _ ih =>
    simpa only [List.append_assoc] using MergeTrace.next segment (ih second)

theorem MergeSegment.terminal {runtime : Runtime World} {before after : Program}
    {s t endS endT : State World} {left right eventsS eventsT : Trace} {final : Final}
    (beforeDone : step runtime before endS = .done eventsS final)
    (afterDone : step runtime after endT = .done eventsT final)
    (finalVisible : eraseInternalEvents eventsS = eraseInternalEvents eventsT)
    (prefixRun : MergeSegment runtime before after left right s t endS endT) :
    ∃ beforeFuel afterFuel,
      TracedStep.run (step runtime before) beforeFuel s =
        (left ++ eventsS, some (.inl final)) ∧
      TracedStep.run (step runtime after) afterFuel t =
        (right ++ eventsT, some (.inl final)) ∧
      eraseInternalEvents (left ++ eventsS) = eraseInternalEvents (right ++ eventsT) := by
  obtain ⟨n, hn⟩ := run_after_compaction_prefix prefixRun.source 1
  obtain ⟨m, hm⟩ := run_after_compaction_prefix prefixRun.target 1
  refine ⟨n, m, by simpa [TracedStep.run, beforeDone] using hn,
    by simpa [TracedStep.run, afterDone] using hm, ?_⟩
  rw [eraseInternalEvents_append, eraseInternalEvents_append, prefixRun.visible, finalVisible]

/-- Replay a certified source prefix and its linked optimized counterpart.
The unchanged production branch reuses the original prefix verbatim. -/
theorem merge_blocks_linked_trace {source target : ssa.SsaFunction} {count : U32} {index : Usize}
    {beforeCore afterCore : ssa.SsaProgram} {external : Exports} {before after : Program}
    (runtime : Runtime World) {s t endS endT : State World} {events : Trace} {entry : List ssa.ValId}
    (run : opt.rewrite.merge_blocks source = ok (count, target))
    (linkBefore : program (funIndex := none) beforeCore external = some before) (linkAfter : program (funIndex := none) afterCore external = some after)
    (selected : beforeCore.functions.val[index.val]? = some source)
    (writeback : afterCore = { beforeCore with functions := beforeCore.functions.set index target })
    (identity : target = source → s = t ∧ endS = endT)
    (original : Steps (step runtime before) s events endS)
    (covered : ∀ (plan : MergeBlocks.Output source target count) aliases,
      opt.rewrite.apply_subst { source with blocks := plan.rows } plan.table.slice = ok (target, aliases) →
      ∃ afterEvents, MergeTrace aliases entry runtime before after s t events afterEvents endS endT) :
    ∃ afterEvents, MergeSegment runtime before after events afterEvents s t endS endT := by
  by_cases spliced : 0#u32 < count
  · obtain ⟨plan, _, _, aliases, applied, _⟩ := merge_blocks_substituted_source run spliced
    obtain ⟨afterEvents, segments⟩ := covered plan aliases applied
    exact ⟨afterEvents, segments.steps.1⟩
  · have unchanged := merge_blocks_unchanged run spliced
    obtain ⟨rfl, rfl⟩ := identity unchanged
    have sameCore := compaction_identity_writeback selected writeback unchanged
    rw [sameCore] at linkAfter
    cases Option.some.inj (linkBefore.symm.trans linkAfter)
    exact ⟨events, ⟨original, original, rfl⟩⟩

/-- A covered linked run through production block merging returns the
same value on both layouts. The optimized return reads the representative
of the source result in the resolved table of that exact pass. -/
theorem merge_blocks_linked_return {source target : ssa.SsaFunction} {count : U32} {index : Usize}
    {beforeCore afterCore : ssa.SsaProgram} {external : Exports} {before after : Program}
    (runtime : Runtime World) {s t endS endT : State World} {events : Trace}
    {entry : List ssa.ValId} {result : ssa.ValId} {value : FullVal}
    (run : opt.rewrite.merge_blocks source = ok (count, target))
    (linkBefore : program (funIndex := none) beforeCore external = some before) (linkAfter : program (funIndex := none) afterCore external = some after)
    (selected : beforeCore.functions.val[index.val]? = some source)
    (writeback : afterCore = { beforeCore with functions := beforeCore.functions.set index target })
    (identity : target = source → s = t ∧ endS = endT)
    (original : Steps (step runtime before) s events endS)
    (leftReturn : before.fetch endS.frame.point =
      some (.reference (.control (.retMany [CoreToFullSsa.operand entry result]))))
    (reads : (CoreToFullSsa.operand entry result).read endS.frame.regs = some value)
    (leftTop : endS.stack = []) (rightTop : endT.stack = [])
    (covered : ∀ (plan : MergeBlocks.Output source target count) aliases,
      opt.rewrite.apply_subst { source with blocks := plan.rows } plan.table.slice = ok (target, aliases) →
      ∃ afterEvents, MergeTrace aliases entry runtime before after s t events afterEvents endS endT ∧
        after.fetch endT.frame.point = some (.reference (.control
          (.retMany [CoreToFullSsa.operand entry (aliases.val[result.val]?.getD result)])))) :
    ∃ leftFuel rightFuel afterEvents,
      TracedStep.run (step runtime before) leftFuel s =
        (events ++ [.evReturn value], some (.inl (.returned value))) ∧
      TracedStep.run (step runtime after) rightFuel t =
        (afterEvents ++ [.evReturn value], some (.inl (.returned value))) ∧
      eraseInternalEvents events = eraseInternalEvents afterEvents := by
  have leftDone := linked_return_value runtime (.singleton _) leftReturn reads leftTop
  by_cases spliced : 0#u32 < count
  · obtain ⟨plan, _, _, aliases, applied, _⟩ := merge_blocks_substituted_source run spliced
    obtain ⟨afterEvents, segments, rightReturn⟩ := covered plan aliases applied
    obtain ⟨prefixRun, related⟩ := segments.steps
    have afterRead := (related result).symm.trans reads
    have rightDone := linked_return_value runtime (.singleton _) rightReturn afterRead rightTop
    obtain ⟨n, m, hleft, hright, _⟩ := prefixRun.terminal leftDone rightDone rfl
    exact ⟨n, m, afterEvents, hleft, hright, prefixRun.visible⟩
  · have unchanged := merge_blocks_unchanged run spliced
    obtain ⟨rfl, rfl⟩ := identity unchanged
    have sameCore := compaction_identity_writeback selected writeback unchanged
    rw [sameCore] at linkAfter
    cases Option.some.inj (linkBefore.symm.trans linkAfter)
    obtain ⟨n, finished⟩ := run_after_compaction_prefix original 1
    have complete := show TracedStep.run (step runtime before) n s =
        (events ++ [.evReturn value], some (.inl (.returned value))) by
      simpa [TracedStep.run, leftDone] using finished
    exact ⟨n, n, events, complete, complete, rfl⟩

end BeamcProofs.Sim.EndToEnd
