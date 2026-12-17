import BeamcProofs.Opt.Extracted.RemoveUnreachable
import BeamcProofs.Sim.BeamToSsa.LiftSsaExt

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.EndToEnd

open Aeneas Aeneas.Std BeamcCore.Opt Result
open Spec FullMachine
open BeamToSsa.LiftSsaExt
open BeamcProofs.Opt.Extracted
open ProgramSimulation (Steps)

variable {World : Type}

/-- A row coordinate uses a retained source block, its actual dense index,
and the unchanged offset into either block body or its terminator. -/
structure RetainedCoordinate {source target : ssa.SsaFunction}
    (layout : RemoveUnreachable.Layout source target) (base : Nat) (before after : Point) : Prop where
  mapped : ∃ (row : Nat) (dense : U32) (body : ssa.SsaBlock) (offset : Nat),
    source.blocks.val[row]? = some body ∧ offset ≤ body.instrs.val.length ∧
    layout.ids.val[row]? = some dense ∧ Reaches layout.graph row ∧
    before = ⟨source.mod_atom.val, CoreToFullSsa.blockPc source base row + offset⟩ ∧
    after = ⟨target.mod_atom.val, CoreToFullSsa.blockPc target base dense.val + offset⟩

/-- A continuing state keeps its registers, process, saved stack and
installed handlers. A newly caught exception may refer to the relocated
handler entry, with its slot, kind and payload intact. -/
structure CompactionState {source target : ssa.SsaFunction}
    (layout : RemoveUnreachable.Layout source target) (base : Nat)
    (before after : State World) : Prop where
  location : RetainedCoordinate layout base before.frame.point after.frame.point
  regs : after.frame.regs = before.frame.regs
  process : after.process = before.process
  stack : after.stack = before.stack
  handlers : after.frame.handlers = before.frame.handlers
  pending : after.frame.caught = before.frame.caught ∨
    ∃ old new exc, before.frame.caught = some (old, exc) ∧ after.frame.caught = some (new, exc) ∧
      new.kind = old.kind ∧ new.slot = old.slot ∧
      RetainedCoordinate layout base ⟨before.currentModule, old.target⟩ ⟨after.currentModule, new.target⟩

/-- A segment with the same ordered events between two related states.
Segments can contain different finite numbers of steps. -/
structure CompactionSegment (runtime : Runtime World) (before after : Program)
    (events : Trace) (s t s' t' : State World) : Prop where
  source : Steps (step runtime before) s events s'
  target : Steps (step runtime after) t events t'

theorem CompactionSegment.single {runtime : Runtime World} {before after : Program}
    {events : Trace} {s t s' t' : State World}
    (left : step runtime before s = .next events s')
    (right : step runtime after t = .next events t') :
    CompactionSegment runtime before after events s t s' t' :=
  ⟨by simpa only [List.append_nil] using Steps.next left (.refl s'),
   by simpa only [List.append_nil] using Steps.next right (.refl t')⟩

theorem CompactionSegment.append {runtime : Runtime World} {before after : Program}
    {leftEvents rightEvents : Trace} {s t s' t' s'' t'' : State World}
    (first : CompactionSegment runtime before after leftEvents s t s' t')
    (second : CompactionSegment runtime before after rightEvents s' t' s'' t'') :
    CompactionSegment runtime before after (leftEvents ++ rightEvents) s t s'' t'' :=
  ⟨first.source.append second.source, first.target.append second.target⟩

/-- Replay only the certified segments of a retained linked execution.
The state relation is required at every segment boundary. -/
inductive CompactionTrace {source target : ssa.SsaFunction}
    (layout : RemoveUnreachable.Layout source target) (base : Nat) (runtime : Runtime World)
    (before after : Program) : State World → State World → Trace → State World → State World → Prop where
  | refl {s t} (related : CompactionState layout base s t) :
    CompactionTrace layout base runtime before after s t [] s t
  | next {s t s' t' finish finish' first rest}
      (related : CompactionState layout base s t)
      (segment : CompactionSegment runtime before after first s t s' t')
      (suffix : CompactionTrace layout base runtime before after s' t' rest finish finish') :
    CompactionTrace layout base runtime before after s t (first ++ rest) finish finish'

theorem CompactionTrace.steps {source target : ssa.SsaFunction}
    {layout : RemoveUnreachable.Layout source target} {base : Nat} {runtime : Runtime World}
    {before after : Program} {s t s' t' : State World} {events : Trace}
    (path : CompactionTrace layout base runtime before after s t events s' t') :
    CompactionSegment runtime before after events s t s' t' ∧ CompactionState layout base s' t' := by
  induction path with
  | refl related => exact ⟨⟨Steps.refl _, Steps.refl _⟩, related⟩
  | next _ first _ ih => exact ⟨first.append ih.1, ih.2⟩

theorem CompactionTrace.append {source target : ssa.SsaFunction}
    {layout : RemoveUnreachable.Layout source target} {base : Nat} {runtime : Runtime World}
    {before after : Program} {s t mid mid' endS endT : State World} {first last : Trace}
    (initial : CompactionTrace layout base runtime before after s t first mid mid')
    (suffix : CompactionTrace layout base runtime before after mid mid' last endS endT) :
    CompactionTrace layout base runtime before after s t (first ++ last) endS endT := by
  induction initial with
  | refl _ => exact suffix
  | next agree segment _ ih =>
    simpa only [List.append_assoc] using CompactionTrace.next agree segment (ih suffix)

theorem run_after_compaction_prefix {machine : State World → TracedStep (State World)}
    {start finish : State World} {events : Trace}
    (steps : Steps machine start events finish) (remaining : Nat) :
    ∃ fuel, TracedStep.run machine fuel start =
      (events ++ (TracedStep.run machine remaining finish).1, (TracedStep.run machine remaining finish).2) := by
  induction steps with
  | refl => exact ⟨remaining, by simp⟩
  | next ran _ ih =>
    obtain ⟨fuel, complete⟩ := ih
    exact ⟨fuel + 1, by simp only [TracedStep.run, ran, complete, List.append_assoc]⟩

theorem CompactionSegment.terminal {runtime : Runtime World} {before after : Program}
    {prefixEvents last : Trace} {s t endS endT : State World} {final : Final}
    (prefixRun : CompactionSegment runtime before after prefixEvents s t endS endT)
    (left : step runtime before endS = .done last final) (right : step runtime after endT = .done last final) :
    ∃ fuelBefore fuelAfter,
      TracedStep.run (step runtime before) fuelBefore s = (prefixEvents ++ last, some (.inl final)) ∧
      TracedStep.run (step runtime after) fuelAfter t = (prefixEvents ++ last, some (.inl final)) := by
  obtain ⟨n, hn⟩ := run_after_compaction_prefix prefixRun.source 1
  obtain ⟨m, hm⟩ := run_after_compaction_prefix prefixRun.target 1
  exact ⟨n, m, by simpa [TracedStep.run, left] using hn, by simpa [TracedStep.run, right] using hm⟩

/-- Writing an unchanged function back to its production slot preserves
the complete program input to the linker. -/
theorem compaction_identity_writeback {before after : ssa.SsaProgram}
    {source target : ssa.SsaFunction} {index : Usize}
    (selected : before.functions.val[index.val]? = some source)
    (writeback : after = { before with functions := before.functions.set index target })
    (same : target = source) : after = before := by
  obtain ⟨inside, found⟩ := List.getElem?_eq_some_iff.mp selected
  have unchanged : before.functions.set index target = before.functions := by
    apply alloc.vec.Vec.ext
    rw [same, alloc.vec.Vec.set_val_eq, ← found, List.set_getElem_self inside]
  rw [writeback, unchanged]

/-- Select a run certificate using the actual result of the production
pass. In the changed case, each segment uses the retained layout.
The no-op case reuses the original linked execution. -/
theorem remove_unreachable_linked_trace {source target : ssa.SsaFunction}
    {beforeCore afterCore : ssa.SsaProgram} {externals : Exports}
    {before after : Program} {base : Nat} {index : Usize} (runtime : Runtime World)
    {s t endS endT : State World} {events : Trace}
    (run : opt.rewrite.remove_unreachable source = ok target)
    (linkedBefore : program (funIndex := none) beforeCore externals = some before)
    (linkedAfter : program (funIndex := none) afterCore externals = some after)
    (selected : beforeCore.functions.val[index.val]? = some source)
    (writeback : afterCore = { beforeCore with functions := beforeCore.functions.set index target })
    (identity : target = source → s = t ∧ endS = endT)
    (original : Steps (step runtime before) s events endS)
    (changed : ∀ layout : RemoveUnreachable.Layout source target,
      CompactionTrace layout base runtime before after s t events endS endT) :
    CompactionSegment runtime before after events s t endS endT := by
  rcases RemoveUnreachable.production_layout run with same | layout
  · obtain ⟨rfl, rfl⟩ := identity same
    have coreEq := compaction_identity_writeback selected writeback same
    rw [coreEq] at linkedAfter
    cases Option.some.inj (linkedBefore.symm.trans linkedAfter)
    exact ⟨original, original⟩
  · obtain ⟨layout⟩ := layout
    exact (changed layout).steps.1

end BeamcProofs.Sim.EndToEnd
