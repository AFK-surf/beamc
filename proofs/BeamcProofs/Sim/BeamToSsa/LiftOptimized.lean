import BeamcProofs.Sim.BeamToSsa.LiftInfinite
import BeamcProofs.Opt.FullPassSound.All12.ProductionStage
import BeamcProofs.Opt.Extracted.MergeBlocks

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimized

open Spec FullMachine LiftGuard LiftReverse LiftInfinite LiftInfiniteSteps
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Extracted.ProgramSimulation (Reachable Steps)
open Spec.Mach (LTS)
open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcCore.Lift.ssa.program (LiftPlan lift_prepare lift_program lift_planned lift_finish)

variable {World : Type} {worldMap : World → World}

private theorem merge_count_step {count next : U32} (increment : count + 1#u32 = ok next) :
    next.val = count.val + 1 := by
  have shape := UScalar.add_equiv count 1#u32
  rw [increment] at shape
  exact shape.2.1

private theorem merge_count_increases {preds : alloc.vec.Vec U32}
    {first last : alloc.vec.Vec ssa.SsaBlock × U32 × alloc.vec.Vec ssa.ValId}
    (history : MergeBlocks.History preds first last) : first.2.1.val ≤ last.2.1.val := by
  induction history with
  | refl => rfl
  | join past edit nonEntry incoming increment ih =>
    have next := merge_count_step increment
    dsimp at ih ⊢
    omega

private theorem merge_unchanged {preds : alloc.vec.Vec U32}
    {first last : alloc.vec.Vec ssa.SsaBlock × U32 × alloc.vec.Vec ssa.ValId}
    (history : MergeBlocks.History preds first last)
    (sameCount : first.2.1.val = last.2.1.val) : last = first := by
  cases history with
  | refl => rfl
  | join past edit nonEntry incoming increment =>
    have prior := merge_count_increases past
    have next := merge_count_step increment
    dsimp at sameCount prior
    omega

/-- A production merge history with count one has a single recorded splice. -/
theorem single_merge_history {preds : alloc.vec.Vec U32} {initial : alloc.vec.Vec ssa.ValId}
    {input : alloc.vec.Vec ssa.SsaBlock}
    {finish : alloc.vec.Vec ssa.SsaBlock × U32 × alloc.vec.Vec ssa.ValId}
    (history : MergeBlocks.History preds (input, 0#u32, initial) finish)
    (one : finish.2.1.val = 1) :
    ∃ a, ∃ edit : MergeBlocks.Join input finish.1 a initial finish.2.2,
      preds.val[edit.b.val]? = some 1#u32 := by
  cases history with
  | refl => cases one
  | @join before after prior final old new a priorHistory edit _ oneIncoming increment =>
    have add := merge_count_step increment
    change final.val = 1 at one
    have priorZero : prior.val = 0 := by omega
    have same := merge_unchanged priorHistory priorZero.symm
    obtain rfl := (Prod.mk.inj same).1
    obtain rfl := (Prod.mk.inj (Prod.mk.inj same).2).2
    exact ⟨a, edit, oneIncoming⟩

/-- Synchronization evidence for an actual edge-by-edge native run. A
selected group may contain more than one native edge. -/
structure NativeCuts {I : LTS} {abi : EventABI I.St World} {runtime : Runtime World}
    {reds : RedsBackend I.St} {costs machStep}
    (selected : EndToEnd.TraceSelection I abi runtime reds costs machStep)
    (native : EventState I.St World) (events : Nat → Trace) where
  states : Nat → EventState I.St World
  edge : ∀ n, EventEdge I abi runtime reds costs (states n) (events n) (states (n + 1))
  start : states 0 = native
  grouped : Nat → Trace
  cut : Nat → Nat
  zero : cut 0 = 0
  progress : ∀ n, cut n < cut (n + 1)
  group : ∀ n, selected.group (states (cut n)) (grouped n) (states (cut (n + 1)))
  partition : ∀ n, accumulated events (cut (n + 1)) =
    accumulated events (cut n) ++ grouped n

/-- A one-edge selection uses the native edge index itself as its cut. -/
def NativeCuts.ofEdges {I : LTS} {abi : EventABI I.St World} {runtime : Runtime World}
    {reds : RedsBackend I.St} {costs machStep}
    {selected : EndToEnd.TraceSelection I abi runtime reds costs machStep}
    {states : Nat → EventState I.St World} {events : Nat → Trace}
    (edge : ∀ n, EventEdge I abi runtime reds costs (states n) (events n) (states (n + 1)))
    (selectedEdge : ∀ n, selected.group (states n) (events n) (states (n + 1))) :
    NativeCuts selected (states 0) events where
  states := states
  edge := edge
  start := rfl
  grouped := events
  cut := id
  zero := rfl
  progress := Nat.lt_succ_self
  group := selectedEdge
  partition := fun _ => rfl

/-- The source label and the linked ABI prologue can run before the
first shared instruction site. Both paths retain their actual observations. -/
def EntryAlignment (core : ssa.SsaProgram) (runtime : Runtime World) (source : SourceProgram)
    (target : LiftSsaExt.Program) (beam abiEntry : State World) : Prop :=
  ∃ s t ns nt sourceEvents targetEvents,
    Segment (sourceStep runtime source) beam ns sourceEvents s ∧ eraseRuntimeEvents sourceEvents = [] ∧
    Segment (LiftSsaExt.step runtime target) abiEntry nt targetEvents t ∧ eraseRuntimeEvents targetEvents = [] ∧
    Nonempty (CoupledCoverage core runtime source target s t)

theorem EntryAlignment.atSite {core : ssa.SsaProgram} {runtime : Runtime World}
    {source : SourceProgram} {target : LiftSsaExt.Program} {s t : State World}
    (agreement : LiftMixed.StatesAgree core target s t)
    (coverage : Coverage core runtime source target s) :
    EntryAlignment core runtime source target s t :=
  ⟨s, t, 0, 0, [], [], .nil _, rfl, .nil _, rfl, ⟨coverage.restrict.couple agreement⟩⟩

/-- Reachability along a deterministic finite path ending in a return
is bounded by the supplied sequence of actual machine steps. -/
theorem reachable_index {World : Type} {step : State World → TracedStep (State World)}
    {states : Nat → State World} {last : Nat}
    (continues : ∀ i < last, ∃ events, step (states i) = .next events (states (i + 1)))
    (stops : ∃ trace final, step (states last) = .done trace final)
    {i : Nat} (bound : i ≤ last) {s : State World} (reached : Reachable step (states i) s) :
    ∃ j, i ≤ j ∧ j ≤ last ∧ s = states j := by
  have follows {a b : State World} {trace : Trace} (path : Steps step a trace b) :
      ∀ n ≤ last, a = states n → ∃ j, n ≤ j ∧ j ≤ last ∧ b = states j := by
    induction path with
    | refl => exact fun n hn same => ⟨n, Nat.le_refl _, hn, same⟩
    | next next _ ih =>
      intro n hn same
      rw [same] at next
      by_cases before : n < last
      · obtain ⟨_, take⟩ := continues n before
        rw [take] at next
        obtain ⟨_, atNext⟩ := TracedStep.next.inj next
        obtain ⟨j, lower, upper, atEnd⟩ := ih (n + 1) (by omega) atNext.symm
        exact ⟨j, by omega, upper, atEnd⟩
      · obtain rfl : n = last := by omega
        obtain ⟨_, _, stop⟩ := stops
        rw [stop] at next
        cases next
  obtain ⟨_, path⟩ := reached
  exact follows path i bound rfl

/-- Both production lifters supply the same SSA input to the verified
optimizer pipeline. The pipeline aligns the actual exported entry points
before the selected native execution is compared to raw BEAM observations. -/
theorem production_optimized_native_refines_raw
    {I : LTS} {abi : EventABI I.St World} {runtime : Runtime World}
    {reds : RedsBackend I.St} {costs} {target : LiftSsaExt.Program} {optimized : FullSsa.Program}
    {prog : BeamcCore.Lift.beam.BeamProgram} {plan : LiftPlan}
    {planned : alloc.vec.Vec ssa.SsaFunction} {locals : alloc.vec.Vec (alloc.vec.Vec ssa.LitNode)}
    {seq parallel : ssa.SsaProgram} {external : Exports}
    {link : Frontend.Linkage} {literals : Nat → List (Option FullVal)} {raw : SourceProgram}
    {names : LiftSourceNames.ModuleNames} {foldSites : Point → Bool}
    {layout : SsaToMach.FullTrace.Placement} {entry : State World}
    {contract : ProgramPassContract} {call : ExportedCall}
    {sourcePoint targetPoint : Point} {process : Process World}
    (prepared : lift_prepare prog = ok (.Ok plan))
    (poolFits : plan.literals.val.length < 2 ^ 32)
    (sequential : lift_program prog = ok (.Ok seq))
    (finished : lift_finish plan planned locals = ok (.Ok parallel))
    (plannedLift : ∀ (i : Usize) f localLits,
      planned.val[i.val]? = some f → locals.val[i.val]? = some localLits →
        lift_planned plan i = ok (.Ok (f, localLits)))
    (projectedSSA : LiftSsaExt.program seq external = some target)
    (projectedSource : LiftSourceNames.projectModules link plan literals = some (raw, names))
    (pipeline : ProductionPipeline contract (LiftVertical.project target) optimized)
    (valid : contract runtime) (runtimeLinked : (LiftVertical.project target).RuntimeLinked runtime)
    (validCall : call.ValidFor (LiftVertical.project target))
    (sourceExport : call.entry (LiftVertical.project target) = some sourcePoint)
    (targetExport : call.entry optimized = some targetPoint)
    (selected : EndToEnd.TraceSelection I abi runtime reds costs
      (SsaToMach.FullTrace.step runtime optimized layout))
    {native} (initial : selected.represents (State.initial targetPoint process call.args) native)
    (representable : LiftVertical.Representable target)
    (aligned : EntryAlignment seq runtime
      (LiftIndirect.foldClosureTails foldSites (LiftSourceNames.canonicalModules names raw)) target
      (LiftRename.stateWith (LiftRename.forward names) worldMap entry)
      (State.initial sourcePoint process call.args))
    (compatible : LiftRename.EncodingCompatible (LiftRename.forward names) runtime worldMap)
    (covered : ∀ s, Reachable (sourceStep runtime raw) entry s →
      ∀ ins, raw.fetch s.frame.point = some ins → LiftRename.SiteCondition names runtime s ins worldMap) :
    seq = parallel ∧ LiftSsaExt.program parallel external = some target ∧
      LiftRename.RenamedObservableRefines names
        (EndToEnd.SelectedTrace selected.group selected.stops native)
        (fun events => ∃ fuel, (TracedStep.run (sourceStep runtime raw) fuel entry).1 = events) ∧
      ∀ (events : Nat → Trace), NativeCuts selected native events →
        ∃ rawStates rawEvents, InfiniteRun (sourceStep runtime raw) entry rawStates rawEvents ∧
          ∀ visible, VisiblePrefix events visible ↔
            ∃ original, VisiblePrefix rawEvents original ∧
              LiftRename.trace (LiftRename.forward names) original = visible := by
  have same := LiftProgram.sequential_parallel_of_related prepared poolFits sequential finished plannedLift
  have checked := pipeline.sound runtime valid
  have finite := checked.finite runtimeLinked call process validCall targetExport sourceExport
  have infinite := checked.infinite runtimeLinked call process validCall targetExport sourceExport
  let pre := State.initial sourcePoint process call.args
  let canonical := LiftSourceNames.canonicalModules names raw
  let renamed := LiftRename.stateWith (LiftRename.forward names) worldMap entry
  obtain ⟨s, t, _, _, _, _, sourcePrefix, sourceQuiet, targetPrefix, targetQuiet, ⟨coverage⟩⟩ := aligned
  refine ⟨same, same ▸ projectedSSA, ?_, ?_⟩
  · have nativeToOptimized :=
      ObservableTraceRefines.of_externalTraceRefines (EndToEnd.selected_backend_trace selected initial)
    have toLinked : ObservableTraceRefines (executionTraces runtime (LiftVertical.project target) pre)
        (LiftVertical.executionTraces runtime target pre) := by
      rw [LiftVertical.traces_project representable]
      exact fun _ seen => seen
    have tail : ObservableTraceRefines _ (fun tr =>
        ∃ fuel, (TracedStep.run (sourceStep runtime canonical) fuel renamed).1 = tr) :=
      LiftTailSource.folded_trace_refines (selected := foldSites) renamed
    have enter := (silent_segment_observations targetPrefix targetQuiet).1
    have leave := (silent_segment_observations sourcePrefix sourceQuiet).2
    have canonTraces := nativeToOptimized.trans
      (finite.trans (toLinked.trans (enter.trans ((folded_refines_coupled coverage).trans (leave.trans tail)))))
    exact fun visible ran =>
      (LiftRename.production_rename_traces projectedSource compatible covered visible).mp
        (canonTraces visible ran)
  · intro events cuts
    obtain ⟨optimizedStates, optimizedEvents, optimizedRun, nativePrefixes⟩ :=
      from_native_cuts_standard selected initial cuts.states events cuts.grouped cuts.cut
        cuts.start cuts.zero cuts.progress cuts.group cuts.partition
    obtain ⟨preStates, preEvents, preRun, optPrefixes⟩ := infinite _ _ optimizedRun
    have linkedRun : InfiniteRun (LiftSsaExt.step runtime target) pre preStates preEvents :=
      ⟨preRun.1, fun n => (LiftVertical.step_project representable runtime _).trans (preRun.2 n)⟩
    obtain ⟨_, _, linkedBody, targetPrefixes⟩ := infinite_after_silent targetPrefix targetQuiet linkedRun
    obtain ⟨_, _, foldedBody, frontPrefixes⟩ := from_linked_ssa_coupled coverage _ _ linkedBody
    obtain ⟨_, _, foldedRun, sourcePrefixes⟩ := infinite_prepend_silent sourcePrefix sourceQuiet foldedBody
    obtain ⟨_, _, canonicalRun, tailPrefixes⟩ := from_folded_source (selected := foldSites) renamed _ _ foldedRun
    obtain ⟨rawStates, rawEvents, rawRun, rawPrefixes⟩ :=
      LiftRename.canonical_infinite compatible
        (fun m => (LiftSourceNames.project_names_unambiguous projectedSource m).2) covered canonicalRun
    exact ⟨rawStates, rawEvents, rawRun, fun visible =>
      (nativePrefixes visible).symm.trans ((optPrefixes visible).symm.trans
        ((targetPrefixes visible).trans ((frontPrefixes visible).symm.trans
          ((sourcePrefixes visible).symm.trans ((tailPrefixes visible).symm.trans (rawPrefixes visible))))))⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimized
