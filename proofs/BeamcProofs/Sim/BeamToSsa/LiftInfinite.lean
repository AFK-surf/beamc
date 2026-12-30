import BeamcProofs.Sim.BeamToSsa.LiftReverse
import BeamcProofs.Sim.BeamToSsa.LiftInfiniteSteps
import BeamcProofs.Sim.BeamToSsa.LiftRenameTrace

namespace BeamcProofs.Sim.BeamToSsa.LiftInfinite

open Spec FullMachine LiftGuard LiftReverse LiftInfiniteSteps
open BeamcProofs.Opt.Extracted.ProgramSimulation (Steps Reachable)
open BeamcProofs.Opt.FullPassSound
open BeamcCore.Opt
open Spec.Mach (LTS)
open Aeneas Aeneas.Std Result
open BeamcCore.Lift.ssa.program (LiftPlan lift_prepare lift_program lift_planned lift_finish)

variable {World : Type} {worldMap : World → World}

private theorem StopSite.no_infinite {runtime : Runtime World} {target : LiftSsaExt.Program}
    {t : State World} {result : TracedStep (State World)}
    (stop : StopSite runtime target t result) : ¬ RunsForever (LiftSsaExt.step runtime target) t := by
  intro infinite
  cases stop with
  | stuck setup quiet endpoint | done setup quiet endpoint _ | blocked setup quiet endpoint _ =>
    obtain ⟨_, path⟩ := segment setup
    obtain ⟨_, _, next⟩ := (infinite.after_segment path).next
    rw [endpoint] at next
    cases next

private theorem source_continues {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : SourceProgram} {target : LiftSsaExt.Program} {entry linkedEntry s t : State World}
    (covered : CoupledCoverage core runtime source target entry linkedEntry)
    (reached : Reachable (sourceStep runtime source) entry s)
    (targetReached : Reachable (LiftSsaExt.step runtime target) linkedEntry t) (related : covered.related s t)
    (infinite : RunsForever (LiftSsaExt.step runtime target) t) :
    ∃ events next, sourceStep runtime source s = .next events next := by
  by_contra absent
  exact StopSite.no_infinite (covered.stops s t reached targetReached related
    (fun events next takes => absent ⟨events, next, takes⟩)) infinite

/-- An infinite linked SSA execution cannot reach a covered source stop.
In the forward simulation each source-only step decreases the source
rank. Thus the reconstructed source and SSA runs agree on prefix cuts
even when the visible stream stops growing. -/
theorem from_linked_ssa_coupled {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : SourceProgram} {target : LiftSsaExt.Program} {s t : State World}
    (covered : CoupledCoverage core runtime source target s t) :
    InfiniteTraceRefinesAt (LiftSsaExt.step runtime target) (sourceStep runtime source) t s := by
  intro targetStates targetEvents targetRun
  let related (u v : State World) :=
    Reachable (sourceStep runtime source) s u ∧
      Reachable (LiftSsaExt.step runtime target) t v ∧ covered.related u v ∧
      RunsForever (LiftSsaExt.step runtime target) v
  have progress {u v : State World} {events : Trace} {next : State World}
      (rel : related u v) (takes : sourceStep runtime source u = .next events next) :
      ∃ n raw after, Segment (LiftSsaExt.step runtime target) v n raw after ∧ related next after ∧
        eraseInternalEvents raw = eraseInternalEvents events ∧
        (n = 0 → sourceRank source next < sourceRank source u) := by
    obtain ⟨raw, after, observed, span, agrees⟩ :=
      covered.continuing u v next events rel.1 rel.2.1 rel.2.2.1 takes
    obtain ⟨length, path, stutters, _⟩ := Coverage.atomic span
    have reached : Reachable (sourceStep runtime source) s next := by
      apply rel.1.extend (trace := events)
      simpa only [List.append_nil] using Steps.next takes (.refl next)
    exact ⟨length, raw, after, path, ⟨reached, rel.2.1.extend observed.runs.2, agrees, rel.2.2.2.after_segment path⟩,
      (observed_eq observed).symm,
      fun zero => Coverage.stutters (stutters zero)⟩
  let sim : StutteringSimulation (sourceStep runtime source) (LiftSsaExt.step runtime target) :=
    { related := related
      rank := fun u _ => sourceRank source u
      continuing := by
        intro _ _ rel _ _ takes
        exact progress rel takes
      finished := by
        intro u v rel events final halt
        obtain ⟨_, _, takes⟩ := source_continues covered rel.1 rel.2.1 rel.2.2.1 rel.2.2.2
        rw [halt] at takes
        cases takes
      suspended := by
        intro u v rel events next halt
        obtain ⟨_, _, takes⟩ := source_continues covered rel.1 rel.2.1 rel.2.2.1 rel.2.2.2
        rw [halt] at takes
        cases takes }
  have start : related s t := ⟨⟨[], .refl _⟩, ⟨[], .refl _⟩, covered.initial, ⟨_, _, targetRun⟩⟩
  have sourceRun : RunsForever (sourceStep runtime source) s :=
    of_progress (ready := fun u => ∃ v, related u v) ⟨t, start⟩ (by
      rintro u ⟨v, rel⟩
      obtain ⟨events, next, takes⟩ := source_continues covered rel.1 rel.2.1 rel.2.2.1 rel.2.2.2
      obtain ⟨_, _, after, _, nextRelated, _, _⟩ := progress rel takes
      exact ⟨events, next, takes, after, nextRelated⟩)
  obtain ⟨sourceStates, sourceEvents, sourceInfinite⟩ := sourceRun
  obtain ⟨_, _, ssaRun, traces⟩ := sim.infinite start sourceInfinite
  rw [deterministic ssaRun targetRun] at traces
  exact ⟨sourceStates, sourceEvents, sourceInfinite, fun _ => (traces _).symm⟩

theorem from_linked_ssa_reachable {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : SourceProgram} {target : LiftSsaExt.Program} {s t : State World}
    (covered : Coverage core runtime source target s (some t)) (initial : LiftMixed.StatesAgree core target s t) :
    InfiniteTraceRefinesAt (LiftSsaExt.step runtime target) (sourceStep runtime source) t s :=
  from_linked_ssa_coupled (covered.couple initial)

theorem from_linked_ssa {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : SourceProgram} {target : LiftSsaExt.Program} {s t : State World}
    (covered : Coverage core runtime source target s) (initial : LiftMixed.StatesAgree core target s t) :
    InfiniteTraceRefinesAt (LiftSsaExt.step runtime target) (sourceStep runtime source) t s :=
  from_linked_ssa_reachable covered.restrict initial

/-- Each continuing folded instruction executes a nonempty original
segment, including a return through erased forwarding frames. -/
theorem from_folded_source {runtime : Runtime World} {source : SourceProgram}
    {selected : Point → Bool} (entry : State World) :
    InfiniteTraceRefines (sourceStep runtime (LiftIndirect.foldClosureTails selected source))
      (sourceStep runtime source) entry := by
  let sim : StutteringSimulation (sourceStep runtime (LiftIndirect.foldClosureTails selected source))
      (sourceStep runtime source) :=
    { related := fun folded raw => LiftTailSource.States source raw folded
      rank := fun _ _ => 0
      continuing := by
        intro folded raw related events after takes
        have matched := LiftTailSource.match_folded_progress (runtime := runtime) (selected := selected) related
        rw [takes] at matched
        obtain ⟨n, tr, finish, path, same, pair⟩ := matched
        exact ⟨n + 1, tr, finish, path, pair, same, fun zero => by omega⟩
      finished := by
        intro folded raw related events final stops
        have matched := LiftTailSource.match_folded_progress (runtime := runtime) (selected := selected) related
        rw [stops] at matched
        obtain ⟨before, last, ready, path, step, same⟩ := matched
        obtain ⟨n, exactPath⟩ := segment path
        exact ⟨n, before, last, ready, exactPath, step, same⟩
      suspended := by
        intro folded raw related events after stops
        have matched := LiftTailSource.match_folded_progress (runtime := runtime) (selected := selected) related
        rw [stops] at matched
        obtain ⟨before, last, ready, next, path, step, same, pair⟩ := matched
        obtain ⟨n, exactPath⟩ := segment path
        exact ⟨n, before, last, ready, next, exactPath, step, pair, same⟩ }
  intro _ _ run
  exact sim.infinite (LiftTailSource.States.refl source entry) run

/-- Execute an infinite sequence of selected native groups in standard SSA.
The certificate relates actual native paths at their group boundaries. -/
theorem from_selected_standard {I : LTS} {abi : EventABI I.St World} {runtime : Runtime World}
    {reds : RedsBackend I.St} {costs} {program : FullSsa.Program}
    {layout : SsaToMach.FullTrace.Placement} {entry : State World}
    (selected : EndToEnd.TraceSelection I abi runtime reds costs
      (SsaToMach.FullTrace.step runtime program layout))
    {native} (initial : selected.represents entry native)
    (states : Nat → EventState I.St World) (events : Nat → Trace)
    (start : states 0 = native)
    (groups : ∀ n, selected.group (states n) (events n) (states (n + 1))) :
    ∃ ssaStates ssaEvents, InfiniteRun (FullSsa.step runtime program) entry ssaStates ssaEvents ∧
      ∀ visible, VisiblePrefix ssaEvents visible ↔ VisiblePrefix events visible := by
  let step := FullSsa.step runtime program
  let Related (n : Nat) := {s : State World // selected.represents s (states n)}
  let choose (n : Nat) (current : Related n) :
      {result : Trace × Related (n + 1) //
        step current.1 = .next result.1 result.2.1 ∧
          eraseInternalEvents result.1 = eraseInternalEvents (events n)} :=
    Classical.choice (by
      obtain ⟨after, tr, advances, next, same⟩ :=
        selected.step _ _ _ _ current.2 (groups n)
      refine ⟨⟨(tr, ⟨after, next⟩), ?_, ?_⟩⟩
      · change FullSsa.step runtime program current.1 = _
        rw [← SsaToMach.FullTrace.step_correct]
        exact advances
      · simpa only [eraseInternalEvents_eraseYields] using (congrArg eraseInternalEvents same).symm)
  let ssa : (n : Nat) → Related n :=
    Nat.rec ⟨entry, start.symm ▸ initial⟩ (fun n prev => (choose n prev).1.2)
  refine ⟨fun n => (ssa n).1, fun n => (choose n (ssa n)).1.1,
    ⟨rfl, fun n => (choose n (ssa n)).2.1⟩, ?_⟩
  exact visible_prefix_congr (fun n => (choose n (ssa n)).2.2)

/-- Execute an infinite sequence of selected native groups in linked SSA.
The certificate relates actual native paths at their group boundaries. -/
theorem from_selected_native {I : LTS} {abi : EventABI I.St World} {runtime : Runtime World}
    {reds : RedsBackend I.St} {costs} {target : LiftSsaExt.Program}
    {layout : SsaToMach.FullTrace.Placement} {entry : State World}
    (representable : LiftVertical.Representable target)
    (selected : EndToEnd.TraceSelection I abi runtime reds costs
      (SsaToMach.FullTrace.step runtime (LiftVertical.project target) layout))
    {native} (initial : selected.represents entry native)
    (states : Nat → EventState I.St World) (events : Nat → Trace)
    (start : states 0 = native)
    (groups : ∀ n, selected.group (states n) (events n) (states (n + 1))) :
    ∃ ssaStates ssaEvents, InfiniteRun (LiftSsaExt.step runtime target) entry ssaStates ssaEvents ∧
      ∀ visible, VisiblePrefix ssaEvents visible ↔ VisiblePrefix events visible := by
  obtain ⟨ssaStates, ssaEvents, ran, prefixes⟩ :=
    from_selected_standard selected initial states events start groups
  exact ⟨ssaStates, ssaEvents, ⟨ran.1, fun n =>
    (LiftVertical.step_project representable runtime _).trans (ran.2 n)⟩, prefixes⟩

/-- The first part of the native bridge, at actual group cuts, taken
directly in standard SSA so an optimizer can choose its own output program. -/
theorem from_native_cuts_standard {I : LTS} {abi : EventABI I.St World} {runtime : Runtime World}
    {reds : RedsBackend I.St} {costs} {program : FullSsa.Program}
    {layout : SsaToMach.FullTrace.Placement} {entry : State World}
    (selected : EndToEnd.TraceSelection I abi runtime reds costs
      (SsaToMach.FullTrace.step runtime program layout))
    {native} (initial : selected.represents entry native)
    (states : Nat → EventState I.St World) (events grouped : Nat → Trace) (cut : Nat → Nat)
    (start : states 0 = native) (zero : cut 0 = 0) (progress : ∀ n, cut n < cut (n + 1))
    (groups : ∀ n, selected.group (states (cut n)) (grouped n) (states (cut (n + 1))))
    (partition : ∀ n, accumulated events (cut (n + 1)) =
      accumulated events (cut n) ++ grouped n) :
    ∃ ssaStates ssaEvents, InfiniteRun (FullSsa.step runtime program) entry ssaStates ssaEvents ∧
      ∀ visible, VisiblePrefix ssaEvents visible ↔ VisiblePrefix events visible := by
  obtain ⟨ssaStates, ssaEvents, ssaRun, prefixes⟩ :=
    from_selected_standard selected initial (fun n => states (cut n)) grouped
      (by rw [zero, start]) groups
  exact ⟨ssaStates, ssaEvents, ssaRun, fun visible =>
    (prefixes visible).trans (visible_prefix_at_cuts zero progress partition visible)⟩

/-- An edge-by-edge native observation is covered when certified groups
partition it at strictly increasing instruction positions. -/
theorem from_native_cuts {I : LTS} {abi : EventABI I.St World} {runtime : Runtime World}
    {reds : RedsBackend I.St} {costs} {target : LiftSsaExt.Program}
    {layout : SsaToMach.FullTrace.Placement} {entry : State World}
    (representable : LiftVertical.Representable target)
    (selected : EndToEnd.TraceSelection I abi runtime reds costs
      (SsaToMach.FullTrace.step runtime (LiftVertical.project target) layout))
    {native} (initial : selected.represents entry native)
    (states : Nat → EventState I.St World) (events grouped : Nat → Trace) (cut : Nat → Nat)
    (start : states 0 = native) (zero : cut 0 = 0) (progress : ∀ n, cut n < cut (n + 1))
    (groups : ∀ n, selected.group (states (cut n)) (grouped n) (states (cut (n + 1))))
    (partition : ∀ n, accumulated events (cut (n + 1)) =
      accumulated events (cut n) ++ grouped n) :
    ∃ ssaStates ssaEvents, InfiniteRun (LiftSsaExt.step runtime target) entry ssaStates ssaEvents ∧
      ∀ visible, VisiblePrefix ssaEvents visible ↔ VisiblePrefix events visible := by
  obtain ⟨ssaStates, ssaEvents, ssaRun, prefixes⟩ :=
    from_native_cuts_standard selected initial states events grouped cut start zero progress groups partition
  exact ⟨ssaStates, ssaEvents, ⟨ssaRun.1, fun n =>
    (LiftVertical.step_project representable runtime _).trans (ssaRun.2 n)⟩, prefixes⟩

/-- The production lifts agree, and every infinite selected native run
refines an infinite execution of the original projected BEAM source.
This compares prefix sets after translating raw closure names, including
when both observable streams have a finite endpoint. -/
theorem production_selected_native_infinite_refines_raw
    {I : LTS} {abi : EventABI I.St World} {runtime : Runtime World}
    {reds : RedsBackend I.St} {costs} {target : LiftSsaExt.Program}
    {prog : BeamcCore.Lift.beam.BeamProgram} {plan : LiftPlan}
    {planned : alloc.vec.Vec ssa.SsaFunction} {locals : alloc.vec.Vec (alloc.vec.Vec ssa.LitNode)}
    {seq parallel : ssa.SsaProgram} {external : Exports}
    [LiftMixed.ProgOf seq]
    {link : Frontend.Linkage} {literals : Nat → List (Option FullVal)} {raw : SourceProgram}
    {names : LiftSourceNames.ModuleNames} {foldSites : Point → Bool}
    {layout : SsaToMach.FullTrace.Placement} {entry t : State World}
    (prepared : lift_prepare prog = ok (.Ok plan))
    (poolFits : plan.literals.val.length < 2 ^ 32)
    (sequential : lift_program prog = ok (.Ok seq))
    (finished : lift_finish plan planned locals = ok (.Ok parallel))
    (plannedLift : ∀ (i : Usize) f localLits,
      planned.val[i.val]? = some f → locals.val[i.val]? = some localLits →
        lift_planned plan i = ok (.Ok (f, localLits)))
    (projectedSSA : LiftSsaExt.program (funIndex := none) seq external = some target)
    (projectedSource : LiftSourceNames.projectModules link plan literals = some (raw, names))
    (selected : EndToEnd.TraceSelection I abi runtime reds costs
      (SsaToMach.FullTrace.step runtime (LiftVertical.project target) layout))
    {native} (initial : selected.represents t native)
    (representable : LiftVertical.Representable target)
    (agreement : LiftMixed.StatesAgree seq target (LiftRename.stateWith (LiftRename.forward names) worldMap entry) t)
    (coverage : Coverage seq runtime
      (LiftIndirect.foldClosureTails foldSites (LiftSourceNames.canonicalModules names raw)) target
      (LiftRename.stateWith (LiftRename.forward names) worldMap entry))
    (compatible : LiftRename.EncodingCompatible (LiftRename.forward names) runtime worldMap)
    (covered : ∀ s, Reachable (sourceStep runtime raw) entry s →
      ∀ ins, raw.fetch s.frame.point = some ins → LiftRename.SiteCondition names runtime s ins worldMap) :
    seq = parallel ∧ LiftSsaExt.program (funIndex := none) parallel external = some target ∧
      LiftRename.RenamedObservableRefines names
        (EndToEnd.SelectedTrace selected.group selected.stops native)
        (fun events => ∃ fuel, (TracedStep.run (sourceStep runtime raw) fuel entry).1 = events) ∧
      ∀ (states : Nat → EventState I.St World) (events grouped : Nat → Trace) (cut : Nat → Nat),
        states 0 = native → cut 0 = 0 → (∀ n, cut n < cut (n + 1)) →
        (∀ n, selected.group (states (cut n)) (grouped n) (states (cut (n + 1)))) →
        (∀ n, accumulated events (cut (n + 1)) = accumulated events (cut n) ++ grouped n) →
        ∃ rawStates rawEvents, InfiniteRun (sourceStep runtime raw) entry rawStates rawEvents ∧
          ∀ visible, VisiblePrefix events visible ↔
            ∃ original, VisiblePrefix rawEvents original ∧
              LiftRename.trace (LiftRename.forward names) original = visible := by
  obtain ⟨same, linked, finite⟩ := LiftRename.production_selected_native_refines_raw
    prepared poolFits sequential finished plannedLift projectedSSA projectedSource
      selected initial representable agreement coverage compatible covered
  refine ⟨same, linked, finite, ?_⟩
  intro states events grouped cut start zero progress groups partition
  obtain ⟨_, _, ssaInfinite, ssaPrefixes⟩ :=
    from_native_cuts representable selected initial states events grouped cut start zero progress groups partition
  have bridge := (from_linked_ssa coverage agreement).trans
    (from_folded_source (selected := foldSites) (LiftRename.stateWith (LiftRename.forward names) worldMap entry))
  obtain ⟨_, _, canonical, prefixes⟩ := bridge _ _ ssaInfinite
  obtain ⟨rawStates, rawEvents, rawRun, renamed⟩ := LiftRename.canonical_infinite compatible
    (fun m => (LiftSourceNames.project_names_unambiguous projectedSource m).2) covered canonical
  exact ⟨rawStates, rawEvents, rawRun, fun visible =>
    (ssaPrefixes visible).symm.trans ((prefixes visible).symm.trans (renamed visible))⟩

end BeamcProofs.Sim.BeamToSsa.LiftInfinite
