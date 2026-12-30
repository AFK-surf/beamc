import BeamcProofs.Opt.FullPassSound.All12.SiteProgress
import BeamcProofs.Opt.FullPassSound.Gvn.ReferencePreemption

namespace BeamcProofs.Opt.FullPassSound

open Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa
open Opt.Extracted

/-- Any target program produced by `CoreToFullSsa.program` unconditionally
carries a `PreemptionCertificate` on `reachableLocalStep`, discharging the
preemption obligation of `StageProgress` with zero extra premises. -/
noncomputable def preemption_of_core_lowering {World : Type} {core : ssa.SsaProgram}
    {external : Exports} {target : FullSsa.Program}
    (lowered : CoreToFullSsa.program (funIndex := none) core external = some target)
    (runtime : Runtime World) :
    PreemptionCertificate (reachableLocalStep runtime target) :=
  Gvn.reference_preemption lowered runtime

/-- Automatically derive `StageBoundary source target` from a `PcLayout` table
relocation (`exports`, `funs`, and `atomTable`). -/
theorem StageBoundary.ofPcLayout {source target : FullSsa.Program} (layout : PcLayout)
    (hExports : target.exports = layout.exports source.exports)
    (hFuns : target.funs = layout.closures source.funs)
    (hAtoms : target.atomTable = source.atomTable) :
    StageBoundary source target where
  exports := fun call => by
    simp only [ExportedCall.entry, hExports, PcLayout.exports]
    cases source.exports call.modAtom call.funAtom call.args.length <;> split <;> rfl
  signatures := by
    funext m i
    simp only [funSignatures, hFuns, PcLayout.closures]
    cases source.funs m i <;> rfl
  atoms := hAtoms

/-- Automatically derive `StageBoundary source target` from two
`CoreToFullSsa.program` lowerings whose atom tables, closure signatures, and
exported call availability agree. -/
theorem StageBoundary.ofCorePrograms {p q : ssa.SsaProgram} {extP extQ : Exports}
    {source target : FullSsa.Program}
    (lowerP : CoreToFullSsa.program (funIndex := none) p extP = some source)
    (lowerQ : CoreToFullSsa.program (funIndex := none) q extQ = some target)
    (hAtoms : q.atom_table = p.atom_table)
    (hSigs : funSignatures (CoreToFullSsa.programLink (funIndex := none) q).funs =
      funSignatures (CoreToFullSsa.programLink (funIndex := none) p).funs)
    (hExports : ∀ call : ExportedCall, (call.entry target).isSome = (call.entry source).isSome) :
    StageBoundary source target where
  exports := hExports
  signatures := by
    rw [(CoreToFullSsa.program_tables lowerQ).2, (CoreToFullSsa.program_tables lowerP).2]
    exact hSigs
  atoms := by
    rw [(CoreToFullSsa.program_tables lowerQ).1, (CoreToFullSsa.program_tables lowerP).1, hAtoms]

/-- Automatically derive `StageProgress.preemption` for any `CoreToFullSsa.program`-
lowered target program, leaving only the `infinite` obligation. -/
theorem StageProgress.ofCoreLowering {contract : ProgramPassContract}
    {core : ssa.SsaProgram} {external : Exports} {source target : FullSsa.Program}
    (lowered : CoreToFullSsa.program (funIndex := none) core external = some target)
    (infinite : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor source → call.entry target = some t → call.entry source = some s →
        InfiniteTraceRefinesAt (FullSsa.step runtime target) (FullSsa.step runtime source)
          (State.initial t process call.args) (State.initial s process call.args)) :
    StageProgress contract source target where
  infinite := infinite
  preemption := fun {_} runtime _ _ _ => ⟨preemption_of_core_lowering lowered runtime⟩

/-- Transitivity of `InfiniteTraceRefinesAt` for chaining multi-sweep or
multi-phase transformations. -/
theorem infinite_refines_trans {StepA StepB StepC : State World → TracedStep (State World)}
    {a b c : State World}
    (hBC : InfiniteTraceRefinesAt StepC StepB c b)
    (hAB : InfiniteTraceRefinesAt StepB StepA b a) :
    InfiniteTraceRefinesAt StepC StepA c a := by
  intro states events run
  obtain ⟨midStates, midEvents, midRun, midVis⟩ := hBC states events run
  obtain ⟨srcStates, srcEvents, srcRun, srcVis⟩ := hAB midStates midEvents midRun
  exact ⟨srcStates, srcEvents, srcRun, fun v => (srcVis v).trans (midVis v)⟩

/-- Combine `StageProgress.ofCoreLowering` with `infinite_refines_of_paired_stutter`:
automatically discharges `preemption` from `CoreToFullSsa.program` lowering and
lifts any `PairedStepProgress` witness directly to `StageProgress`. -/
theorem StageProgress.ofCoreLoweringPaired {contract : ProgramPassContract}
    {core : ssa.SsaProgram} {external : Exports} {source target : FullSsa.Program}
    (lowered : CoreToFullSsa.program (funIndex := none) core external = some target)
    (progress : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor source → call.entry target = some t → call.entry source = some s →
        ∃ (related : State World → State World → Prop) (rank : State World → State World → Nat),
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime source target related rank
            (State.initial s process call.args) (State.initial t process call.args)) :
    StageProgress contract source target :=
  .ofCoreLowering lowered (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
    obtain ⟨_, _, entry, stepProgress⟩ := progress runtime valid linked call process validCall ht hs
    exact infinite_refines_of_paired_stutter entry stepProgress)

/-- Derive `InfiniteTraceRefinesAt` across all sweeps of `opt.sink.sink_boxes`
automatically from per-sweep `SinkSimulation.Site` coverage and a local `Nat`
stutter rank decrease at `inserted` sites (discharging `aligned` and `removed`
sites automatically via `sinkSite_progress`). -/
theorem sink_infinite {World : Type} (runtime : Runtime World)
    {before after : ssa.SsaFunction} {moves : U32}
    (run : opt.sink.sink_boxes before = ok (moves, after))
    (program : ssa.SsaFunction → FullSsa.Program) (root : ssa.SsaFunction → State World)
    (cover : ∀ {input output : ssa.SsaFunction} {count : U32} (sweep : SinkLayout.Sweep input output count),
      ∃ (layout : ProgramSimulation.Relocation) (rank : State World → State World → Nat),
        ProgramSimulation.StateAgreement layout (root input) (root output) ∧
        (∀ s t, ProgramSimulation.PairedReachable (FullSsa.step runtime (program input))
            (FullSsa.step runtime (program output)) (root input) (root output) s t →
          ProgramSimulation.StateAgreement layout s t →
          SinkSimulation.Site runtime (program input) (program output) layout sweep s t) ∧
        (∀ {sCur tCur : State World}
            (atDest : SinkSimulation.ProjectedSite sweep output (program output) tCur) (value : FullVal),
          rank (atDest.advance value) sCur < rank tCur sCur)) :
    InfiniteTraceRefinesAt (FullSsa.step runtime (program after)) (FullSsa.step runtime (program before))
      (root after) (root before) := by
  have history := SinkLayout.sweeps run
  clear run
  induction history with
  | initial => exact InfiniteTraceRefines.refl _ _
  | next _ sweep _ ih =>
    obtain ⟨layout, rank, start, sites, insertedRank⟩ := cover sweep
    have stepRefines : InfiniteTraceRefinesAt
        (FullSsa.step runtime (program _)) (FullSsa.step runtime (program _)) (root _) (root _) :=
      infinite_refines_of_paired_stutter start (fun s t reached rel {_ _} step =>
        sinkSite_progress (sites s t reached rel) rel insertedRank step)
    exact infinite_refines_trans stepRefines ih

/-- Derive `PreemptionCertificate (reachableLocalStep runtime target)` directly
from `ProgramSimulation.Site` coverage on `ProgramReachable` target states when
`sameReds`, non-increasing reductions, and `ssaLocalPoint` preservation hold. -/
noncomputable def preemption_of_programSite {World : Type} {runtime : Runtime World}
    {source target : FullSsa.Program} {layout : ProgramSimulation.Relocation}
    (covered : ∀ t, ProgramReachable runtime target t →
      ∃ s, ProgramReachable runtime source s ∧
        ProgramSimulation.StateAgreement layout s t ∧
        s.process.reds = t.process.reds)
    (reductions : ∀ {before trace after},
      ProgramReachable runtime target before →
      ssaLocalStep runtime target before = .next trace after →
      Sim.BeamToSsa.FullTrace.schedulerObs trace = none →
      after.process.reds ≤ before.process.reds)
    (siteAt : ∀ {s t}, ProgramReachable runtime source s → ProgramReachable runtime target t →
      ProgramSimulation.StateAgreement layout s t →
      s.process.reds = t.process.reds →
      ProgramSimulation.Site runtime source target layout s t)
    (localPreserved : ∀ {s t trace s' t'},
      ProgramReachable runtime source s → ProgramReachable runtime target t →
      ProgramSimulation.StateAgreement layout s t →
      s.process.reds = t.process.reds →
      ssaLocalStep runtime target t = .next trace t' →
      Sim.BeamToSsa.FullTrace.schedulerObs trace = none →
      t'.process.reds = t.process.reds →
      FullSsa.step runtime source s = .next trace s' →
      ProgramSimulation.StateAgreement layout s' t' →
      ActivationLocal (ssaLocalPoint source) s s' ∧ s'.process.reds = t'.process.reds)
    (sameTrace : ∀ {s t srcTrace dstTrace s' t'},
      ProgramReachable runtime source s → ProgramReachable runtime target t →
      ProgramSimulation.StateAgreement layout s t →
      s.process.reds = t.process.reds →
      ssaLocalStep runtime target t = .next dstTrace t' →
      Sim.BeamToSsa.FullTrace.schedulerObs dstTrace = none →
      t'.process.reds = t.process.reds →
      FullSsa.step runtime source s = .next srcTrace s' →
      srcTrace = dstTrace)
    (cert : PreemptionCertificate (reachableLocalStep runtime source)) :
    PreemptionCertificate (reachableLocalStep runtime target) :=
  preemption_of_lockstep_local
    (related := fun t s => ProgramSimulation.StateAgreement layout s t ∧ s.process.reds = t.process.reds)
    (fun t hReach => by
      obtain ⟨s, hSrc, hAgree, hReds⟩ := covered t hReach
      exact ⟨s, hSrc, hAgree, hReds⟩)
    (fun h => h.2)
    reductions
    (fun {_ _ _ _} hReach hSrcReach hLocal quiet noCharge ⟨hAgree, hReds⟩ => by
      have hStep := (scopedStep_next.mp hLocal).1
      obtain ⟨srcTrace, s', hSrcStep, hAgree', _⟩ :=
        programSite_one_step (siteAt hSrcReach hReach hAgree hReds) hAgree hStep
      have hEqTrace := sameTrace hSrcReach hReach hAgree hReds hLocal quiet noCharge hSrcStep
      subst hEqTrace
      obtain ⟨hAct, hReds'⟩ :=
        localPreserved hSrcReach hReach hAgree hReds hLocal quiet noCharge hSrcStep hAgree'
      exact ⟨srcTrace, s', scopedStep_next.mpr ⟨hSrcStep, hAct⟩, quiet, hAgree', hReds'⟩)
    cert

private theorem quietRun_of_local_segment {World : Type} {runtime : Runtime World}
    {source : FullSsa.Program} {pointId : State World → Nat} {edges : Nat → Nat → Prop} {checks : Nat → Prop}
    {s s' : State World} {n : Nat} {trace : Trace}
    (seg : Segment (FullSsa.step runtime source) s n trace s')
    (localSteps : ∀ {u v tr}, FullSsa.step runtime source u = .next tr v →
      ActivationLocal (ssaLocalPoint source) u v ∧
      Sim.BeamToSsa.FullTrace.schedulerObs tr = none) :
    Mach.QuietRun (Sim.BeamToSsa.FullTrace.reductionMachine (ssaLocalStep runtime source) pointId edges checks) n s s' := by
  induction seg with
  | nil _ => exact .zero _
  | cons hStep _ ih =>
    obtain ⟨hAct, hQuiet⟩ := localSteps hStep
    exact .succ ⟨_, scopedStep_next.mpr ⟨hStep, hAct⟩, hQuiet⟩ ih

/-- Derive `PreemptionCertificate (reachableLocalStep runtime target)` directly
from `MergeBlocks.Site` coverage on `ProgramReachable` target states via
`mergeBlocksSite_nonempty` and `preemption_of_reachable_nonempty_replay`. -/
noncomputable def preemption_of_mergeBlocksSite {World : Type} {runtime : Runtime World}
    {source target : FullSsa.Program} {layout : ProgramSimulation.Relocation}
    {input outputFn : ssa.SsaFunction} {count : U32} {plan : MergeBlocks.Output input outputFn count}
    (covered : ∀ t, ProgramReachable runtime target t →
      ∃ s, ProgramReachable runtime source s ∧
        ProgramSimulation.StateAgreement layout s t ∧
        s.process.reds = t.process.reds)
    (reductions : ∀ {before trace after},
      ProgramReachable runtime target before →
      ssaLocalStep runtime target before = .next trace after →
      Sim.BeamToSsa.FullTrace.schedulerObs trace = none →
      after.process.reds ≤ before.process.reds)
    (siteAt : ∀ {s t}, ProgramReachable runtime source s → ProgramReachable runtime target t →
      ProgramSimulation.StateAgreement layout s t →
      s.process.reds = t.process.reds →
      MergeBlocks.Site runtime source target layout plan s t)
    (segmentLocal : ∀ {s t trace s' t' n srcTrace},
      ProgramReachable runtime source s → ProgramReachable runtime target t →
      ProgramSimulation.StateAgreement layout s t →
      s.process.reds = t.process.reds →
      ssaLocalStep runtime target t = .next trace t' →
      Sim.BeamToSsa.FullTrace.schedulerObs trace = none →
      t'.process.reds = t.process.reds →
      Segment (FullSsa.step runtime source) s (n + 1) srcTrace s' →
      ProgramSimulation.StateAgreement layout s' t' →
      (∀ {u v tr}, FullSsa.step runtime source u = .next tr v →
        ActivationLocal (ssaLocalPoint source) u v ∧
        Sim.BeamToSsa.FullTrace.schedulerObs tr = none) ∧
      s'.process.reds = t'.process.reds)
    (cert : PreemptionCertificate (reachableLocalStep runtime source)) :
    PreemptionCertificate (reachableLocalStep runtime target) :=
  preemption_of_reachable_nonempty_replay
    (related := fun t s => ProgramSimulation.StateAgreement layout s t ∧ s.process.reds = t.process.reds)
    (fun t hReach => by
      obtain ⟨s, hSrc, hAgree, hReds⟩ := covered t hReach
      exact ⟨s, hSrc, hAgree, hReds⟩)
    (fun h => h.2)
    reductions
    (fun c {_ _ _ _} hReach hSrcReach hLocal quiet noCharge ⟨hAgree, hReds⟩ => by
      have hStep := (scopedStep_next.mp hLocal).1
      obtain ⟨n, srcTrace, s', seg, hAgree', _⟩ :=
        mergeBlocksSite_nonempty (siteAt hSrcReach hReach hAgree hReds) hAgree hStep
      obtain ⟨hSegLocal, hReds'⟩ :=
        segmentLocal hSrcReach hReach hAgree hReds hLocal quiet noCharge seg hAgree'
      exact ⟨n, s', ⟨hAgree', hReds'⟩, quietRun_of_local_segment seg hSegLocal⟩)
    cert

/-- Derive `PreemptionCertificate (reachableLocalStep runtime target)` directly
from `CanonCmps.GuardSite` (and lockstep `retained` steps) via
`canonCmpsGuardSite_one_step` and `preemption_of_lockstep_local`. -/
noncomputable def preemption_of_canonCmpsGuardSite {World : Type} {runtime : Runtime World}
    {source target : FullSsa.Program} {fi b : Usize} {uses : alloc.vec.Vec U32}
    {before after : Specret.Blocks} {facts next : opt.facts.Facts} {n m : U32}
    {edit : CanonCmps.BranchEdit fi b uses before after facts next n m}
    {related : State World → State World → Prop}
    (covered : ∀ t, ProgramReachable runtime target t →
      ∃ s, ProgramReachable runtime source s ∧ related s t ∧ s.process.reds = t.process.reds)
    (reductions : ∀ {beforeS trace afterS},
      ProgramReachable runtime target beforeS →
      ssaLocalStep runtime target beforeS = .next trace afterS →
      Sim.BeamToSsa.FullTrace.schedulerObs trace = none →
      afterS.process.reds ≤ beforeS.process.reds)
    (stepMatch : ∀ {s t trace t'},
      ProgramReachable runtime source s → ProgramReachable runtime target t →
      related s t → s.process.reds = t.process.reds →
      ssaLocalStep runtime target t = .next trace t' →
      Sim.BeamToSsa.FullTrace.schedulerObs trace = none →
      t'.process.reds = t.process.reds →
      (Nonempty (CanonCmps.GuardSite runtime source target edit related s t) ∧
        (∀ {srcTrace s'}, FullSsa.step runtime source s = .next srcTrace s' →
          related s' t' → ActivationLocal (ssaLocalPoint source) s s' ∧ s'.process.reds = t'.process.reds)) ∨
      (∃ srcTrace s',
        ssaLocalStep runtime source s = .next srcTrace s' ∧
        Sim.BeamToSsa.FullTrace.schedulerObs srcTrace = none ∧
        related s' t' ∧ s'.process.reds = t'.process.reds))
    (cert : PreemptionCertificate (reachableLocalStep runtime source)) :
    PreemptionCertificate (reachableLocalStep runtime target) :=
  preemption_of_lockstep_local
    (related := fun t s => related s t ∧ s.process.reds = t.process.reds)
    (fun t hReach => by
      obtain ⟨s, hSrc, hRel, hReds⟩ := covered t hReach
      exact ⟨s, hSrc, hRel, hReds⟩)
    (fun h => h.2)
    reductions
    (fun {before trace after sourceBefore} hReach hSrcReach hLocal quiet noCharge ⟨hRel, hReds⟩ => by
      rcases stepMatch hSrcReach hReach hRel hReds hLocal quiet noCharge with
        ⟨⟨site⟩, hGuardLocal⟩ | ⟨srcTrace, s', hSrcLocal, hQuiet, hRel', hReds'⟩
      · have hStep := (scopedStep_next.mp hLocal).1
        obtain ⟨srcTrace, s', hSrcStep, hRel', _⟩ := canonCmpsGuardSite_one_step site hStep
        obtain ⟨hAct, hReds'⟩ := hGuardLocal hSrcStep hRel'
        have hSrcQuiet : Sim.BeamToSsa.FullTrace.schedulerObs srcTrace = none := by
          have hTr : srcTrace = [] := by
            have sCode : CoreToFullSsa.codeAt source sourceBefore = some (.prim ⟨LiftCompare.comparisonPrim site.names site.old,
                [CoreToFullSsa.operand site.sourceEntry site.lhs, CoreToFullSsa.operand site.sourceEntry site.rhs],
                [], some site.sourceFail.target⟩) := by
              have h := site.sourceCode
              rw [edit.branch] at h
              simpa [LiftCompare.comparisonGuard, site.one, site.binary, site.originalFailEmpty, site.sourceEdge] using h
            have sEq := CanonCmps.guard_step runtime source sourceBefore site.names site.old _ _ _ _ _ site.passes
              sCode site.sourceLeft site.sourceRight site.forwardSource site.decision
            rw [sEq, TracedStep.next.injEq] at hSrcStep
            exact hSrcStep.1.symm
          rw [hTr]; rfl
        exact ⟨srcTrace, s', scopedStep_next.mpr ⟨hSrcStep, hAct⟩, hSrcQuiet, hRel', hReds'⟩
      · exact ⟨srcTrace, s', hSrcLocal, hQuiet, hRel', hReds'⟩)
    cert

end BeamcProofs.Opt.FullPassSound
