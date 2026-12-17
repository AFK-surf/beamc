import BeamcProofs.Opt.Extracted.TcoSimulation

namespace BeamcProofs.Opt.Extracted.NativeTco

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa FullPassSound
open CoreToFullSsa ProgramSimulation TcoSimulation

/-- The actual rewrite emits a charge at the end of the old body precisely
when the entry test did not find an unconditional positive charge. -/
theorem tail_rewrite_schedule {p q : ssa.SsaProgram} {fi : Usize}
    (output : TcoOutput p q fi) {index : Nat} {original : ssa.SsaBlock}
    {args : alloc.vec.Vec ssa.ValId}
    (row : output.relocated.blocks.val[index]? = some original)
    (tail : original.term = .TailCallDirect output.original.id args)
    (fits : headerFits output.relocated.blocks output.relocated.val_types output.header args = true) :
    ∃ rewritten, output.rewritten.blocks.val[index]? = some rewritten ∧
      rewritten.term = .Jump output.header args ∧
      rewritten.instrs.val = original.instrs.val ++
        (if output.charges then [] else [.RedsCheck 1#u32]) := by
  obtain ⟨_, rewritten, placed, rewrite⟩ := output.blockRewrite index original row
  simp only [TailRewrite, tail, fits, and_self, ↓reduceIte] at rewrite
  exact ⟨rewritten, placed, rewrite.2.2.2⟩

/-- Source correspondence for a newly inserted charge before the rewritten
jump. Other entry and tail sites use the original TCO simulation rules. -/
structure ChargeSite (target : Program) {p q : ssa.SsaProgram} {fi : Usize}
    (output : TcoOutput p q fi) (layout : Relocation) (s t : State World) where
  index : Nat
  original : ssa.SsaBlock
  args : alloc.vec.Vec ssa.ValId
  base : Nat
  entry : List ssa.ValId
  link : Link
  row : output.relocated.blocks.val[index]? = some original
  tail : original.term = .TailCallDirect output.original.id args
  fits : headerFits output.relocated.blocks output.relocated.val_types output.header args = true
  inserted : output.charges = false
  pc : t.frame.point.pc = blockPc output.rewritten base index + original.instrs.val.length
  placed : codeAt target t = (output.rewritten.blocks.val[index]?.bind fun b =>
    b.instrs.val[original.instrs.val.length]?.bind fun i =>
      instr output.rewritten base entry i link)
  advanced : layout.points s.frame.point t.advance.frame.point
  registers : Registers (layout.slots s.frame.point t.advance.frame.point) s.frame.regs t.frame.regs

/-- The target takes the actual cost-one instruction before a tail jump.
Its budget and yield are computed by FullSsa, while the source can stutter. -/
theorem tail_charge_match (runtime : Runtime World) (source : Program) {target : Program}
    {p q : ssa.SsaProgram} {fi : Usize} {output : TcoOutput p q fi}
    {layout : Relocation} {s t : State World}
    (related : StateAgreement layout s t) (site : ChargeSite target output layout s t) :
    MatchStep (step runtime source) (StateAgreement layout) s (step runtime target t) := by
  obtain ⟨rewritten, rewrittenAt, _, body⟩ := tail_rewrite_schedule output site.row site.tail site.fits
  have index : rewritten.instrs.val[site.original.instrs.val.length]? =
      some (.RedsCheck 1#u32) := by
    rw [body, site.inserted]
    simp
  have code : codeAt target t = some (.control (.checkReductions 1)) := by
    have translated := site.placed
    rw [rewrittenAt, Option.bind_some, index, Option.bind_some] at translated
    exact translated
  have run : step runtime target t =
      .next (Spec.charge runtime.sliceReds t.process.reds 1).1 (t.charge runtime 1).2.advance := by
    change (match codeAt target t with
      | none => TracedStep.stuck
      | some b => exec runtime target t b) = _
    simp only [code, exec, execTerm, State.charge]
  have silent : eraseInternalEvents (Spec.charge runtime.sliceReds t.process.reds 1).1 = [] := by
    unfold Spec.charge
    split <;> simp [Spec.yieldTrace, eraseInternalEvents]
  rw [run]
  refine ⟨[], s, .refl s, silent.symm, ?_⟩
  exact ⟨⟨site.advanced, site.registers, related.frame.sourceHandlers, related.frame.targetHandlers,
    related.frame.sourceCaught, related.frame.targetCaught⟩, related.stack, related.process⟩

/-- At matched prefixes, the extracted pass exposes either an ordinary
site, a TCO entry or jump, or the newly inserted check before the jump. -/
inductive NativeSite (runtime : Runtime World) (source target : Program)
    {p q : ssa.SsaProgram} {fi : Usize} (output : TcoOutput p q fi)
    (layout : Relocation) (s t : State World) : Prop where
  | existing : TcoSite runtime source target output layout s t →
      NativeSite runtime source target output layout s t
  | charge : ChargeSite target output layout s t →
      NativeSite runtime source target output layout s t

theorem NativeSite.match {runtime : Runtime World} {source target : Program}
    {p q : ssa.SsaProgram} {fi : Usize} {output : TcoOutput p q fi}
    {layout : Relocation} {s t : State World} (site : NativeSite runtime source target output layout s t)
    (related : StateAgreement layout s t) :
    MatchStep (step runtime source) (StateAgreement layout) s (step runtime target t) := by
  cases site with
  | existing site =>
    cases site with
    | ordinary localSite => exact localSite.match_step related
    | entry entrySite => exact entry_match runtime source related entrySite
    | tail tailSite => exact tail_match runtime related tailSite
  | charge chargeSite => exact tail_charge_match runtime source related chargeSite

private theorem run_after_steps {transition : State World → TracedStep (State World)}
    {s t : State World} {events : Trace} (path : Steps transition s events t) (fuel : Nat) :
    ∃ total, TracedStep.run transition total s =
      let (tail, result) := TracedStep.run transition fuel t
      (events ++ tail, result) := by
  induction path with
  | refl => exact ⟨fuel, by cases TracedStep.run transition fuel _; rfl⟩
  | next first _ ih =>
    obtain ⟨total, suffix⟩ := ih
    refine ⟨total + 1, ?_⟩
    simp only [TracedStep.run, first, suffix]
    cases TracedStep.run transition fuel _
    exact congrArg (fun trace => (trace, _)) (List.append_assoc _ _ _).symm

/-- A matched prefix followed by a terminating target run yields the
same final result in the source and the same language-level events. -/
theorem matched_final_run {source target : State World → TracedStep (State World)}
    {related : State World → State World → Prop} {s₀ t₀ : State World}
    (cover : ∀ s t, PairedReachable source target s₀ t₀ s t → related s t →
      MatchStep source related s (target t))
    {s t : State World} (reached : PairedReachable source target s₀ t₀ s t)
    (agreement : related s t) {fuel : Nat} {visible : Trace} {final : Final}
    (atFinal : TracedStep.run target fuel t = (visible, some (.inl final))) :
    ∃ sourceFuel events, TracedStep.run source sourceFuel s = (events, some (.inl final)) ∧
      eraseInternalEvents events = eraseInternalEvents visible := by
  induction fuel generalizing s t visible with
  | zero => simp [TracedStep.run] at atFinal
  | succ fuel ih =>
    have matched := cover s t reached agreement
    cases outcome : target t with
    | stuck => simp [TracedStep.run, outcome] at atFinal
    | blocked events suspended => simp [TracedStep.run, outcome] at atFinal
    | done events result =>
      have returned : events = visible ∧ result = final := by
        simpa only [TracedStep.run, outcome, Prod.mk.injEq, Option.some.injEq, Sum.inl.injEq] using atFinal
      rw [outcome] at matched
      obtain ⟨initial, last, finish, path, done, same⟩ := matched
      obtain ⟨total, sourceRun⟩ := run_after_steps path 1
      refine ⟨total, initial ++ last, ?_, same.trans (congrArg eraseInternalEvents returned.1)⟩
      simpa only [TracedStep.run, done, returned.2] using sourceRun
    | next events t' =>
      rw [outcome] at matched
      obtain ⟨initial, s', sourceSteps, same, nextRelated⟩ := matched
      have targetStep : Steps target t events t' := by
        simpa only [List.append_nil] using Steps.next outcome (.refl t')
      cases suffix : TracedStep.run target fuel t' with
      | mk rest returned =>
        have trace : events ++ rest = visible ∧ returned = some (.inl final) := by
          simpa only [TracedStep.run, outcome, suffix, Prod.mk.injEq] using atFinal
        obtain ⟨total, observed, sourceRun, suffixEvents⟩ :=
          ih (reached.extend sourceSteps targetStep same) nextRelated (suffix.trans (congrArg (rest, ·) trace.2))
        obtain ⟨complete, beforeRun⟩ := run_after_steps sourceSteps total
        refine ⟨complete, initial ++ observed, ?_, ?_⟩
        · simpa only [sourceRun] using beforeRun
        · simp only [← trace.1, eraseInternalEvents_append, same, suffixEvents]

/-- The successful production pass preserves finite observable traces and
the final result of every terminating linked target run whose reached sites
have the TCO code and register correspondence. -/
theorem tco_semantic_refinement (runtime : Runtime World) {p q : ssa.SsaProgram}
    {fi : Usize} {before after : opt.facts.Facts} {count : U32}
    (run : opt.tco.tco p fi before = ok (count, q, after))
    {external : Exports} {source target : Program}
    (sourceLink : program (funIndex := none) p external = some source) (targetLink : program (funIndex := none) q external = some target)
    (layout : Relocation) (s₀ t₀ : State World) (start : StateAgreement layout s₀ t₀)
    (identity : q = p → s₀ = t₀)
    (covered : ∀ (output : TcoOutput p q fi) s t,
      PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t →
      StateAgreement layout s t → NativeSite runtime source target output layout s t) :
    ObservableTraceRefines (executionTraces runtime target t₀) (executionTraces runtime source s₀) ∧
    ∀ (fuel : Nat) (trace : Trace) (final : Final),
      TracedStep.run (step runtime target) fuel t₀ = (trace, some (.inl final)) →
      ∃ sourceFuel events, TracedStep.run (step runtime source) sourceFuel s₀ =
        (events, some (.inl final)) ∧ eraseInternalEvents events = eraseInternalEvents trace := by
  rcases tco_output run with ⟨_, same, _⟩ | changed
  · have code : source = target := Option.some.inj
      (sourceLink.symm.trans (by simpa only [same] using targetLink))
    rw [code, identity same]
    exact ⟨fun _ trace => trace, fun fuel trace _ finished => ⟨fuel, trace, finished, rfl⟩⟩
  · obtain ⟨output⟩ := changed
    have transfer (s t : State World)
        (reached : PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t)
        (related : StateAgreement layout s t) :
        MatchStep (step runtime source) (StateAgreement layout) s (step runtime target t) :=
      (covered output s t reached related).match related
    exact ⟨observable_trace_refines_paired runtime source target (StateAgreement layout) s₀ t₀ start transfer,
      fun _ _ _ terminated => matched_final_run transfer
        ⟨[], [], .refl _, .refl _, rfl⟩ start terminated⟩

end BeamcProofs.Opt.Extracted.NativeTco
