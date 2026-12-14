import BeamcProofs.Opt.Extracted.SpecretProduction
import BeamcProofs.Opt.Extracted.SpecretSimulation

namespace BeamcProofs.Opt.Extracted.Specret

open Aeneas.Std BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open ProgramSimulation ForwardRewrite
open InstDceFull (readArguments writeArguments)

variable {World : Type}

/-- A silent speculative step can leave the original machine poised at its
original entry, or place the fallback at the related relocated entry. -/
theorem ReplayStep.matches {runtime : Runtime World} {source target : Program}
    {related : State World → State World → Prop} {s t t' : State World}
    (step : ReplayStep runtime target t t') (agreement : related s t') :
    MatchStep (FullSsa.step runtime source) related s (FullSsa.step runtime target t) := by
  obtain ⟨trace, runs, hidden⟩ := step.transition
  rw [runs]
  exact ⟨[], s, .refl s, hidden.symm, agreement⟩

/-- The zero-result wrapper jump starts the moved body through the actual
old-entry edge. Its bindings are the original arguments in entry order. -/
structure FallbackSite (runtime : Runtime World) (target : Program)
    {p q : ssa.SsaProgram} {wi si : Usize} (out : Production p q wi si)
    (related : State World → State World → Prop) (s t : State World) where
  base : Nat
  parameters : List ssa.ValId
  values : List FullVal
  fallbackOperands : (out.wrapper.args.val.map (CoreToFullSsa.operand parameters)).mapM
    (Operand.read t.frame.regs) = some values
  oldInputs : ∀ i, s.frame.regs i = values[i]?
  pc : t.frame.point.pc = CoreToFullSsa.blockPc out.wrapperAfter base
    (out.wrapper.relocated.blocks.val.length + 1)
  edge : Edge
  linkedEdge : CoreToFullSsa.edge out.wrapperAfter base parameters out.wrapper.oldEntry
    out.wrapper.args.val = some edge
  code : CoreToFullSsa.codeAt target t = some (.control (.condBr (.constant (.bool true)) edge edge))
  bindings : List (Nat × FullVal)
  read : readArguments t.frame.regs edge.arguments = some bindings
  entryValues : bindings.map Prod.snd = values
  joined :
    let cost := if edge.target ≤ t.frame.point.pc then 1 else 0
    let next := (t.withRegs (writeArguments t.frame.regs bindings)).atPc edge.target
    let reds := (charge runtime.sliceReds t.process.reds cost).2
    related s { next with process := { next.process with reds } }

theorem FallbackSite.matches {runtime : Runtime World} {source target : Program}
    {p q : ssa.SsaProgram} {wi si : Usize} {out : Production p q wi si}
    {related : State World → State World → Prop} {s t : State World}
    (site : FallbackSite runtime target out related s t) :
    MatchStep (step runtime source) related s (step runtime target t) := by
  exact (ReplayStep.branch site.code rfl (by simpa using site.read)).matches site.joined

/-- Either a top-level return produces the same final event, or the same
integer is written to the original and optimized caller frames. -/
inductive ReturnFrames (related : State World → State World → Prop)
    (source target : State World) (value : FullVal) : Prop where
  | root : source.stack = [] → target.stack = [] → ReturnFrames related source target value
  | caller {srcFrame tgtFrame : Continuation} {srcRest tgtRest : List Continuation}
      {srcRegs tgtRegs : RegFile} :
      source.stack = srcFrame :: srcRest → target.stack = tgtFrame :: tgtRest →
      srcFrame.frame.regs.writeMany (srcFrame.workerDsts.getD [srcFrame.dst]) [value] = some srcRegs →
      tgtFrame.frame.regs.writeMany (tgtFrame.workerDsts.getD [tgtFrame.dst]) [value] = some tgtRegs →
      related ⟨{ srcFrame.frame with regs := srcRegs }, srcRest, source.process⟩
        ⟨{ tgtFrame.frame with regs := tgtRegs }, tgtRest, target.process⟩ →
      ReturnFrames related source target value

/-- On success the real boxed-return row returns the same integer as the
original computation. The linked proof supplies the original run to the
corresponding return and the shadow-value invariant at that return. -/
structure SuccessSite (runtime : Runtime World) (source target : Program)
    {p q : ssa.SsaProgram} {wi si : Usize} (out : Production p q wi si)
    (related : State World → State World → Prop) (s t : State World) where
  base : Nat
  parameters : List ssa.ValId
  raw : Int64
  originalReturn : State World
  originalRun : Replay runtime source s originalReturn
  sourceOperands : List Operand
  sourceCode : CoreToFullSsa.codeAt source originalReturn = some (.control (.retMany sourceOperands))
  sourceValue : sourceOperands.mapM (Operand.read originalReturn.frame.regs) = some [.int raw.toInt]
  pc : t.frame.point.pc = CoreToFullSsa.blockPc out.wrapperAfter base
    out.wrapper.relocated.blocks.val.length + out.wrapper.fast.instrs.val.length
  targetCode : CoreToFullSsa.codeAt target t =
    some (.control (.retMany [CoreToFullSsa.operand parameters out.wrapper.boxed]))
  targetValue : (CoreToFullSsa.operand parameters out.wrapper.boxed).read t.frame.regs = some (.int raw.toInt)
  frames : ReturnFrames related originalReturn t (.int raw.toInt)

private theorem return_at {runtime : Runtime World} {program : Program} {state : State World}
    {operands : List Operand} {value : FullVal}
    (code : CoreToFullSsa.codeAt program state = some (.control (.retMany operands)))
    (read : operands.mapM (Operand.read state.frame.regs) = some [value]) :
    step runtime program state = returnValues state [value] := by
  change (match CoreToFullSsa.codeAt program state with
    | none => TracedStep.stuck | some b => exec runtime program state b) = _
  rw [code]
  simp only [exec, execTerm, read]

theorem SuccessSite.matches {runtime : Runtime World} {source target : Program}
    {p q : ssa.SsaProgram} {wi si : Usize} {out : Production p q wi si}
    {related : State World → State World → Prop} {s t : State World}
    (site : SuccessSite runtime source target out related s t) :
    MatchStep (step runtime source) related s (step runtime target t) := by
  obtain ⟨⟨events, path, hidden⟩, _⟩ := site.originalRun.run
  have sourceStep := return_at (runtime := runtime) site.sourceCode site.sourceValue
  have targetStep := return_at (runtime := runtime) (value := .int site.raw.toInt)
    site.targetCode (by simp [site.targetValue])
  cases site.frames with
  | root sourceStack targetStack =>
    rw [targetStep]
    simp only [returnValues, targetStack, MatchStep]
    refine ⟨events, [.evReturn (.int site.raw.toInt)], site.originalReturn, path, ?_, ?_⟩
    · rw [sourceStep]
      simp only [returnValues, sourceStack]
    · simp only [eraseInternalEvents_append, hidden, List.nil_append]
  | @caller srcFrame _ srcRest _ srcRegs _ sourceStack targetStack sourceWrites targetWrites next =>
    rw [targetStep]
    simp only [returnValues, targetStack, targetWrites, MatchStep]
    let reached : State World := ⟨{ srcFrame.frame with regs := srcRegs }, srcRest, site.originalReturn.process⟩
    have takes : step runtime source site.originalReturn = .next [] reached :=
      sourceStep.trans (by simp only [returnValues, sourceStack, sourceWrites, reached])
    refine ⟨events ++ [], reached, path.append (.next takes (.refl _)), ?_, next⟩
    simpa only [List.append_nil, eraseInternalEvents, List.filter_nil] using hidden

/-- A reachable-site certificate identifies silent speculative execution,
the original-entry fallback, the boxed return, and unchanged linked code. -/
inductive Site (runtime : Runtime World) (source target : Program)
    {p q : ssa.SsaProgram} {wi si : Usize} (out : Production p q wi si)
    (related : State World → State World → Prop) (s t : State World) : Prop where
  | attempt {t'} : ReplayStep runtime target t t' → related s t' → Site runtime source target out related s t
  | fallback : FallbackSite runtime target out related s t → Site runtime source target out related s t
  | success : SuccessSite runtime source target out related s t → Site runtime source target out related s t
  | retained : MatchStep (step runtime source) related s (step runtime target t) →
      Site runtime source target out related s t

/-- A successful extracted `spec_return` preserves finite language traces
and the final result under the linked reachable-site simulation. The site
certificate supplies operand/shadow, continuation and retained-code
correspondence. Runtime charges in the discarded attempt are erased. -/
theorem semantic_refinement (runtime : Runtime World)
    {p q : ssa.SsaProgram} {wi si : Usize} {facts updated : opt.facts.Facts}
    {st st' : opt.OptStats} (run : opt.specret.spec_return p facts wi st = Aeneas.Std.Result.ok (some si, q, updated, st'))
    (source target : Program) (s₀ t₀ : State World)
    (related : State World → State World → Prop) (entry : related s₀ t₀)
    (cover : ∀ out : Production p q wi si, ∀ s t,
      PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t →
      related s t → Site runtime source target out related s t) :
    Refines runtime source target s₀ t₀ := by
  obtain ⟨out⟩ := production run
  have stepAgreement (s t) (reached : PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t)
      (same : related s t) : MatchStep (step runtime source) related s (step runtime target t) := by
    cases cover out s t reached same with
    | attempt replay relates => exact replay.matches relates
    | fallback site => exact site.matches
    | success site => exact site.matches
    | retained matchStep => exact matchStep
  exact ⟨observable_trace_refines_paired runtime source target related s₀ t₀ entry stepAgreement,
    fun _ _ _ completed => NativeTco.matched_final_run stepAgreement ⟨[], [], .refl _, .refl _, rfl⟩ entry completed⟩

end BeamcProofs.Opt.Extracted.Specret
