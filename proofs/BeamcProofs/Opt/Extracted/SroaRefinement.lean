import BeamcProofs.Opt.Extracted.SroaAssembly
import BeamcProofs.Opt.Extracted.SroaPass
import BeamcProofs.Opt.Extracted.SroaSimulation
import BeamcProofs.Opt.Extracted.SpecretRefinement
import BeamcProofs.Opt.FullPassSound.Gvn.ReferenceLink

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open ForwardRewrite ProgramSimulation LiftCfgSimulation
open FullPassSound.Gvn (ReferenceFunctionCode linked_reference_function_at)

variable {World : Type}

local elab "sroaModuleLayout" : term => do
  let owner := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore owner (owner.append `moduleLayout))

private def entryParameters (f : ssa.SsaFunction) : List ssa.ValId :=
  (f.blocks.val.head?.map (·.params.val)).getD []

/-- At a forwarded projection, the same element comes from the target
worker's parallel return results. The source can still take its old
`TupleGet` step before matching the retained computation. -/
structure ProjectionSite (runtime : Runtime World) (source target : Program)
    {p q : ssa.SsaProgram} {fi : Usize} {arity : U32} (out : AppliedOne p q fi arity)
    (related : State World → State World → Prop) (s t : State World) where
  before : Specret.Functions
  after : Specret.Functions
  caller : Usize
  tuple : ssa.ValId
  edit : CallEdit before after caller fi p.functions.len arity tuple
  tupleInput : Operand
  index : Nat
  dst : Nat
  slot : Nat
  elements : List FullVal
  value : FullVal
  valuesWidth : elements.length = arity.val
  slots : List Nat
  resultsOrdered : slots.length = edit.results.val.length
  prior : RegFile
  writes : prior.writeMany slots elements = some t.frame.regs
  unique : slots.Nodup
  selectedSlot : slots[index]? = some slot
  selectedValue : elements[index]? = some value
  sourceCode : CoreToFullSsa.codeAt source s = some (.prim ⟨.tupleGet index, [tupleInput], [dst], none⟩)
  tupleRead : tupleInput.read s.frame.regs = some (.tuple elements)
  afterProjection : MatchStep (step runtime source) related
    (s.advance.withRegs (s.frame.regs.write dst value)) (step runtime target t)

theorem ProjectionSite.matches {runtime : Runtime World} {source target : Program}
    {p q : ssa.SsaProgram} {fi : Usize} {arity : U32} {out : AppliedOne p q fi arity}
    {related : State World → State World → Prop} {s t : State World}
    (site : ProjectionSite runtime source target out related s t) :
    MatchStep (step runtime source) related s (step runtime target t) := by
  have selected := returned_slot site.writes site.unique site.selectedSlot site.selectedValue
  have projected := projection_step (runtime := runtime) (t := t)
    site.sourceCode site.tupleRead site.selectedValue selected
  exact MatchStep.prepend_silent (.next projected.1 (.refl _)) site.afterProjection

structure MultiReturnValues (related : State World → State World → Prop) (s t : State World)
    (sourceOperands targetOperands : List Operand) where
  elements : List FullVal
  sourceRead : sourceOperands.mapM (Operand.read s.frame.regs) = some [.tuple elements]
  targetRead : targetOperands.mapM (Operand.read t.frame.regs) = some elements
  sourceCaller : Continuation
  targetCaller : Continuation
  sourceRest : List Continuation
  targetRest : List Continuation
  sourceStack : s.stack = sourceCaller :: sourceRest
  targetStack : t.stack = targetCaller :: targetRest
  sourceRegs : RegFile
  targetRegs : RegFile
  originalReturn : sourceCaller.frame.regs.writeMany
    (sourceCaller.workerDsts.getD [sourceCaller.dst]) [.tuple elements] = some sourceRegs
  workerReturn : targetCaller.frame.regs.writeMany
    (targetCaller.workerDsts.getD [targetCaller.dst]) elements = some targetRegs
  joined : related ⟨{ sourceCaller.frame with regs := sourceRegs }, sourceRest, s.process⟩
    ⟨{ targetCaller.frame with regs := targetRegs }, targetRest, t.process⟩

/-- Direct return replay also supports worker rows changed by the subsequent
call-forwarding sweep. The caller supplies the two linked terminators. -/
structure MultiReturnSite (runtime : Runtime World) (source target : Program)
    {p q : ssa.SsaProgram} {fi : Usize} {arity : U32} (out : AppliedOne p q fi arity)
    (related : State World → State World → Prop) (s t : State World) where
  blockIndex : Nat
  oldRow : ssa.SsaBlock
  original : out.original.blocks.val[blockIndex]? = some oldRow
  sourceOperands : List Operand
  targetOperands : List Operand
  sourceCode : CoreToFullSsa.codeAt source s = some (.control (.retMany sourceOperands))
  targetCode : CoreToFullSsa.codeAt target t = some (.control (.retMany targetOperands))
  values : MultiReturnValues related s t sourceOperands targetOperands

/-- When the final arena retains the appended worker, its original rewrite
determines both return operands. The site supplies the live values and
continuations at the two corresponding terminator PCs. -/
structure InstalledReturnSite (runtime : Runtime World) (source target : Program)
    {p q : ssa.SsaProgram} {fi : Usize} {arity : U32} (out : AppliedOne p q fi arity)
    (related : State World → State World → Prop) (s t : State World) where
  blockIndex : Nat
  oldRow : ssa.SsaBlock
  original : out.original.blocks.val[blockIndex]? = some oldRow
  installed : q.functions.val[p.functions.len.val]? = some out.worker
  tuple : ssa.ValId
  returnsTuple : opt.sroa.return_value oldRow.term = ok (true, some tuple)
  originalBase : Nat
  workerBase : Nat
  sourceExternal : Exports
  targetExternal : Exports
  sourceLowered : CoreToFullSsa.program p sourceExternal = some source
  targetLowered : CoreToFullSsa.program q targetExternal = some target
  sourceLayout : (out.original, originalBase) ∈ sroaModuleLayout p out.original.mod_atom.val
  targetLayout : (out.worker, workerBase) ∈ sroaModuleLayout q out.worker.mod_atom.val
  sourceModule : s.currentModule = out.original.mod_atom.val
  targetModule : t.currentModule = out.worker.mod_atom.val
  sourcePc : s.frame.point.pc = CoreToFullSsa.blockPc out.original originalBase blockIndex +
    oldRow.instrs.val.length
  targetPc : t.frame.point.pc = CoreToFullSsa.blockPc out.worker workerBase blockIndex +
    oldRow.instrs.val.length
  values : ∀ operands, opt.sroa.tuple_elems out.original out.candidate.definitions.deref tuple =
    ok (some operands) → MultiReturnValues related s t [CoreToFullSsa.operand (entryParameters out.original) tuple]
      (operands.val.map (CoreToFullSsa.operand (entryParameters out.worker)))

/-- The worker row and its structural rewrite are already certified by
the actual SROA application. -/
theorem MultiReturnSite.worker_rewrite {p q : ssa.SsaProgram} {fi : Usize} {arity : U32}
    (out : AppliedOne p q fi arity) {index : Nat} {source : ssa.SsaBlock}
    (original : out.original.blocks.val[index]? = some source) :
    ∃ row, out.worker.blocks.val[index]? = some row ∧
      WorkerReturn out.original out.candidate.definitions arity source row :=
  out.returnRows _ _ original

theorem MultiReturnSite.matches {runtime : Runtime World} {source target : Program}
    {p q : ssa.SsaProgram} {fi : Usize} {arity : U32} {out : AppliedOne p q fi arity}
    {related : State World → State World → Prop} {s t : State World}
    (site : MultiReturnSite runtime source target out related s t) :
    MatchStep (step runtime source) related s (step runtime target t) := by
  have sourceReturn := control_return_step runtime source s site.sourceCode site.values.sourceRead
    site.values.sourceStack site.values.originalReturn
  have targetReturn := control_return_step runtime target t site.targetCode site.values.targetRead
    site.values.targetStack site.values.workerReturn
  rw [targetReturn.step_eq]
  refine ⟨(charge runtime.sliceReds s.process.reds 0).1, _, .next sourceReturn.step_eq (.refl _),
    ?_, site.values.joined⟩
  simp [charge]

theorem InstalledReturnSite.matches {runtime : Runtime World} {source target : Program}
    {p q : ssa.SsaProgram} {fi : Usize} {arity : U32} {out : AppliedOne p q fi arity}
    {related : State World → State World → Prop} {s t : State World}
    (site : InstalledReturnSite runtime source target out related s t) :
    MatchStep (step runtime source) related s (step runtime target t) := by
  obtain ⟨originalCode, _, _⟩ := linked_reference_function_at site.sourceLowered
    (List.mem_of_getElem? out.originalAt) site.sourceLayout
  obtain ⟨workerCode, _, _⟩ := linked_reference_function_at site.targetLowered
    (List.mem_of_getElem? site.installed) site.targetLayout
  have sourceParams : originalCode.entry.params.val = entryParameters out.original := by
    simp [entryParameters, originalCode.entryRead]
  have targetParams : workerCode.entry.params.val = entryParameters out.worker := by
    simp [entryParameters, workerCode.entryRead]
  obtain ⟨row, stored, rewritten⟩ := MultiReturnSite.worker_rewrite out site.original
  obtain ⟨_, originalOperands, originalTerm, singleton⟩ := return_value_sound site.returnsTuple
  obtain ⟨original, originalAt, loweredOriginal⟩ := originalCode.terminator_at site.original
  rw [originalTerm] at loweredOriginal
  have decodedSource : original = .retMany [CoreToFullSsa.operand (entryParameters out.original) site.tuple] := by
    simpa only [CoreToFullSsa.term, singleton, List.map_cons, List.map_nil, Option.some.injEq, sourceParams]
      using loweredOriginal.symm
  have sourceCode : CoreToFullSsa.codeAt source s =
      some (.control (.retMany [CoreToFullSsa.operand (entryParameters out.original) site.tuple])) := by
    simpa only [CoreToFullSsa.codeAt, site.sourceModule, site.sourcePc, decodedSource] using originalAt
  cases rewritten with
  | retained skipped =>
    simp [site.returnsTuple] at skipped
  | @elements tuple values operands term single found _ =>
    have sameValues := ssa.SsaTerm.Return.inj (originalTerm.symm.trans term)
    have same : originalOperands.val = [tuple] := by rw [sameValues, single]
    have sameTuple : site.tuple = tuple := (List.cons.inj (singleton.symm.trans same)).1
    have reads := site.values operands (sameTuple.symm ▸ found)
    obtain ⟨worker, workerAt, loweredWorker⟩ := workerCode.terminator_at stored
    have decodedWorker : worker = .retMany (operands.val.map (CoreToFullSsa.operand (entryParameters out.worker))) := by
      exact (Option.some.inj loweredWorker.symm).trans (by rw [targetParams])
    have targetCode : CoreToFullSsa.codeAt target t =
        some (.control (.retMany (operands.val.map (CoreToFullSsa.operand (entryParameters out.worker))))) := by
      simpa only [CoreToFullSsa.codeAt, site.targetModule, site.targetPc, decodedWorker] using workerAt
    exact MultiReturnSite.matches ⟨site.blockIndex, site.oldRow, site.original, _, _, sourceCode, targetCode, reads⟩

/-- The original-signature wrapper performs the allocation from the
worker result vector while the original machine already holds that tuple. -/
structure ReconstructionSite (runtime : Runtime World) (target : Program)
    {p q : ssa.SsaProgram} {fi : Usize} {arity : U32} (out : AppliedOne p q fi arity)
    (related : State World → State World → Prop) (s t : State World) where
  elements : List FullVal
  width : elements.length = arity.val
  parameters : List ssa.ValId
  sourceTuple : Operand
  originalValue : sourceTuple.read s.frame.regs = some (.tuple elements)
  targetLayout : CoreToFullSsa.codeAt target t = some (.prim ⟨.makeTuple,
    out.wrapperCode.results.val.map (CoreToFullSsa.operand parameters),
    [CoreToFullSsa.slot parameters out.wrapperCode.boxedId], none⟩)
  targetValues : (out.wrapperCode.results.val.map (CoreToFullSsa.operand parameters)).mapM
    (Operand.read t.frame.regs) = some elements
  joined : related s (t.advance.withRegs
    (t.frame.regs.write (CoreToFullSsa.slot parameters out.wrapperCode.boxedId) (.tuple elements)))

theorem ReconstructionSite.matches {runtime : Runtime World} {source target : Program}
    {p q : ssa.SsaProgram} {fi : Usize} {arity : U32} {out : AppliedOne p q fi arity}
    {related : State World → State World → Prop} {s t : State World}
    (site : ReconstructionSite runtime target out related s t) :
    MatchStep (step runtime source) related s (step runtime target t) := by
  have built := reconstruction_step (runtime := runtime) site.targetLayout site.targetValues
  exact built.1.matches site.joined

/-- Reachable sites distinguish the altered return representation,
forwarded projections, and reconstruction at calls using the wrapper. -/
inductive Site (runtime : Runtime World) (source target : Program)
    {p q : ssa.SsaProgram} {fi : Usize} {arity : U32} (out : AppliedOne p q fi arity)
    (related : State World → State World → Prop) (s t : State World) : Prop where
  | projection : ProjectionSite runtime source target out related s t → Site runtime source target out related s t
  | returns : MultiReturnSite runtime source target out related s t → Site runtime source target out related s t
  | installedReturn : InstalledReturnSite runtime source target out related s t → Site runtime source target out related s t
  | reconstruct : ReconstructionSite runtime target out related s t → Site runtime source target out related s t
  | internal {t'} : Specret.ReplayStep runtime target t t' → related s t' → Site runtime source target out related s t
  | retained : MatchStep (step runtime source) related s (step runtime target t) → Site runtime source target out related s t

/-- The linked site certificate for an actual tuple-return application
supplies the reachable frame and operand correspondence. -/
structure ApplicationLink (runtime : Runtime World) (source target : Program) (s₀ t₀ : State World)
    {p q : ssa.SsaProgram} {fi : Usize} {arity : U32} (out : AppliedOne p q fi arity) where
  related : State World → State World → Prop
  entry : related s₀ t₀
  cover : ∀ s t, PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t →
    related s t → Sroa.Site runtime source target out related s t

/-- One actual application refines finite language observations and
terminating results under its linked reachable-site certificate. -/
theorem ApplicationLink.refines {runtime : Runtime World} {source target : Program} {s₀ t₀ : State World}
    {p q : ssa.SsaProgram} {fi : Usize} {arity : U32} {out : AppliedOne p q fi arity}
    (linked : ApplicationLink runtime source target s₀ t₀ out) : Refines runtime source target s₀ t₀ := by
  have matching (s t) (reachable : PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t)
      (related : linked.related s t) : MatchStep (step runtime source) linked.related s (step runtime target t) := by
    cases linked.cover s t reachable related with
    | projection site => exact site.matches
    | returns site => exact site.matches
    | installedReturn site => exact site.matches
    | reconstruct site => exact site.matches
    | internal silent paired => exact silent.matches paired
    | retained steps => exact steps
  exact ⟨observable_trace_refines_paired runtime source target linked.related s₀ t₀ linked.entry matching,
    fun _ _ _ done => NativeTco.matched_final_run matching ⟨[], [], .refl _, .refl _, rfl⟩ linked.entry done⟩

/-- Composing the certificates in the actual production plan order proves
refinement for the entire extracted `sroa` entrypoint. -/
theorem semantic_refinement (runtime : Runtime World)
    {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
    {plans : Slice witness.SroaReturnPlan} {visited marked : opt.util.BitSet}
    {wrappers more : alloc.vec.Vec U32} {count : U32}
    (run : opt.sroa.sroa p facts plans visited wrappers = ok (count, q, updated, marked, more))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (link : ∀ {before after fi arity} (out : AppliedOne before after fi arity),
      Nonempty (ApplicationLink runtime (program before) (program after) (initial before) (initial after) out)) :
    Refines runtime (program p) (program q) (initial p) (initial q) := by
  obtain ⟨_, callers, _, executed⟩ := production_sequence run
  have along {finish : ssa.SsaProgram} {i : Usize} (sequence : PlanSequence plans callers p i finish) :
      Refines runtime (program p) (program finish) (initial p) (initial finish) := by
    induction sequence with
    | initial => exact ⟨fun _ seen => seen, fun fuel events _ finished => ⟨fuel, events, finished, rfl⟩⟩
    | advance _ action _ previous =>
      cases action with
      | skip same => simpa only [same] using previous
      | @apply plan fi worker _ _ _ _ _ read _ accepted actual =>
        obtain ⟨candidate⟩ := candidate_sound accepted
        obtain ⟨out⟩ := apply_one_production read candidate actual
        obtain ⟨linked⟩ := link out
        exact previous.trans linked.refines
  exact along executed

end BeamcProofs.Opt.Extracted.Sroa
