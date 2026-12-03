import BeamcProofs.Opt.Extracted.DualAbiResults
import BeamcProofs.Opt.Extracted.DualAbi

namespace BeamcProofs.Opt.Extracted.DualAbi

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open Specret (Functions Instructions Values open_row written_row)
open MergeBlocks (clone_term)

/-- The accepted direct-call edit keeps its exception edge. The production
argument and destination passes feed the new call and append its boxes. -/
structure DirectCallEdit (caller worker : Usize) (sp sr : Slice ssa.ValType) (oldParams oldReturns : Types)
    (args dsts : Values) (failure : Option ssa.BlockId) (before after : Instructions)
    (resultFunctions : Functions) (updated : opt.facts.Facts) where
  initialFunctions : Functions
  argumentFacts : opt.facts.Facts
  preparedFunctions : Functions
  stop : ssa.BlockId
  prelude : Instructions
  workerArgs : Values
  boxingFacts : opt.facts.Facts
  argumentRewrite : opt.dualabi.redirect_calls_loop0_loop0_loop0 initialFunctions argumentFacts caller
    sp oldParams before args stop (alloc.vec.Vec.with_capacity ssa.ValId args.len) 0#usize =
    ok (preparedFunctions, boxingFacts, prelude, workerArgs)
  workerDsts : Values
  boxes : Instructions
  resultRewrite : opt.dualabi.redirect_calls_loop0_loop0_loop1 preparedFunctions boxingFacts caller sr oldReturns dsts
    0#usize (alloc.vec.Vec.with_capacity ssa.ValId dsts.len) (alloc.vec.Vec.new ssa.SsaInstr) =
    ok (resultFunctions, updated, workerDsts, boxes)
  emitted : after.val = prelude.val ++ [.CallDirect workerDsts (UScalar.cast .U32 worker) workerArgs failure] ++ boxes.val

theorem direct_call_production {caller wrapper worker i j : Usize} {sp sr : Slice ssa.ValType}
    {oldParams oldReturns : Types} {boxed : alloc.vec.Vec Bool} {input before after : Instructions}
    {fs fs' : Functions} {facts updated : opt.facts.Facts} {stop stop' : Option ssa.BlockId}
    {callee : ssa.FuncId} {args dsts : Values} {failure : Option ssa.BlockId}
    (row : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr) input i =
      ok (.CallDirect dsts callee args failure))
    (targets : UScalar.cast .Usize callee = wrapper)
    (proven : opt.dualabi.args_proven facts caller args.deref sp oldParams.deref boxed.deref = ok true)
    (run : opt.dualabi.redirect_calls_loop0_loop0.body caller wrapper worker sp sr oldParams oldReturns boxed
      input fs facts stop before i = ok (.cont (fs', updated, stop', after, j))) :
    Nonempty (DirectCallEdit caller worker sp sr oldParams oldReturns args dsts failure before after fs' updated) := by
  simp only [opt.dualabi.redirect_calls_loop0_loop0.body, row, bind_ok, lift, targets, proven, ↓reduceIte] at run
  split at run
  · obtain ⟨⟨_, _, unreachable⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, _, _, _⟩, argumentRewrite, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, _, _, _⟩, resultRewrite, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, call, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, postlude, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    have copied := append_return_boxes postlude
    exact ⟨{
      initialFunctions := _
      argumentFacts := facts
      preparedFunctions := _
      stop := unreachable
      prelude := _
      workerArgs := _
      boxingFacts := _
      argumentRewrite
      workerDsts := _
      boxes := _
      resultRewrite
      emitted := copied.trans (congrArg (· ++ _) (push_ok _ _ _ call)) }⟩
  · cases Result.ok_injective run

/-- The rewritten tail call uses the caller's return convention. Its
published terminator reads the converted argument slots from the real loop. -/
structure TailCallEdit (caller worker block : Usize) (sp : Slice ssa.ValType) (oldParams : Types)
    (finalFunctions : Functions) (updated : opt.facts.Facts) where
  callee : ssa.FuncId
  args : Values
  beforeFunction : ssa.SsaFunction
  workerFunction : ssa.SsaFunction
  sourceBlock : ssa.SsaBlock
  sourceTerm : sourceBlock.term = .TailCallDirect callee args
  sameReturns : alloc.vec.partial_eq.PartialEqVec.eq ssa.ValType.Insts.CoreCmpPartialEqValType
    beforeFunction.ret_types workerFunction.ret_types = ok true
  preparedFunctions : Functions
  facts : opt.facts.Facts
  stop : ssa.BlockId
  workerArgs : Values
  afterArguments : Functions
  argumentRewrite : opt.dualabi.redirect_calls_loop0_loop1 preparedFunctions facts caller sp oldParams block args
    stop (alloc.vec.Vec.with_capacity ssa.ValId args.len) 0#usize = ok (afterArguments, updated, workerArgs)
  afterFunction : ssa.SsaFunction
  afterBlock : ssa.SsaBlock
  finalCaller : finalFunctions.val[caller.val]? = some afterFunction
  finalBlock : afterFunction.blocks.val[block.val]? = some afterBlock
  finalTerm : afterBlock.term = .TailCallDirect (UScalar.cast .U32 worker) workerArgs

/-- The ordinary-instruction pass starts from the real block's old code.
After its result is installed, the optional tail edit sees that updated block. -/
structure CallBlockEdit (caller wrapper worker b : Usize) (sp sr : Slice ssa.ValType)
    (oldParams oldReturns : Types) (boxed : alloc.vec.Vec Bool) (before after : Functions)
    (facts updated : opt.facts.Facts) (stop : Option ssa.BlockId) where
  inputFunction : ssa.SsaFunction
  inputBlock : ssa.SsaBlock
  inputAt : before.val[caller.val]? = some inputFunction
  blockAt : inputFunction.blocks.val[b.val]? = some inputBlock
  stripped : Functions
  instructionFunctions : Functions
  instructionFacts : opt.facts.Facts
  instructionStop : Option ssa.BlockId
  emitted : Instructions
  instructionRewrite : opt.dualabi.redirect_calls_loop0_loop0 stripped facts caller wrapper worker sp sr oldParams
    oldReturns boxed stop inputBlock.instrs (alloc.vec.Vec.with_capacity ssa.SsaInstr inputBlock.instrs.len) 0#usize =
    ok (instructionFunctions, instructionFacts, instructionStop, emitted)
  currentFunctions : Functions
  currentCaller : ssa.SsaFunction
  currentBlock : ssa.SsaBlock
  currentCallerAt : currentFunctions.val[caller.val]? = some currentCaller
  currentBlockAt : currentCaller.blocks.val[b.val]? = some currentBlock
  instructionsInstalled : currentBlock.instrs = emitted
  tailRewrite : ∀ {callee args target}, currentBlock.term = .TailCallDirect callee args →
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction) currentFunctions worker = ok target →
    alloc.vec.partial_eq.PartialEqVec.eq ssa.ValType.Insts.CoreCmpPartialEqValType
      currentCaller.ret_types target.ret_types = ok true →
    UScalar.cast .Usize callee = wrapper →
    opt.dualabi.args_proven instructionFacts caller args.deref sp oldParams.deref boxed.deref = ok true →
    Nonempty (TailCallEdit caller worker b sp oldParams after updated)

set_option maxHeartbeats 1600000 in
theorem block_redirection_production {caller wrapper worker b next nb : Usize} {sp sr : Slice ssa.ValType}
    {oldParams oldReturns : Types} {boxed : alloc.vec.Vec Bool} {before after : Functions}
    {facts updated : opt.facts.Facts} {stop nextStop : Option ssa.BlockId}
    (run : opt.dualabi.redirect_calls_loop0.body caller wrapper worker sp sr oldParams oldReturns boxed
      nb before facts stop b = ok (.cont (after, updated, nextStop, next))) :
    Nonempty (CallBlockEdit caller wrapper worker b sp sr oldParams oldReturns boxed before after facts updated stop) := by
  simp only [opt.dualabi.redirect_calls_loop0.body, core.mem.replace, clone_term, lift, bind_ok] at run
  split at run
  · obtain ⟨⟨inputFunction, _⟩, inputOpened, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨inputBlock, _⟩, blockOpened, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨instructionFunctions, instructionFacts, instructionStop, emitted⟩, rewritten, run⟩ :=
      (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨editedCaller, patchCaller⟩, openedCaller, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨editedBlock, patchBlock⟩, openedBlock, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨currentCaller, callerRead, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨currentBlock, blockRead, run⟩ := (bind_eq_ok _ _ _).mp run
    have currentShape : currentCaller = { editedCaller with blocks := patchBlock { editedBlock with instrs := emitted } } :=
      Option.some.inj ((Specret.read_row callerRead).symm.trans (written_row openedCaller))
    have installed : currentBlock.instrs = emitted := by
      have selected := Specret.read_row blockRead
      rw [currentShape] at selected
      have same := Option.some.inj (selected.symm.trans (written_row openedBlock))
      exact congrArg ssa.SsaBlock.instrs same
    refine ⟨{
      inputFunction
      inputBlock
      inputAt := (open_row inputOpened).1
      blockAt := (open_row blockOpened).1
      stripped := _
      instructionFunctions
      instructionFacts
      instructionStop
      emitted
      instructionRewrite := rewritten
      currentFunctions := _
      currentCaller
      currentBlock
      currentCallerAt := Specret.read_row callerRead
      currentBlockAt := Specret.read_row blockRead
      instructionsInstalled := installed
      tailRewrite := ?_ }⟩
    intro callee args target tail targetRead sameReturns targets proven
    simp only [tail, targetRead, sameReturns, targets, proven, bind_ok, ↓reduceIte] at run
    obtain ⟨⟨_, _, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, _, workerArgs⟩, converted, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨selected, _⟩, workerCaller, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨selectedBlock, _⟩, workerBlock, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    exact ⟨{
      callee
      args
      beforeFunction := currentCaller
      workerFunction := target
      sourceBlock := currentBlock
      sourceTerm := tail
      sameReturns
      preparedFunctions := _
      facts := instructionFacts
      stop := _
      workerArgs
      afterArguments := _
      argumentRewrite := converted
      afterFunction := { selected with blocks := _ }
      afterBlock := { selectedBlock with term := .TailCallDirect (UScalar.cast .U32 worker) workerArgs }
      finalCaller := written_row workerCaller
      finalBlock := written_row workerBlock
      finalTerm := rfl }⟩
  · cases Result.ok_injective run

/-- The original block scan records every completed production caller edit
in the order in which it consumes the caller's blocks. -/
inductive CallerSequence (caller : Usize) (spec : opt.dualabi.Spec) (boxed : alloc.vec.Vec Bool)
    (source : Functions) : Functions → Prop where
  | initial : CallerSequence caller spec boxed source source
  | advance {b : Usize} {cur next : Functions} {known updated : opt.facts.Facts}
      {stop : Option ssa.BlockId} :
      CallerSequence caller spec boxed source cur →
      CallBlockEdit caller spec.wrapper spec.worker b spec.params.deref spec.rets.deref spec.orig_params
        spec.orig_rets boxed cur next known updated stop → CallerSequence caller spec boxed source next

private theorem caller_sequence {caller nb : Usize} {spec : opt.dualabi.Spec} {boxed : alloc.vec.Vec Bool}
    {before after : Functions} {facts updated : opt.facts.Facts} {last : Option ssa.BlockId}
    (run : opt.dualabi.redirect_calls_loop0 before facts caller spec.wrapper spec.worker spec.params.deref
      spec.rets.deref spec.orig_params spec.orig_rets boxed none nb 0#usize = ok (after, updated, last)) :
    CallerSequence caller spec boxed before after := by
  unfold opt.dualabi.redirect_calls_loop0 at run
  refine loop_partial _ (fun (cur, _, _, _) => CallerSequence caller spec boxed before cur)
    (fun (cur, _, _) => CallerSequence caller spec boxed before cur) ?_ _ .initial _ run
  rintro ⟨cur, _, _, _⟩ prior
  constructor
  · intro out stop
    simp only [opt.dualabi.redirect_calls_loop0.body, core.mem.replace, clone_term, lift, bind_ok] at stop
    split at stop
    · iterate 7
        obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
      split at stop
      all_goals try solve
        | simp [bind_eq_ok] at stop
      obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
      obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
      split at stop
      · split at stop
        · obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
          split at stop <;> simp [bind_eq_ok] at stop
        · simp [bind_eq_ok] at stop
      · simp [bind_eq_ok] at stop
    · cases Result.ok_injective stop
      exact prior
  · rintro ⟨_, _, _, _⟩ step
    obtain ⟨edited⟩ := block_redirection_production step
    exact .advance prior edited

theorem redirect_caller_production {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts} {caller : Usize}
    {spec : opt.dualabi.Spec} (run : opt.dualabi.redirect_calls p facts caller spec = ok (q, updated)) :
    ∃ (original : ssa.SsaFunction) (boxed : alloc.vec.Vec Bool),
      p.functions.val[caller.val]? = some original ∧ opt.dualabi.float_boxed original spec.params.deref = ok boxed ∧
      q = { p with functions := q.functions } ∧ CallerSequence caller spec boxed p.functions q.functions := by
  simp only [opt.dualabi.redirect_calls, val_types_clone, bind_ok] at run
  obtain ⟨original, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨boxed, floatBoxed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _, unreachable⟩, rewritten, run⟩ := (bind_eq_ok _ _ _).mp run
  have sequence := caller_sequence rewritten
  cases unreachable
  case some =>
    simp only [core.option.Option.is_some] at run
    iterate 3
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    exact ⟨original, boxed, Specret.read_row read, floatBoxed, rfl, sequence⟩
  case none =>
    simp only [core.option.Option.is_some] at run
    cases Result.ok_injective run
    exact ⟨original, boxed, Specret.read_row read, floatBoxed, rfl, sequence⟩

end BeamcProofs.Opt.Extracted.DualAbi
