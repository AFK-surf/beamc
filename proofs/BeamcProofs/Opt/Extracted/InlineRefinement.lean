import BeamcProofs.Opt.Extracted.InlineSimulation
import BeamcProofs.Opt.Extracted.InlineSite
import BeamcProofs.Opt.Extracted.InlineTail

namespace BeamcProofs.Opt.Extracted.InlineRefinement

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open ForwardRewrite ProgramSimulation LiftCfgSimulation
open InlineLayout InlineValues InlineSite InlineTail InlineSimulation
open InstDceFull (readArguments writeArguments)

private theorem before_tails_row {functions : Functions} {caller : Usize} {original : ssa.SsaFunction}
    {blocks : Blocks} {n : Nat} {row : ssa.SsaBlock}
    (fn : functions.val[caller.val]? = some original) (present : blocks.val[n]? = some row) :
    rowAt (functions.set caller {original with blocks}) caller n = some row := by
  have inside := (List.getElem?_eq_some_iff.mp fn).1
  simp only [rowAt, alloc.vec.Vec.set_val_eq, List.getElem?_set_self inside, Option.bind_some, present]

private theorem base_after {continuation base : U32}
    (sum : continuation + 1#u32 = ok base) : base.val = continuation.val + 1 := by
  have add := UScalar.add_equiv continuation 1#u32
  rw [sum] at add
  exact add.2.1

/-- The finalized caller still has the production split and continuation
rows after the tail-call repair pass. -/
theorem caller_rows {functions finished : Functions} {facts updated : opt.facts.Facts}
    {caller block index : Usize} {callee : ssa.SsaFunction} {map dests jumpArgs : Values}
    {preds : Bool} (layout : Splice functions facts caller block index callee map preds dests jumpArgs finished updated)
    (representable : layout.continuation.val = layout.originalFn.blocks.val.length) :
    rowAt finished caller block.val =
      some { layout.original with instrs := layout.headCode, term := .Jump layout.base jumpArgs } ∧
    rowAt finished caller layout.continuation.val =
      some ⟨layout.continuation, dests, layout.rest, layout.original.term⟩ := by
  have length := (List.getElem?_eq_some_iff.mp layout.originalAt).1
  have base := base_after layout.baseId
  have preserve := layout.copies.layout.2.1
  have priorLength : layout.oldWithContinuation.val.length = layout.originalFn.blocks.val.length + 1 := by
    simp [layout.split]
  constructor
  · have changed : layout.withCallee.val[block.val]? =
        some { layout.original with instrs := layout.headCode, term := .Jump layout.base jumpArgs } := by
      rw [preserve _ (by omega), layout.split,
        List.getElem?_append_left (by simpa using length), List.getElem?_set_self length]
    exact tail_preserves (.inl (by omega)) (before_tails_row layout.callerAt changed) layout.finishedTails
  · have suffix : layout.withCallee.val[layout.continuation.val]? =
        some ⟨layout.continuation, dests, layout.rest, layout.original.term⟩ := by
      rw [preserve _ (by omega), layout.split, representable,
        List.getElem?_append_right (by simp)]
      simp
    exact tail_preserves (.inl (by omega)) (before_tails_row layout.callerAt suffix) layout.finishedTails

/-- An original callee Return follows the renamed arguments into the
actual installed continuation, and tail-call repair leaves that row. -/
theorem return_row {functions finished : Functions} {facts updated : opt.facts.Facts}
    {caller block index : Usize} {callee : ssa.SsaFunction} {map dests jumpArgs : Values}
    {preds : Bool} (layout : Splice functions facts caller block index callee map preds dests jumpArgs finished updated)
    (representable : layout.continuation.val = layout.originalFn.blocks.val.length)
    {q : Usize} {original : ssa.SsaBlock} {returns : Values}
    (read : callee.blocks.val[q.val]? = some original) (term : original.term = .Return returns) :
    ∃ (row : ssa.SsaBlock) (renamed : Values),
      rowAt finished caller (layout.base.val + q.val) = some row ∧
      row.term = .Jump layout.continuation renamed ∧
      opt.ir.term_subst_uses (.Return returns) map.deref = ok (.Return renamed) := by
  have inside := (List.getElem?_eq_some_iff.mp read).1
  obtain ⟨row, placed, ⟨copied⟩⟩ := layout.copies.layout.2.2 q inside
  have originalEq := Option.some.inj (copied.read.symm.trans read)
  obtain ⟨renamed, mapped, jump⟩ := copied.return_jump ((congrArg ssa.SsaBlock.term originalEq).trans term)
  have base : layout.base.val = layout.oldWithContinuation.val.length := by
    rw [base_after layout.baseId, representable]
    simp [layout.split]
  rw [← base] at placed
  exact ⟨row, renamed,
    tail_preserves (.inr ⟨_, _, jump⟩) (before_tails_row layout.callerAt placed) layout.finishedTails,
    jump, mapped⟩

variable {World : Type}

/-- The target's forward edge is read from the rewritten caller.
Both entry strategies use the genuine source call. The site relation
records either paired argument writes or direct aliases of live values. -/
structure EnterSite (runtime : Runtime World) (source target : Program)
    {p q : ssa.SsaProgram} {facts facts' : opt.facts.Facts} {key : opt.inline.InlineKey}
    (out : Production p q facts facts' key) (related : State World → State World → Prop)
    (s t : State World) where
  sourcePoint : Point
  sourceBase : Nat
  sourceEntry : List ssa.ValId
  sourcePc : s.frame.point.pc =
    CoreToFullSsa.blockPc out.caller sourceBase out.block.val + out.index.val
  call : CallSite source s (out.args.val.map (CoreToFullSsa.operand sourceEntry)) sourcePoint
  arguments : List FullVal
  sourceReads : (out.args.val.map (CoreToFullSsa.operand sourceEntry)).mapM (Operand.read s.frame.regs) =
    some arguments
  /-- An inlined import call is not `erlang:apply/2,3` (which `invokeExport` unwraps instead of
  entering the export; the inliner refuses it by name, `InlineGuard`). -/
  notApply : ∀ m n dsts, CoreToFullSsa.codeAt source s =
      some (.control (.callImport m n (out.args.val.map (CoreToFullSsa.operand sourceEntry)) (.keepMany dsts))) →
    runtime.isApply m n arguments.length = false
  targetFn : ssa.SsaFunction
  targetRow : ssa.SsaBlock
  targetBase : Nat
  targetEntry : List ssa.ValId
  actualCaller : q.functions.val[key.caller.val]? = some targetFn
  actualRow : targetFn.blocks.val[out.block.val]? = some targetRow
  targetShape : targetRow.term = .Jump out.steps.result.base out.steps.jumpArgs
  targetPc : t.frame.point.pc = CoreToFullSsa.blockPc targetFn targetBase out.block.val +
    targetRow.instrs.val.length
  edge : Edge
  edgeProject : CoreToFullSsa.edge targetFn targetBase targetEntry out.steps.result.base out.steps.jumpArgs.val =
    some edge
  targetCode : CoreToFullSsa.codeAt target t =
    some (.control (.condBr (.constant (.bool true)) edge edge))
  bindings : List (Nat × FullVal)
  targetReads : readArguments t.frame.regs edge.arguments = some bindings
  targetForward : t.frame.point.pc < edge.target
  next : ∀ (saved : Continuation) (entered : State World),
    entered.frame.point = sourcePoint → entered.frame.regs = (fun i => arguments[i]?) →
    entered.stack = saved :: s.stack → saved.frame = s.advance.frame →
    related entered ((t.withRegs (writeArguments t.frame.regs bindings)).atPc edge.target)

theorem EnterSite.match {runtime : Runtime World} {source target : Program}
    {p q : ssa.SsaProgram} {facts facts' : opt.facts.Facts} {key : opt.inline.InlineKey}
    {out : Production p q facts facts' key} {related : State World → State World → Prop}
    {s t : State World} (site : EnterSite runtime source target out related s t) :
    MatchStep (step runtime source) related s (step runtime target t) := by
  obtain ⟨saved, entered, sourceStep, point, regs, stack, continuation⟩ :=
    site.call.enter runtime site.sourceReads site.notApply
  have targetStep := jump_step runtime target t site.targetCode site.targetReads
  have notBack := Nat.not_le_of_lt site.targetForward
  have noCharge : charge runtime.sliceReds t.process.reds 0 = ([], t.process.reds) := by
    simp [charge]
  simp only [notBack, ↓reduceIte, noCharge] at targetStep
  exact match_transfer sourceStep targetStep (site.next saved entered point regs stack continuation)

/-- An unmodified source return and the newly installed target jump
bind equal arguments, restore the paired callers, and charge each side
according to its own control transfer. -/
structure ExitSite (runtime : Runtime World) (source target : Program)
    {p q : ssa.SsaProgram} {facts facts' : opt.facts.Facts} {key : opt.inline.InlineKey}
    (out : Production p q facts facts' key) (related : State World → State World → Prop)
    (s t : State World) where
  index : Usize
  original : ssa.SsaBlock
  output : ssa.SsaBlock
  returns : Values
  renamed : Values
  originalAt : out.callee.blocks.val[index.val]? = some original
  ret : original.term = .Return returns
  outputAt : rowAt q.functions (UScalar.cast .Usize key.caller)
    (out.steps.result.base.val + index.val) = some output
  jump : output.term = .Jump out.steps.result.continuation renamed
  saved : Continuation
  rest : List Continuation
  stack : s.stack = saved :: rest
  sourceBase : Nat
  sourceEntry : List ssa.ValId
  sourcePc : s.frame.point.pc = CoreToFullSsa.blockPc out.callee sourceBase index.val + original.instrs.val.length
  sourceCode : CoreToFullSsa.codeAt source s =
    some (.control (.retMany (returns.val.map (CoreToFullSsa.operand sourceEntry))))
  values : List FullVal
  sourceRead : (returns.val.map (CoreToFullSsa.operand sourceEntry)).mapM (Operand.read s.frame.regs) =
    some values
  restored : RegFile
  returnWrites : saved.frame.regs.writeMany (saved.workerDsts.getD [saved.dst]) values = some restored
  targetFn : ssa.SsaFunction
  targetBase : Nat
  targetEntry : List ssa.ValId
  actualCaller : q.functions.val[key.caller.val]? = some targetFn
  targetPc : t.frame.point.pc =
    CoreToFullSsa.blockPc targetFn targetBase (out.steps.result.base.val + index.val) + output.instrs.val.length
  edge : Edge
  edgeProject : CoreToFullSsa.edge targetFn targetBase targetEntry
    out.steps.result.continuation renamed.val = some edge
  targetCode : CoreToFullSsa.codeAt target t =
    some (.control (.condBr (.constant (.bool true)) edge edge))
  bindings : List (Nat × FullVal)
  targetRead : readArguments t.frame.regs edge.arguments = some bindings
  results : bindings.map Prod.snd = values
  joined :
    let cost := if edge.target ≤ t.frame.point.pc then 1 else 0
    let arrived := (t.withRegs (writeArguments t.frame.regs bindings)).atPc edge.target
    let reds := (charge runtime.sliceReds t.process.reds cost).2
    related ⟨{ saved.frame with regs := restored }, rest, s.process⟩
      { arrived with process := { arrived.process with reds } }

theorem ExitSite.match {runtime : Runtime World} {source target : Program}
    {p q : ssa.SsaProgram} {facts facts' : opt.facts.Facts} {key : opt.inline.InlineKey}
    {out : Production p q facts facts' key} {related : State World → State World → Prop}
    {s t : State World} (site : ExitSite runtime source target out related s t) :
    MatchStep (step runtime source) related s (step runtime target t) := by
  exact match_transfer (control_return_step runtime source s site.sourceCode site.sourceRead site.stack site.returnWrites)
    (jump_step runtime target t site.targetCode site.targetRead) site.joined

private theorem after_entry_charge {runtime : Runtime World} {source : Program}
    {s t : State World} {cost : Nat} {related : State World → State World → Prop}
    {targetStep : TracedStep (State World)}
    (check : ControlStep runtime source s cost t)
    (rest : MatchStep (step runtime source) related t targetStep) :
    MatchStep (step runtime source) related s targetStep := by
  let charged := charge runtime.sliceReds s.process.reds cost
  have hidden : eraseInternalEvents charged.1 = [] := by
    simpa only [chargePath, List.append_nil] using
      UnrollSimulation.erase_charges runtime.sliceReds s.process.reds [cost]
  cases targetStep with
  | stuck => trivial
  | next events next =>
    obtain ⟨observed, finish, path, agrees, live⟩ := rest
    exact ⟨charged.1 ++ observed, finish, .next check.step_eq path,
      by simpa only [eraseInternalEvents_append, hidden, List.nil_append] using agrees, live⟩
  | done events final =>
    obtain ⟨observed, last, finish, path, terminal, agrees⟩ := rest
    exact ⟨charged.1 ++ observed, last, finish, .next check.step_eq path, terminal,
      by simpa only [List.append_assoc, eraseInternalEvents_append, hidden, List.nil_append] using agrees⟩
  | blocked events next =>
    obtain ⟨observed, last, finish, suspended, path, terminal, agrees, live⟩ := rest
    exact ⟨charged.1 ++ observed, last, finish, suspended, .next check.step_eq path, terminal,
      by simpa only [List.append_assoc, eraseInternalEvents_append, hidden, List.nil_append] using agrees, live⟩

/-- Real entry and return boundaries plus the established simulation of
retained instructions cover reachable state pairs of an inlined program. -/
inductive Site (runtime : Runtime World) (source target : Program)
    {p q : ssa.SsaProgram} {facts facts' : opt.facts.Facts} {key : opt.inline.InlineKey}
    (out : Production p q facts facts' key) (related : State World → State World → Prop)
    (s t : State World) : Prop where
  | enter : EnterSite runtime source target out related s t → Site runtime source target out related s t
  | exit : ExitSite runtime source target out related s t → Site runtime source target out related s t
  | removedEntryCheck {cost} (direct : out.steps.entryHasPreds = false) :
      CoreToFullSsa.codeAt source s = some (.control (.checkReductions cost)) →
      (out.steps.entryHasPreds = false →
        MatchStep (step runtime source) related (s.charge runtime cost).2.advance (step runtime target t)) →
      Site runtime source target out related s t
  | retained : MatchStep (step runtime source) related s (step runtime target t) →
      Site runtime source target out related s t

/-- A successful production inlining refines the original program when
the linked reachable sites supply argument, live-value and frame
correspondence. Every terminating target run preserves its result. -/
theorem semantic_refinement (runtime : Runtime World)
    {p q : ssa.SsaProgram} {facts facts' : opt.facts.Facts} {key : opt.inline.InlineKey}
    (run : opt.inline.inline_site p facts key = ok (true, q, facts'))
    (source target : Program) (s₀ t₀ : State World)
    (related : State World → State World → Prop) (entry : related s₀ t₀)
    (cover : ∀ out : Production p q facts facts' key, ∀ s t,
      PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t →
      related s t → Site runtime source target out related s t) :
    Refines runtime source target s₀ t₀ := by
  obtain ⟨out⟩ := production run
  have matchedAt (s t) (reached : PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t)
      (same : related s t) : MatchStep (step runtime source) related s (step runtime target t) := by
    cases cover out s t reached same with
    | enter site => exact site.match
    | exit site => exact site.match
    | removedEntryCheck direct atCheck rest =>
      exact after_entry_charge (UnrollSimulation.check_step runtime source s _ atCheck) (rest direct)
    | retained matched => exact matched
  exact ⟨observable_trace_refines_paired runtime source target related s₀ t₀ entry matchedAt,
    fun _ _ _ finished => NativeTco.matched_final_run matchedAt ⟨[], [], .refl _, .refl _, rfl⟩ entry finished⟩

end BeamcProofs.Opt.Extracted.InlineRefinement
