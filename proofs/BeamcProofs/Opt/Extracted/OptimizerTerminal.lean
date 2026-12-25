import Batteries.Tactic.OpenPrivate
import BeamcProofs.Opt.Extracted.ForwardRewrite
import BeamcProofs.Spec.FullBeamSpec

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.FullPassSound

open BeamcProofs.Spec FullMachine FullSsa

private def terminalEvents (trace : Trace) : List Final :=
  trace.filterMap fun
    | .evReturn value => some (.returned value)
    | .evExit exception => some (.exited exception)
    | _ => none

private theorem terminal_append (left right : Trace) :
    terminalEvents (left ++ right) = terminalEvents left ++ terminalEvents right := by
  simp [terminalEvents]

private theorem terminal_erase (trace : Trace) :
    terminalEvents (eraseInternalEvents trace) = terminalEvents trace := by
  induction trace with
  | nil => rfl
  | cons event rest ih =>
    cases event <;> simp [eraseInternalEvents, terminalEvents] at ih ⊢ <;> rw [ih]

private theorem bif_trace_terminal {t : Trace}
    (h : ∀ e ∈ t, ∃ c m f a o, e = Event.evBif c m f a o) : terminalEvents t = [] := by
  unfold terminalEvents
  rw [List.filterMap_eq_nil_iff]
  intro e he
  obtain ⟨_, _, _, _, _, rfl⟩ := h e he
  rfl

private def primitiveHasNoTerminal : PrimOutcome World → Prop
  | .values _ _ trace | .failed _ _ trace => terminalEvents trace = []
  | .malformed => True

section
open private evalIndependent consume arithmetic divRem mapGetMany mapPutMany floatArith consumeDecoded
  bsGetFloatAt fixnumCheckedOutcome from BeamcProofs.Spec.FullPrim

private theorem map_put_many_terminal (exactOnly : Bool) (process : Process World)
    (entries : List (FullVal × FullVal)) (args : List FullVal) :
    primitiveHasNoTerminal (mapPutMany exactOnly process entries args) := by
  match args with
  | [] => trivial
  | [_] => trivial
  | a :: b :: rest =>
    unfold mapPutMany
    split
    · rfl
    · exact map_put_many_terminal exactOnly process _ rest
  termination_by args.length

private theorem eval_independent_terminal (runtime : Runtime World) (process : Process World)
    (op : Prim) (args : List FullVal) :
    primitiveHasNoTerminal (evalIndependent runtime process op args) := by
  unfold evalIndependent
  split
  all_goals first
    | exact map_put_many_terminal _ process _ _
    | rfl
    | trivial
    | (unfold consume; repeat first | rfl | trivial | split)
    | (unfold arithmetic; repeat first | rfl | trivial | split | unfold arithOutcome)
    | (unfold divRem; repeat first | rfl | trivial | split)
    | (unfold fixnumCheckedOutcome; repeat first | rfl | trivial | split)
    | (unfold mapGetMany; repeat first | rfl | trivial | split)
    | (unfold floatArith; dsimp only; repeat first | rfl | trivial | split)
    | (unfold consumeDecoded; repeat first | rfl | trivial | split)
    | (unfold bsGetFloatAt; repeat first | rfl | trivial | split | unfold consumeDecoded)
    | ((try dsimp only); repeat first | rfl | trivial | split)

private theorem eval_terminal (runtime : Runtime World) (caller : Nat) (process : Process World)
    (op : Prim) (args : List FullVal) :
    primitiveHasNoTerminal (op.eval runtime caller process args) := by
  unfold Prim.eval
  split
  · repeat first | rfl | trivial | split
  · repeat first | rfl | trivial | split
  · generalize hr : runtime.callBif process caller _ _ _ = r
    have hb := Runtime.callBif_trace_evBif_of hr
    obtain ⟨o, u, t⟩ := r
    cases o <;> exact bif_trace_terminal hb
  · split
    · trivial
    · generalize hr : runtime.callBif process caller _ _ _ = r
      have hb := Runtime.callBif_trace_evBif_of hr
      obtain ⟨o, u, t⟩ := r
      cases o <;> exact bif_trace_terminal hb
  · generalize hr : runtime.callBif process caller _ _ _ = r
    have hb := Runtime.callBif_trace_evBif_of hr
    obtain ⟨o, u, t⟩ := r
    cases o
    · exact bif_trace_terminal hb
    · trivial
  · exact eval_independent_terminal runtime process op args

end

/-- A transition emits its terminal event exactly when it returns or exits. -/
def MarksFinal {S : Type} : TracedStep S → Prop
  | .next trace _ | .blocked trace _ => terminalEvents trace = []
  | .done trace final => terminalEvents trace = [final]
  | .stuck => True

private theorem prepend_terminal {trace : Trace} {step : TracedStep (State World)}
    (prefixNoExit : terminalEvents trace = []) (stepOk : MarksFinal step) :
    MarksFinal (step.prepend trace) := by
  cases step <;> simp only [TracedStep.prepend, MarksFinal, terminal_append, prefixNoExit, List.nil_append] at stepOk ⊢ <;> assumption

private theorem charge_terminal (s : State World) (runtime : Runtime World) (cost : Nat) :
    terminalEvents (s.charge runtime cost).1 = [] := by
  unfold State.charge Spec.charge
  by_cases enough : s.process.reds < cost <;> simp [enough, yieldTrace, terminalEvents]

theorem jump_terminal (s : State World) (runtime : Runtime World) (pc : Nat) :
    MarksFinal (jump runtime s pc) := by
  unfold jump
  split
  · exact charge_terminal _ _ _
  · rfl

private theorem unwind_terminal (process : Process World) (exc : Exception) (frame : Frame)
    (stack : List Continuation) : MarksFinal (unwind process exc frame stack) := by
  induction stack generalizing frame with
  | nil =>
    rw [unwind.eq_1]
    split <;> rfl
  | cons caller stack ih =>
    rw [unwind.eq_2]
    split
    · rfl
    · split
      · rfl
      · exact ih caller.frame

theorem raise_terminal (s : State World) (e : Exception) : MarksFinal (s.raise e) :=
  unwind_terminal _ _ _ _

private theorem return_terminal (s : State World) (values : List FullVal) :
    MarksFinal (returnValues s values) := by
  unfold returnValues
  split <;> split <;> trivial

section


private theorem pop_terminal (s : State World) (i : Nat) (kind : HandlerKind) :
    MarksFinal (popHandler s i kind) := by
  unfold popHandler
  repeat first | rfl | trivial | split

private theorem return_call_terminal (s : State World) (mode : CallMode) (val : FullVal) :
    MarksFinal (returnCall s mode val) := by
  unfold returnCall
  split <;> first | exact return_terminal s [val] | rfl | trivial

private theorem resolved_terminal (runtime : Runtime World) (exports : Exports) (s : State World)
    (m n : Nat) (args : List FullVal) (mode : CallMode) :
    MarksFinal (invokeResolved runtime exports s m n args mode) := by
  unfold invokeResolved
  split
  · rfl
  · generalize hr : runtime.callBif s.process s.currentModule m n args = r
    have hb := Runtime.callBif_trace_evBif_of hr
    obtain ⟨o, u, t⟩ := r
    dsimp only
    apply prepend_terminal (bif_trace_terminal hb)
    cases o
    · exact return_call_terminal _ _ _
    · exact raise_terminal _ _
  · exact raise_terminal _ _

private theorem unwrap_terminal {evs : Trace} (h : ∀ e ∈ evs, e.IsUnwrap) : terminalEvents evs = [] := by
  simp only [terminalEvents, List.filterMap_eq_nil_iff]
  intro e he
  have := h e he
  cases e <;> simp_all [Event.IsUnwrap]

private theorem local_terminal {runtime : Runtime World} (funs : FunEntries) (s : State World) (funVal : FullVal)
    (m index arity : Nat) (captures args : List FullVal) (mode : CallMode) :
    MarksFinal (enterLocalFun runtime funs s funVal m index arity captures args mode) := by
  unfold enterLocalFun
  repeat first | rfl | trivial | exact raise_terminal _ _ | split

private theorem invoke_terminal (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (s : State World) (m n : Nat) (args : List FullVal) (mode : CallMode) :
    MarksFinal (invokeExport runtime exports funs s m n args mode) := by
  unfold invokeExport
  split
  · have quiet := unwrapApply_events runtime m n args
    cases h : unwrapApply runtime m n args with
    | call m' f' xs evs cost =>
      rw [h] at quiet
      exact prepend_terminal (charge_terminal _ _ _)
        (prepend_terminal (unwrap_terminal quiet) (resolved_terminal _ _ _ _ _ _ _))
    | localFun funVal m' index arity captures xs evs cost =>
      rw [h] at quiet
      exact prepend_terminal (charge_terminal _ _ _)
        (prepend_terminal (unwrap_terminal quiet) (local_terminal _ _ _ _ _ _ _ _ _))
    | raise exc evs cost =>
      rw [h] at quiet
      exact prepend_terminal (charge_terminal _ _ _)
        (prepend_terminal (unwrap_terminal quiet) (raise_terminal _ _))
  · exact resolved_terminal _ _ _ _ _ _ _

private theorem apply_terminal (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (s : State World)
    (m n : FullVal) (args : List FullVal) (mode : CallMode) :
    MarksFinal (FullMachine.apply runtime exports funs s m n args mode) := by
  unfold FullMachine.apply
  apply prepend_terminal (charge_terminal _ _ _)
  split
  · exact prepend_terminal rfl (invoke_terminal _ _ _ _ _ _ _ _)
  · exact raise_terminal _ _

private theorem call_fun_terminal (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (s : State World) (f : FullVal) (args : List FullVal) (mode : CallMode) :
    MarksFinal (callFun runtime exports funs s f args mode) := by
  unfold callFun
  apply prepend_terminal (charge_terminal _ _ _)
  split
  · apply prepend_terminal rfl
    split
    · repeat first | rfl | trivial | exact raise_terminal _ _ | split
    · split
      · exact invoke_terminal _ _ _ _ _ _ _ _
      · exact raise_terminal _ _
    · exact raise_terminal _ _
  · exact raise_terminal _ _

private theorem wait_terminal (runtime : Runtime World) (s : State World) (resume : Nat)
    (timeout : FullVal) : MarksFinal (waitTimeout runtime s resume timeout) := by
  unfold waitTimeout
  split
  · exact raise_terminal _ _
  · split
    · rfl
    · split
      rename_i outcome _ _
      cases outcome
      · exact prepend_terminal (trace := [.evYield]) rfl (jump_terminal _ _ _)
      · dsimp only
        split <;> trivial
      · rfl

private theorem term_terminal (runtime : Runtime World) (p : Program) (s : State World)
    (term : Term) : MarksFinal (execTerm runtime p s term) := by
  cases term <;> simp only [execTerm]
  all_goals
    repeat first
      | exact jump_terminal _ _ _
      | exact raise_terminal _ _
      | exact return_terminal _ _
      | exact pop_terminal _ _ _
      | exact prepend_terminal (charge_terminal _ _ _) (by rfl)
      | exact prepend_terminal (charge_terminal _ _ _) (invoke_terminal _ _ _ _ _ _ _ _)
      | exact apply_terminal _ _ _ _ _ _ _ _
      | exact call_fun_terminal _ _ _ _ _ _ _
      | exact wait_terminal _ _ _ _
      | exact charge_terminal _ _ _
      | rfl
      | trivial
      | (simp only [execEdge, tryCase, tryCaseEnd, catchEnd,
          callLocal, callExt, returnValue, enterCall]; done)
      | split
      | unfold execEdge
      | unfold tryCase
      | unfold catchEnd
      | unfold callLocal

theorem beam_exec_terminal (runtime : Runtime World) (p : FullBeam.Program) (s : State World)
    (instr : FullBeam.Instr) : MarksFinal (FullBeam.exec runtime p s instr) := by
  cases instr with
  | exec op args dsts fail =>
    simp only [FullBeam.exec]
    cases read : args.mapM (FullBeam.Src.read s.frame.regs) with
    | none => trivial
    | some args =>
      have noExit := eval_terminal runtime s.currentModule s.process op args
      cases ran : op.eval runtime s.currentModule s.process args with
      | malformed => simp only [ran]; trivial
      | values defs updated trace =>
        simp only [ran] at noExit ⊢
        split
        · trivial
        · exact noExit
      | failed exception updated trace =>
        simp only [ran] at noExit ⊢
        apply prepend_terminal noExit
        split
        · exact jump_terminal _ _ _
        · exact raise_terminal _ _
  | _ =>
    simp only [FullBeam.exec]
    repeat first
      | exact jump_terminal _ _ _
      | exact raise_terminal _ _
      | exact return_terminal _ _
      | exact pop_terminal _ _ _
      | exact prepend_terminal (charge_terminal _ _ _) (by rfl)
      | exact prepend_terminal (charge_terminal _ _ _) (invoke_terminal _ _ _ _ _ _ _ _)
      | exact apply_terminal _ _ _ _ _ _ _ _
      | exact call_fun_terminal _ _ _ _ _ _ _
      | exact wait_terminal _ _ _ _
      | exact charge_terminal _ _ _
      | rfl
      | trivial
      | split
      | unfold tryCase
      | unfold catchEnd
      | unfold callLocal

theorem beam_step_terminal (runtime : Runtime World) (p : FullBeam.Program) (s : State World) :
    MarksFinal (FullBeam.step runtime p s) := by
  unfold FullBeam.step
  cases (p.code s.currentModule)[s.frame.point.pc]? with
  | none => trivial
  | some instr => exact beam_exec_terminal _ _ _ _

end

/-- A test row records the events of its primitive, or none when it fails. -/
private theorem test_terminal (runtime : Runtime World) (caller : Nat) (process : Process World)
    (op : Prim) (boxed : Bool) (args : List FullVal) :
    primitiveHasNoTerminal ((ExtPrim.test op boxed).eval runtime caller process args) := by
  have h := eval_terminal runtime caller process op args
  simp only [ExtPrim.eval]
  split <;> simp_all [primitiveHasNoTerminal] <;> rfl

/-- A boxed Boolean row records the events of its inner primitive. -/
private theorem boxBool_terminal (runtime : Runtime World) (caller : Nat) (process : Process World)
    (inner : ExtPrim) (args : List FullVal)
    (ih : primitiveHasNoTerminal (inner.eval runtime caller process args)) :
    primitiveHasNoTerminal ((ExtPrim.boxBool inner).eval runtime caller process args) := by
  simp only [ExtPrim.eval]
  split
  · rename_i equal
    rw [equal] at ih
    exact ih
  · exact ih

private theorem extEval_terminal (runtime : Runtime World) (caller : Nat)
    (process : Process World) (op : ExtPrim) (args : List FullVal) :
    primitiveHasNoTerminal (op.eval runtime caller process args) := by
  induction op generalizing args
  case boxBool inner ih => exact boxBool_terminal runtime caller process inner args (ih args)
  case test op boxed => exact test_terminal runtime caller process op boxed args
  all_goals unfold ExtPrim.eval
  all_goals (try split)
  all_goals
    first
    | exact eval_terminal _ _ _ _ _
    | rfl
    | trivial
    | (split <;> (first | rfl | trivial))
    | exact test_terminal runtime caller process _ _ args

private theorem extPrimitive_terminal (runtime : Runtime World) (s : State World) (op : ExtPrim)
    (args : List Operand) (writes : List Nat)
    (fail : State World → Exception → TracedStep (State World))
    (failure : ∀ next exc, MarksFinal (fail next exc)) :
    MarksFinal (execExtPrimitive runtime s op args writes fail) := by
  simp only [execExtPrimitive]
  cases read : args.mapM (Operand.read s.frame.regs) with
  | none => trivial
  | some values =>
    have noExit := extEval_terminal runtime s.currentModule s.process op values
    cases evaluated : op.eval runtime s.currentModule s.process values with
    | malformed => simp only [evaluated]; trivial
    | values defs process events =>
      simp only [evaluated] at noExit ⊢
      split
      · trivial
      · exact noExit
    | failed exc process events =>
      simp only [evaluated] at noExit ⊢
      exact prepend_terminal noExit (failure _ _)

private theorem ssaEdge_terminal (runtime : Runtime World) (s : State World) (edge : Edge) :
    MarksFinal (execEdge runtime s edge) := by
  unfold execEdge
  split
  · trivial
  · exact jump_terminal _ _ _

private theorem execWait_terminal (runtime : Runtime World) (s : State World)
    (value : FullVal) (timedOut : Option Nat) (resume : Edge) :
    MarksFinal (execWait runtime s value timedOut resume) := by
  have marked := wait_terminal runtime s s.advance.frame.point.pc value
  cases result : waitTimeout runtime s s.advance.frame.point.pc value with
  | next trace next =>
    simp only [result, MarksFinal] at marked
    simp only [execWait, result]
    split
    · exact marked
    · split
      · exact marked
      · exact prepend_terminal marked (ssaEdge_terminal _ _ _)
  | blocked | done | stuck =>
    simpa only [execWait, result] using marked

private theorem ext_terminal (runtime : Runtime World) (p : Program) (s : State World)
    (body : ExtBlock) : MarksFinal (execExt runtime p s body) := by
  cases body with
  | primitive op args writes failure =>
    simp only [execExt]
    apply extPrimitive_terminal
    intro next exc
    cases failure
    · exact raise_terminal _ _
    · exact jump_terminal _ _ _
  | caughtPrimitive op args writes handler =>
    simp only [execExt]
    exact extPrimitive_terminal _ _ _ _ _ _ (fun _ _ => rfl)
  | caughtCall call handler =>
    simp only [execExt]
    split
    · trivial
    · have marked := term_terminal runtime p
        { s with frame := { s.frame with handlers := [handler.handler] }, stack := [] } call
      cases result : execTerm runtime p
          { s with frame := { s.frame with handlers := [handler.handler] }, stack := [] } call <;>
        simp only [result, finishCaughtCall, MarksFinal] at marked ⊢ <;> exact marked
  | select kind operand cases fallback =>
    simp only [execExt]
    split
    · trivial
    · exact ssaEdge_terminal _ _ _
  | recvPeek => rfl
  | recvWait duration timedOut resume =>
    simp only [execExt]
    split
    · exact execWait_terminal _ _ _ _ _
    · trivial
  | recvWaitForever resume =>
    exact execWait_terminal _ _ _ _ _
  | nifStart modOp funOp arityOp args writes boxed =>
    simp only [execExt, execNifStart]
    repeat' split
    all_goals first
      | trivial
      | rfl
      | (rw [nifCall_eq_execTerm runtime p]; exact term_terminal _ _ _ _)
  | landing kind writes =>
    simp only [execExt]
    repeat first | rfl | trivial | split

private theorem exec_terminal (runtime : Runtime World) (p : Program) (s : State World)
    (block : Block) : MarksFinal (FullSsa.exec runtime p s block) := by
  cases block with
  | control term => exact term_terminal _ _ _ _
  | ext body => exact ext_terminal runtime p s body
  | prim block =>
    simp only [exec, execPrim]
    cases read : block.args.mapM (Operand.read s.frame.regs) with
    | none => trivial
    | some args =>
      have noExit := eval_terminal runtime s.currentModule s.process block.op args
      cases ran : block.op.eval runtime s.currentModule s.process args with
      | malformed => simp only [ran]; trivial
      | values defs updated trace =>
        simp only [ran] at noExit ⊢
        split
        · exact noExit
        · trivial
      | failed exception updated trace =>
        simp only [ran] at noExit ⊢
        apply prepend_terminal noExit
        split
        · exact jump_terminal _ _ _
        · exact raise_terminal _ _

theorem ssa_step_terminal (runtime : Runtime World) (p : Program) (s : State World) :
    MarksFinal (FullSsa.step runtime p s) := by
  unfold FullSsa.step
  cases h : (p.blocks s.currentModule)[s.frame.point.pc]? with
  | none => trivial
  | some block => exact exec_terminal _ _ _ _

private theorem run_terminal {S : Type} {step : S → TracedStep S}
    (marks : ∀ s, MarksFinal (step s)) (fuel : Nat) (s : S) :
    terminalEvents (TracedStep.run step fuel s).1 =
      match (TracedStep.run step fuel s).2 with
      | some (.inl final) => [final]
      | _ => [] := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    have marked := marks s
    cases ran : step s with
    | stuck => simp only [TracedStep.run, ran]; rfl
    | blocked trace state => simpa only [TracedStep.run, ran, MarksFinal] using marked
    | done trace final => simpa only [TracedStep.run, ran, MarksFinal] using marked
    | next trace state =>
      simp only [ran, MarksFinal] at marked
      cases tail : TracedStep.run step fuel state with
      | mk events finish =>
        have actual := ih state
        simp only [tail] at actual
        simpa only [TracedStep.run, ran, tail, terminal_append, marked, List.nil_append]
          using actual

/-- Equal visible traces recover the same final outcome when both step
functions mark their returns and exits. -/
theorem match_terminal {S T : Type} {sourceStep : S → TracedStep S} {targetStep : T → TracedStep T}
    (sourceMarks : ∀ s, MarksFinal (sourceStep s)) (targetMarks : ∀ s, MarksFinal (targetStep s))
    {source : S} {target : T} {sourceFuel targetFuel : Nat} {sourceTrace targetTrace : Trace} {final : Final}
    (before : (TracedStep.run sourceStep sourceFuel source).1 = sourceTrace)
    (after : TracedStep.run targetStep targetFuel target = (targetTrace, some (.inl final)))
    (visible : eraseInternalEvents sourceTrace = eraseInternalEvents targetTrace) :
    TracedStep.run sourceStep sourceFuel source = (sourceTrace, some (.inl final)) := by
  have targetFinal := run_terminal targetMarks targetFuel target
  rw [after] at targetFinal
  have sourceFinal := run_terminal sourceMarks sourceFuel source
  rw [before] at sourceFinal
  have sameFinal : terminalEvents sourceTrace = terminalEvents targetTrace := by
    simpa only [terminal_erase] using congrArg terminalEvents visible
  refine Prod.ext before ?_
  rw [sameFinal, targetFinal] at sourceFinal
  generalize (TracedStep.run sourceStep sourceFuel source).2 = result at sourceFinal ⊢
  cases result with
  | none => simp at sourceFinal
  | some ending =>
    cases ending with
    | inl ending =>
      have same : final = ending := List.singleton_inj.mp sourceFinal
      rw [same]
    | inr waiting => simp at sourceFinal

/-- Observable FullSSA traces record exactly one terminal event on a
terminating run and none before termination. Therefore refinement of all
finite traces already matches the exact terminal result. -/
theorem forward_refines_of_observable {World : Type} {runtime : Runtime World}
    {source target : Program} {start finish : State World}
    (finite : ObservableTraceRefines (executionTraces runtime target finish)
      (executionTraces runtime source start)) :
    Opt.Extracted.ForwardRewrite.Refines runtime source target start finish := by
  refine ⟨finite, ?_⟩
  intro fuel trace final returned
  obtain ⟨events, ⟨steps, sourceTrace⟩, agrees⟩ :=
    finite (eraseInternalEvents trace) ⟨trace, ⟨fuel, congrArg Prod.fst returned⟩, rfl⟩
  exact ⟨steps, events,
    match_terminal (ssa_step_terminal runtime source) (ssa_step_terminal runtime target)
      sourceTrace returned agrees, agrees⟩

end BeamcProofs.Opt.FullPassSound
