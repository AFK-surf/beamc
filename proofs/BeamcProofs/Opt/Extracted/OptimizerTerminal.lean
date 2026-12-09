import Batteries.Tactic.OpenPrivate
import BeamcProofs.Opt.Extracted.ForwardRewrite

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
    terminalEvents (eraseRuntimeEvents trace) = terminalEvents trace := by
  induction trace with
  | nil => rfl
  | cons event rest ih =>
    cases event <;> simp [eraseRuntimeEvents, terminalEvents] at ih ⊢ <;> rw [ih]

private def primitiveHasNoTerminal : PrimOutcome World → Prop
  | .values _ _ trace | .failed _ _ trace => terminalEvents trace = []
  | .malformed => True

section
open private evalIndependent consume arithmetic divRem mapGetMany mapPutMany from BeamcProofs.Spec.FullPrim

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
    | (unfold arithmetic; split <;> (first | rfl | trivial))
    | (unfold divRem; repeat first | rfl | trivial | split)
    | (unfold mapGetMany; repeat first | rfl | trivial | split)
    | ((try dsimp only); repeat first | rfl | trivial | split)

private theorem eval_terminal (runtime : Runtime World) (caller : Nat) (process : Process World)
    (op : Prim) (args : List FullVal) :
    primitiveHasNoTerminal (op.eval runtime caller process args) := by
  unfold Prim.eval
  split
  · repeat first | rfl | trivial | split
  · repeat first | rfl | trivial | split
  · unfold Runtime.callBif
    dsimp only
    split <;> rfl
  · unfold Runtime.callBif
    dsimp only
    split <;> rfl
  · exact eval_independent_terminal runtime process op args

end

private def marksFinal : TracedStep (State World) → Prop
  | .next trace _ | .blocked trace _ => terminalEvents trace = []
  | .done trace final => terminalEvents trace = [final]
  | .stuck => True

private theorem prepend_terminal {trace : Trace} {step : TracedStep (State World)}
    (prefixNoExit : terminalEvents trace = []) (stepOk : marksFinal step) :
    marksFinal (step.prepend trace) := by
  cases step <;> simp only [TracedStep.prepend, marksFinal, terminal_append, prefixNoExit, List.nil_append] at stepOk ⊢ <;> assumption

private theorem charge_terminal (s : State World) (runtime : Runtime World) (cost : Nat) :
    terminalEvents (s.charge runtime cost).1 = [] := by
  unfold State.charge Spec.charge
  by_cases enough : s.process.reds < cost <;> simp [enough, yieldTrace, terminalEvents]

private theorem jump_terminal (s : State World) (runtime : Runtime World) (pc : Nat) :
    marksFinal (jump runtime s pc) := by
  unfold jump
  split
  · exact charge_terminal _ _ _
  · rfl

private theorem unwind_terminal (process : Process World) (exc : Exception) (frame : Frame)
    (stack : List Continuation) : marksFinal (unwind process exc frame stack) := by
  induction stack generalizing frame with
  | nil =>
    rw [unwind.eq_1]
    split <;> rfl
  | cons caller stack ih =>
    rw [unwind.eq_2]
    split
    · rfl
    · exact ih caller.frame

private theorem raise_terminal (s : State World) (e : Exception) : marksFinal (s.raise e) :=
  unwind_terminal _ _ _ _

private theorem return_terminal (s : State World) (values : List FullVal) :
    marksFinal (returnValues s values) := by
  unfold returnValues
  split <;> split <;> trivial

section
open private popHandler returnCall from BeamcProofs.Spec.FullMachine

private theorem pop_terminal (s : State World) (i : Nat) (kind : HandlerKind) :
    marksFinal (popHandler s i kind) := by
  unfold popHandler
  repeat first | rfl | trivial | split

private theorem return_call_terminal (s : State World) (mode : CallMode) (val : FullVal) :
    marksFinal (returnCall s mode val) := by
  unfold returnCall
  split <;> first | exact return_terminal s [val] | rfl | trivial

private theorem invoke_terminal (runtime : Runtime World) (exports : Exports) (s : State World)
    (m n : Nat) (args : List FullVal) (mode : CallMode) :
    marksFinal (invokeExport runtime exports s m n args mode) := by
  unfold invokeExport
  split
  · rfl
  · unfold Runtime.callBif
    dsimp only
    apply prepend_terminal rfl
    split
    · exact return_call_terminal _ _ _
    · exact raise_terminal _ _
  · exact raise_terminal _ _

private theorem apply_terminal (runtime : Runtime World) (exports : Exports) (s : State World)
    (m n : FullVal) (args : List FullVal) (mode : CallMode) :
    marksFinal (FullMachine.apply runtime exports s m n args mode) := by
  unfold FullMachine.apply
  apply prepend_terminal (charge_terminal _ _ _)
  split
  · exact prepend_terminal rfl (invoke_terminal _ _ _ _ _ _ _)
  · exact raise_terminal _ _

private theorem call_fun_terminal (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (s : State World) (f : FullVal) (args : List FullVal) (mode : CallMode) :
    marksFinal (callFun runtime exports funs s f args mode) := by
  unfold callFun
  apply prepend_terminal (charge_terminal _ _ _)
  split
  · apply prepend_terminal rfl
    split
    · repeat first | rfl | trivial | exact raise_terminal _ _ | split
    · split
      · exact invoke_terminal _ _ _ _ _ _ _
      · exact raise_terminal _ _
    · trivial
  · exact raise_terminal _ _

private theorem wait_terminal (runtime : Runtime World) (s : State World) (resume : Nat)
    (timeout : FullVal) : marksFinal (waitTimeout runtime s resume timeout) := by
  unfold waitTimeout
  split
  · exact raise_terminal _ _
  · split
    · exact jump_terminal _ _ _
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
    (term : Term) : marksFinal (execTerm runtime p s term) := by
  cases term <;> simp only [execTerm]
  all_goals
    repeat first
      | exact jump_terminal _ _ _
      | exact raise_terminal _ _
      | exact return_terminal _ _
      | exact pop_terminal _ _ _
      | exact prepend_terminal (charge_terminal _ _ _) (by rfl)
      | exact prepend_terminal (charge_terminal _ _ _) (invoke_terminal _ _ _ _ _ _ _)
      | exact apply_terminal _ _ _ _ _ _ _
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

end

private theorem exec_terminal (runtime : Runtime World) (p : Program) (s : State World)
    (block : Block) : marksFinal (FullSsa.exec runtime p s block) := by
  cases block with
  | control term => exact term_terminal _ _ _ _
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

private theorem step_terminal (runtime : Runtime World) (p : Program) (s : State World) :
    marksFinal (FullSsa.step runtime p s) := by
  unfold FullSsa.step
  cases h : (p.blocks s.currentModule)[s.frame.point.pc]? with
  | none => trivial
  | some block => exact exec_terminal _ _ _ _

private theorem run_terminal (runtime : Runtime World) (p : Program) (fuel : Nat)
    (s : State World) :
    terminalEvents (TracedStep.run (FullSsa.step runtime p) fuel s).1 =
      match (TracedStep.run (FullSsa.step runtime p) fuel s).2 with
      | some (.inl final) => [final]
      | _ => [] := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    have marked := step_terminal runtime p s
    cases ran : FullSsa.step runtime p s with
    | stuck => simp only [TracedStep.run, ran]; rfl
    | blocked trace state => simpa only [TracedStep.run, ran, marksFinal] using marked
    | done trace final => simpa only [TracedStep.run, ran, marksFinal] using marked
    | next trace state =>
      simp only [ran, marksFinal] at marked
      cases tail : TracedStep.run (FullSsa.step runtime p) fuel state with
      | mk events finish =>
        have actual := ih state
        simp only [tail] at actual
        simpa only [TracedStep.run, ran, tail, terminal_append, marked, List.nil_append]
          using actual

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
    finite (eraseRuntimeEvents trace) ⟨trace, ⟨fuel, congrArg Prod.fst returned⟩, rfl⟩
  have targetFinal := run_terminal runtime target fuel finish
  rw [returned] at targetFinal
  have sourceFinal := run_terminal runtime source steps start
  rw [sourceTrace] at sourceFinal
  have sameFinal : terminalEvents events = terminalEvents trace := by
    simpa only [terminal_erase] using congrArg terminalEvents agrees
  refine ⟨steps, events, Prod.ext sourceTrace ?_, agrees⟩
  rw [sameFinal, targetFinal] at sourceFinal
  generalize (TracedStep.run (FullSsa.step runtime source) steps start).2 = result at sourceFinal ⊢
  cases result with
  | none => simp at sourceFinal
  | some ending =>
    cases ending with
    | inl ending =>
      have same : final = ending := List.singleton_inj.mp sourceFinal
      rw [same]
    | inr waiting => simp at sourceFinal

end BeamcProofs.Opt.FullPassSound
