import BeamcProofs.Opt.FullPassSound.Gvn.CallAgreement
import BeamcProofs.Opt.FullPassSound.Gvn.ActivationHistory
import BeamcProofs.Opt.FullPassSound.Gvn.DirectOrigins

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted
open Extracted.CoreToFullSsa (blockPc)
open Compaction (blockOperands)

variable {input optimized : ssa.SsaProgram} {index : Usize} {removed : U32}
  {run : GvnExecution input optimized index removed}
  {source target : Program} {runtime : Runtime World}

variable {edit : FunctionEdit input optimized index}

private theorem StackAgreement.empty_handlers {layout : PcLayout} {masks : List (Nat → Bool)}
    {source target : List Continuation} (same : StackAgreement layout masks source target)
    (empty : ∀ saved ∈ source, saved.frame.handlers = [] ∧ saved.callHandler = none) :
    ∀ saved ∈ target, saved.frame.handlers = [] ∧ saved.callHandler = none := by
  induction same with
  | nil => simp
  | @cons omitted masks left right rest next paired _ ih =>
    intro saved member
    rcases List.mem_cons.mp member with equal | member
    · subst saved
      have eq := congrArg Frame.handlers paired.frame.control
      change right.frame.handlers = left.frame.handlers.map (layout.handler left.frame.point.modAtom) at eq
      refine ⟨?_, by rw [paired.handler, (empty _ List.mem_cons_self).2]; rfl⟩
      rw [eq, (empty _ List.mem_cons_self).1]
      rfl
    · exact ih (fun saved member => empty saved (List.mem_cons_of_mem _ member)) saved member

theorem StateAgreement.empty_handlers {layout : PcLayout} {mask : Nat → Bool}
    {masks : List (Nat → Bool)} {source target : State World}
    (same : StateAgreement layout mask masks source target) (empty : NoReferenceHandlers source) :
    NoReferenceHandlers target := by
  refine ⟨?_, same.callers.empty_handlers empty.2⟩
  have eq := congrArg Frame.handlers same.frame.control
  change target.frame.handlers = source.frame.handlers.map (layout.handler source.frame.point.modAtom) at eq
  rw [eq, empty.1]
  rfl

private theorem ActivationHistory.resume {linked : LinkedReference edit source target}
    {before callee after : State World}
    (activation : ActivationHistory linked runtime before)
    (reachable : ProgramReachable runtime source before) {term : Term} {saved : Continuation}
    {values : List FullVal} {trace : Trace}
    (read : (source.blocks before.currentModule)[before.frame.point.pc]? = some (.control term))
    (nonlocal : ssaLocalBlock (.control term) = false)
    (observed : ReferenceBuiltinTransition runtime source before after)
    (frame : saved.frame = before.advance.frame)
    (continuation : (before.frame.point.pc + 1, saved.workerDsts.getD [saved.dst]) ∈
      controlSuccessors before.frame.point.pc [] term)
    (stack : callee.stack = saved :: before.stack)
    (takes : FullMachine.returnValues callee values = .next trace after) :
    ∃ resumed : ActivationHistory linked runtime after, resumed.mask = activation.mask := by
  have restored := (returnValues_register_effect callee values stack takes).2.1
  refine ⟨{
    originalFunction := activation.originalFunction
    optimizedFunction := activation.optimizedFunction
    base := activation.base
    relocated := activation.relocated
    before := activation.before
    after := activation.after
    paired := activation.paired
    originalResolve := activation.originalResolve
    optimizedResolve := activation.optimizedResolve
    originalLink := activation.originalLink
    optimizedLink := activation.optimizedLink
    initialProcess := activation.initialProcess
    initialArgs := activation.initialArgs
    reachableHistory := restored.symm ▸ activation.reachableHistory.resume_call activation.before
      reachable read nonlocal observed continuation stack frame takes
  }, rfl⟩

private theorem return_to_caller {linked : LinkedReference edit source target}
    {callee oldAfter newAfter : State World}
    {activeMask : Nat → Bool} {masks : List (Nat → Bool)} {values : List FullVal} {trace : Trace}
    (saved : CallerHistory linked runtime masks callee.stack)
    (returned : FullMachine.returnValues callee values = .next trace oldAfter)
    (related : StateAgreement edit.pcLayout (masks.head?.getD activeMask) masks.tail oldAfter newAfter) :
    ActivationAgreement linked runtime oldAfter newAfter := by
  generalize stackEq : callee.stack = stack at saved
  cases saved with
  | nil =>
    simp only [FullMachine.returnValues, stackEq] at returned
    split at returned <;> cases returned
  | cons activation reached read nonlocal notBuiltin frame continuation earlier =>
    have stackRest := (returnValues_register_effect callee values stackEq returned).2.1
    obtain ⟨resumed, mask⟩ := activation.resume reached read nonlocal (ReferenceBuiltinTransition.no_import read notBuiltin)
      frame continuation stackEq returned
    refine ⟨resumed, _, stackRest.symm ▸ earlier, ?_⟩
    rw [mask]
    exact related

private theorem resume_inline {linked : LinkedReference edit source target}
    {before : State World} (activation : ActivationHistory linked runtime before)
    (reachable : ProgramReachable runtime source before) {term : Term}
    (read : (source.blocks before.currentModule)[before.frame.point.pc]? = some (.control term))
    (nonlocal : ssaLocalBlock (.control term) = false)
    {dst : Nat} (successor : (before.frame.point.pc + 1, [dst]) ∈
      controlSuccessors before.frame.point.pc [] term) (process : Process World) (value : FullVal)
    (observed : ReferenceBuiltinTransition runtime source before
      ({before with process}.advance.withRegs (before.frame.regs.write dst value))) :
    ∃ resumed : ActivationHistory linked runtime
      ({before with process}.advance.withRegs (before.frame.regs.write dst value)),
      resumed.mask = activation.mask := by
  let saved : Continuation := ⟨before.advance.frame, dst, none, none⟩
  -- A single inline result has the same register transfer as returning
  -- through the ordinary one-result continuation at this call instruction.
  let returning : State World := { before with process, stack := saved :: before.stack }
  have returned : FullMachine.returnValues returning [value] =
      .next [] ({before with process}.advance.withRegs (before.frame.regs.write dst value)) := rfl
  exact activation.resume (saved := saved) (callee := returning) reachable read nonlocal observed rfl successor rfl returned

private theorem activation_call_entry {linked : LinkedReference edit source target}
    {before : State World} {masks : List (Nat → Bool)} {term : Term}
    (activation : ActivationHistory linked runtime before)
    (reachable : ProgramReachable runtime source before)
    (read : (source.blocks before.currentModule)[before.frame.point.pc]? = some (.control term))
    {mode : CallMode} (modeAt : controlCallMode term = some mode)
    (notBuiltin : NoBuiltinImport runtime source term)
    (saved : CallerHistory linked runtime masks before.stack)
    (process : Process World) (point : Point) (args : List FullVal)
    (allowed : ReferenceEntry input point) {a b : State World}
    (entered : FullMachine.enterCall {before with process} point args mode = .next [] a)
    (same : StateAgreement edit.pcLayout (linked.maskAt point) (savedMasks mode activation.mask masks) a b) :
    ActivationAgreement linked runtime a b := by
  cases mode with
  | tail =>
    have state : a = {State.initial point process args with stack := before.stack} :=
      (TracedStep.next.inj entered).2.symm
    subst a
    obtain ⟨next, entry⟩ := ActivationHistory.initial (linked := linked) (runtime := runtime)
      point allowed process args before.stack
    refine ⟨next, masks, saved, ?_⟩
    simpa only [savedMasks, ActivationHistory.mask, entry] using same
  | keep dst =>
    let caller : Continuation := ⟨before.advance.frame, dst, none, none⟩
    have state : a = {State.initial point process args with stack := caller :: before.stack} :=
      (TracedStep.next.inj entered).2.symm
    subst a
    obtain ⟨next, entry⟩ := ActivationHistory.initial (linked := linked) (runtime := runtime)
      point allowed process args (caller :: before.stack)
    have edge := call_continuation modeAt (dsts := [dst]) rfl before.frame.point.pc
    refine ⟨next, activation.mask :: masks, .cons activation reachable read (call_mode_nonlocal modeAt) notBuiltin rfl edge saved, ?_⟩
    simpa only [savedMasks, ActivationHistory.mask, entry] using same
  | keepMany dsts =>
    let caller : Continuation := ⟨before.advance.frame, 0, some dsts, none⟩
    have state : a = {State.initial point process args with stack := caller :: before.stack} :=
      (TracedStep.next.inj entered).2.symm
    subst a
    obtain ⟨next, entry⟩ := ActivationHistory.initial (linked := linked) (runtime := runtime)
      point allowed process args (caller :: before.stack)
    have edge := call_continuation modeAt (dsts := dsts) rfl before.frame.point.pc
    refine ⟨next, activation.mask :: masks, .cons activation reachable read (call_mode_nonlocal modeAt) notBuiltin rfl edge saved, ?_⟩
    simpa only [savedMasks, ActivationHistory.mask, entry] using same

private theorem activation_call_post {linked : LinkedReference edit source target}
    {before compared : State World} {masks : List (Nat → Bool)} {term : Term}
    (activation : ActivationHistory linked runtime before)
    (reachable : ProgramReachable runtime source before)
    (saved : CallerHistory linked runtime masks before.stack)
    (read : (source.blocks before.currentModule)[before.frame.point.pc]? = some (.control term))
    {mode : CallMode} (modeAt : controlCallMode term = some mode)
    (notBuiltin : NoBuiltinImport runtime source term) :
    CallPost edit.pcLayout activation.mask masks linked.maskAt (ReferenceEntry input) mode
      before compared (ActivationAgreement linked runtime) := by
  constructor
  · intro process point args a b allowed entered _ registers
    exact activation_call_entry activation reachable read modeAt notBuiltin saved process point args allowed entered registers
  · intro process dst value slot
    dsimp only
    intro registers
    have edge := call_continuation modeAt (inline_call_destination slot) before.frame.point.pc
    obtain ⟨resumed, mask⟩ := resume_inline activation reachable read (call_mode_nonlocal modeAt) edge process value
      (ReferenceBuiltinTransition.no_import read notBuiltin)
    refine ⟨resumed, masks, saved, ?_⟩
    rwa [mask]
  · intro process values a b trace _ returned _ registers
    exact return_to_caller (callee := {before with process}) saved returned registers

def LocalResult (state : State World) : TracedStep (State World) → Prop
  | .next _ after => state.stack = after.stack ∧ state.currentModule = after.currentModule
  | .blocked .. => False
  | _ => True

private theorem LocalResult.prepend {state : State World} {step : TracedStep (State World)}
    (result : LocalResult state step) (trace : Trace) : LocalResult state (step.prepend trace) := by
  cases step <;> exact result

private theorem local_jump (runtime : Runtime World) (state : State World) (pc : Nat) :
    LocalResult state (FullMachine.jump runtime state pc) := by
  unfold FullMachine.jump
  split <;> exact ⟨rfl, rfl⟩

private theorem local_edge (runtime : Runtime World) (state : State World) (edge : Edge) :
    LocalResult state (execEdge runtime state edge) := by
  unfold execEdge
  split
  · exact True.intro
  · exact local_jump runtime (state.withRegs _) edge.target

theorem local_primitive (runtime : Runtime World) (state : State World)
    (valid : NoReferenceHandlers state) (body : PrimBlock) :
    LocalResult state (execPrim runtime state body) := by
  unfold execPrim
  repeat' first
    | exact ⟨rfl, rfl⟩
    | exact True.intro
    | apply LocalResult.prepend
    | dsimp (config := {failIfUnchanged := true}) only
    | split
  all_goals first
    | exact local_jump runtime {state with process := _} _
    | rename_i process trace exception
      unfold State.raise
      rw [unwind_empty_handlers _ _ valid.1 valid.2]
      trivial

theorem local_conditional (runtime : Runtime World) (program : Program) (state : State World)
    (condition : Operand) (yes no : Edge) :
    LocalResult state (execTerm runtime program state (.condBr condition yes no)) := by
  simp only [execTerm]
  split
  · exact local_edge runtime state _
  · trivial

theorem local_activation_match {linked : LinkedReference edit source target}
    {before : State World} {masks : List (Nat → Bool)} {block : Block}
    (activation : ActivationHistory linked runtime before)
    (reachable : ProgramReachable runtime source before)
    (saved : CallerHistory linked runtime masks before.stack)
    (empty : before.frame.handlers = [])
    (read : (source.blocks before.currentModule)[before.frame.point.pc]? = some block)
    (locally : ssaLocalBlock block = true)
    (localResult : LocalResult before (exec runtime source before block))
    {targetStep : TracedStep (State World)}
    (matched : StepAgreement edit.pcLayout activation.mask masks
      (exec runtime source before block) targetStep) :
    MatchedMachineResult (ActivationAgreement linked runtime) (exec runtime source before block) targetStep := by
  refine matched.map ?_ ?_
  · intro trace a b takes next
    have samePlace : before.stack = a.stack ∧ before.currentModule = a.currentModule := by
      simpa only [takes, LocalResult] using localResult
    have full : step runtime source before = .next trace a := by rw [step, read]; exact takes
    have atLocal : ssaLocalPoint source before = true := by
      simpa only [ssaLocalPoint, read, Option.any_some] using locally
    have localStep : ssaLocalStep runtime source before = .next trace a :=
      scopedStep_next.mpr ⟨full, atLocal, samePlace⟩
    obtain ⟨continued, mask⟩ := activation.localStep reachable empty localStep
    refine ⟨continued, masks, samePlace.1 ▸ saved, ?_⟩
    rwa [mask]
  · intro trace a b suspended _
    rw [suspended] at localResult
    exact False.elim localResult

private theorem return_not_blocked {state : State World} {values : List FullVal}
    {trace : Trace} {after : State World} :
    FullMachine.returnValues state values ≠ .blocked trace after := by
  intro blocked
  unfold FullMachine.returnValues at blocked
  cases stack : state.stack with
  | nil =>
    rw [stack] at blocked
    simp only at blocked
    split at blocked <;> cases blocked
  | cons caller tail =>
    rw [stack] at blocked
    simp only at blocked
    split at blocked <;> cases blocked

private theorem match_return {linked : LinkedReference edit source target}
    {before compared : State World} {mask : Nat → Bool} {masks : List (Nat → Bool)}
    (saved : CallerHistory linked runtime masks before.stack)
    (same : StateAgreement edit.pcLayout mask masks before compared) (values : List FullVal) :
    MatchedMachineResult (ActivationAgreement linked runtime)
      (FullMachine.returnValues before values) (FullMachine.returnValues compared values) :=
  (same.returnValues values).map (fun returned paired => return_to_caller saved returned paired)
    (fun blocked _ => False.elim (return_not_blocked blocked))

open Lean Elab Tactic in
local elab "lowerRewrite" : tactic => do
  let moduleName := `BeamcProofs.Opt.FullPassSound.Layout
  let ns := `BeamcProofs.Opt.FullPassSound
  let control := mkIdent (Lean.mkPrivateNameCore moduleName (ns.append `rewriteControl))
  let edge := mkIdent (Lean.mkPrivateNameCore moduleName (ns.append `rewriteEdge))
  evalTactic (← `(tactic| simp only [rewriteBlock, exec, $control:ident, $edge:ident]))

theorem retained_exec_matches {linked : LinkedReference edit source target}
    {before compared : State World} {masks : List (Nat → Bool)} {block : Block}
    (activation : ActivationHistory linked runtime before)
    (reachable : ProgramReachable runtime source before)
    (saved : CallerHistory linked runtime masks before.stack)
    (same : StateAgreement edit.pcLayout activation.mask masks before compared)
    (noHandlers : NoReferenceHandlers before)
    (read : (source.blocks before.currentModule)[before.frame.point.pc]? = some block)
    (fits : ReferenceBlock block)
    (direct : DirectEntry input before.currentModule block)
    (retained : edit.keepPc edit.referenceBase before.currentModule before.frame.point.pc = true)
    (rewrite : Operand → Operand)
    (reads : ∀ arg ∈ blockOperands block, (rewrite arg).read compared.frame.regs = arg.read before.frame.regs) :
    MatchedMachineResult (ActivationAgreement linked runtime)
      (exec runtime source before block)
      (exec runtime target compared (rewriteBlock (edit.pcLayout before.currentModule) rewrite block)) := by
  have comparedPc : compared.frame.point.pc = edit.pcLayout before.currentModule before.frame.point.pc :=
    congrArg Point.pc same.point
  have adjacent : edit.pcLayout before.currentModule (before.frame.point.pc + 1) = compared.frame.point.pc + 1 := by
    rw [comparedPc]
    simp only [FunctionEdit.pcLayout, Compaction.position_next, retained, ite_true]
  have direction (pc : Nat) : edit.pcLayout before.currentModule pc ≤ compared.frame.point.pc ↔
      pc ≤ before.frame.point.pc := by
    rw [comparedPc]
    exact Compaction.jump_direction _ _ _ retained
  have targetHandlers := same.empty_handlers noHandlers
  obtain ⟨exports, closures, _⟩ := edit.reference_tables linked.closureRelocation linked.sourceTranslation linked.targetTranslation
  have entries (m n arity pc : Nat) (lookup : source.exports m n arity = .function pc) :
      ReferenceEntry input ⟨m, pc⟩ :=
    linked_reference_function_entry linked.sourceTranslation linked.externalEntries lookup
  have closureEntries (m id : Nat) (handle : LocalFunEntry) (lookup : source.funs m id = some handle) :
      ReferenceEntry input ⟨m, handle.pc⟩ := linked_reference_closure_entry linked.sourceTranslation lookup
  have context (term : Term) (atPc : (source.blocks before.currentModule)[before.frame.point.pc]? =
      some (.control term)) (mode : CallMode) (atMode : controlCallMode term = some mode)
      (notBuiltin : NoBuiltinImport runtime source term) :
      MatchedCallContext edit.pcLayout activation.mask masks linked.maskAt (ReferenceEntry input) mode
        before compared (ActivationAgreement linked runtime) :=
    ⟨same, fun _ => adjacent, noHandlers.1, targetHandlers.1, noHandlers.2, targetHandlers.2,
      activation_call_post activation reachable saved atPc atMode notBuiltin⟩
  cases block with
  | ext _ => exact False.elim fits
  | prim body =>
    refine local_activation_match activation reachable saved noHandlers.1 read rfl
      (local_primitive runtime before noHandlers body) ?_
    exact same.prim runtime body rewrite noHandlers.1 targetHandlers.1 noHandlers.2 targetHandlers.2
      adjacent (fun pc _ => direction pc) reads
  | control term =>
    cases term
    case condBr condition yes no =>
      refine local_activation_match activation reachable saved noHandlers.1 read rfl
        (local_conditional runtime source before condition yes no) ?_
      lowerRewrite
      exact same.conditional runtime condition yes no rewrite (fun pc _ => direction pc) reads
    case checkReductions cost =>
      refine local_activation_match activation reachable saved noHandlers.1 read rfl (by exact ⟨rfl, rfl⟩) ?_
      lowerRewrite
      exact same.checkReductions runtime cost adjacent
    case callImport m n operands mode =>
      lowerRewrite
      rw [execTerm, execTerm, mapM_read_agreement operands reads, exports, closures]
      cases evaluated : operands.mapM (Operand.read before.frame.regs) with
      | none => exact .stuck
      | some args =>
        have width := (List.mapM_eq_some_iff_forall₂.mp evaluated).length_eq
        by_cases ap : runtime.isApply m n args.length = true
        · -- `erlang:apply/2,3`: no static builtin import; the generic call path unwraps it.
          have notBuiltin : NoBuiltinImport runtime source (.callImport m n operands mode) := by
            intro _ _ _ _ isImport notApply
            cases isImport
            rw [width, ap] at notApply
            cases notApply
          exact (context _ read mode rfl notBuiltin).externalCall runtime source.exports source.funs m n args
            entries closureEntries
        have notApply : runtime.isApply m n args.length = false := by simpa using ap
        refine static_import_matches (maskAt := linked.maskAt) same (fun _ => adjacent) noHandlers targetHandlers
          runtime source.exports source.funs m n args notApply
          (fun pc lookup => entries m n args.length pc lookup) ?_ ?_ ?_
        · intro callee lookup
          apply activation_call_post activation reachable saved read rfl
          intro modAtom funAtom actual argsMode termAt _
          cases termAt
          rw [width, lookup]
          intro impossible
          cases impossible
        · intro process value event builtin returned dst slot
          dsimp only
          intro related
          have observed : ReferenceBuiltinTransition runtime source before
              ({before with process}.advance.withRegs (before.frame.regs.write dst value)) := by
            intro modAtom funAtom actual argsMode loaded _ _
            cases Block.control.inj (Option.some.inj (read.symm.trans loaded))
            rw [step, read]
            change ∃ trace, execTerm runtime source before (.callImport m n operands mode) = _
            have chargedModule : (before.charge runtime 1).2.frame.point.modAtom = before.currentModule := rfl
            simp only [execTerm, evaluated, callExt, invokeExport_of_not_apply _ _ _ _ _ notApply,
              invokeResolved, builtin, State.currentModule]
            rw [chargedModule, returned]
            cases mode with
            | tail => cases slot
            | keep register => cases Option.some.inj slot; exact ⟨_, rfl⟩
            | keepMany registers =>
              cases registers with
              | nil => cases slot
              | cons register rest =>
                cases rest with
                | nil => cases Option.some.inj slot; exact ⟨_, rfl⟩
                | cons _ _ => cases slot
          have edge := call_continuation (term := .callImport m n operands mode) rfl
            (inline_call_destination slot) before.frame.point.pc
          obtain ⟨resumed, mask⟩ := resume_inline activation reachable read rfl edge process value observed
          refine ⟨resumed, masks, saved, ?_⟩
          rwa [mask]
        · intro process value a b trace _ returned _ related
          exact return_to_caller (callee := {before with process}) saved returned related
    all_goals first
      | exact False.elim fits
      | exact reference_nonlocal_matches runtime fits rfl direct
          (fun mode atMode => context _ read mode atMode (by
            intro _ _ _ _ impossible
            cases impossible)) exports closures entries closureEntries
          (match_return saved same) rewrite reads

private theorem retained_match {linked : LinkedGvn run source target}
    (sound : ScanSound (linked := linked) runtime) {before compared : State World}
    (related : RelatedExecution linked.reference runtime before compared)
    (retained : run.keepPc run.referenceBase before.currentModule before.frame.point.pc = true) :
    MatchedMachineResult (ActivationAgreement linked.reference runtime)
      (step runtime source before) (step runtime target compared) := by
  obtain ⟨reachable, activation, masks, saved, relation⟩ := related
  obtain ⟨block, rewrite, pre, operands, postOrFolded⟩ := activation.retained_code sound relation.frame.registers retained
  have targetModule : compared.currentModule = before.currentModule := relation.moduleAtom
  have targetPc : compared.frame.point.pc = run.pcLayout before.currentModule before.frame.point.pc :=
    congrArg Point.pc relation.point
  have noHandlers := empty_reference_handlers linked.sourceTranslation reachable
  have adequacy := reference_code_shape linked.sourceTranslation pre
  obtain ⟨sameBlock, read, coordinate⟩ := activation.location
  obtain rfl := Option.some.inj (pre.symm.trans read)
  have direct := coordinate.direct_entry activation.originalLink activation.originalResolve
  have sourceModule : before.currentModule = activation.originalFunction.mod_atom.val :=
    activation.history.functionRun.inModule
  rw [← sourceModule] at direct
  rcases postOrFolded with post | ⟨condOp, yesEdge, noEdge, truth, rfl, condHolds, post⟩
  · rw [step, step, pre, targetModule, targetPc, post]
    exact retained_exec_matches activation reachable saved relation noHandlers pre adequacy direct retained rewrite operands
  · rw [step, step, pre, targetModule, targetPc, post]
    refine local_activation_match activation reachable saved noHandlers.1 pre rfl
      (local_conditional runtime source before condOp yesEdge noEdge) ?_
    exact relation.folded_conditional (a := source) (b := target) runtime condOp yesEdge noEdge truth rewrite condHolds
      (fun pc _ => by rw [targetPc]; exact Compaction.jump_direction _ _ _ retained) operands

theorem LinkedGvn.source_replay {linked : LinkedGvn run source target}
    (sound : ScanSound (linked := linked) runtime) {before compared : State World}
    (related : RelatedExecution linked.reference runtime before compared) :
    ∃ steps ready, Segment (step runtime source) before steps [] ready ∧
      ProgramReachable runtime source ready ∧
      MatchedMachineResult (ActivationAgreement linked.reference runtime)
        (step runtime source ready) (step runtime target compared) := by
  obtain ⟨steps, ready, path, still, retained⟩ := replay_to_retained sound related
  exact ⟨steps, ready, path, still.1, retained_match sound still retained⟩

/-- A retained reference step is reached after a finite silent source prefix. -/
def ReferenceReplay (linked : LinkedReference edit source target) (runtime : Runtime World) : Prop :=
  ∀ {before compared : State World}, RelatedExecution linked runtime before compared →
    ∃ steps ready, Segment (step runtime source) before steps [] ready ∧
      ProgramReachable runtime source ready ∧
      MatchedMachineResult (ActivationAgreement linked runtime)
        (step runtime source ready) (step runtime target compared)

def LinkedReference.simulationOfReplay (linked : LinkedReference edit source target)
    (replay : ReferenceReplay linked runtime) :
    StutteringSimulation (step runtime target) (step runtime source) where
  related := fun target source => RelatedExecution linked runtime source target
  rank := fun _ _ => 0
  continuing := by
    intro compared before related trace advanced takes
    obtain ⟨steps, ready, path, reached, matched⟩ := replay related
    rw [takes] at matched
    generalize sourceStep : step runtime source ready = result at matched
    cases matched with
    | next preserves =>
      rename_i sourceAfter
      have retained : Segment (step runtime source) ready 1 trace sourceAfter := by
        simpa only [List.append_nil] using Segment.cons sourceStep (.nil _)
      refine ⟨steps + 1, trace, _, path.append retained, ⟨.next reached sourceStep, preserves⟩,
        rfl, ?_⟩
      omega
  finished := by
    intro compared before related trace final takes
    obtain ⟨steps, ready, path, reached, matched⟩ := replay related
    rw [takes] at matched
    generalize sourceStep : step runtime source ready = result at matched
    cases matched
    exact ⟨steps, [], trace, ready, path, sourceStep, rfl⟩
  suspended := by
    intro compared before related trace advanced takes
    obtain ⟨steps, ready, path, reached, matched⟩ := replay related
    rw [takes] at matched
    generalize sourceStep : step runtime source ready = result at matched
    cases matched with
    | blocked preserves =>
      exact ⟨steps, [], trace, ready, _, path, sourceStep,
        ⟨.blocked reached sourceStep, preserves⟩, rfl⟩

/-- Each continuing target step replays the skipped duplicates and takes
one retained source step. -/
noncomputable def LinkedGvn.simulation (linked : LinkedGvn run source target)
    (sound : ScanSound (linked := linked) runtime) :
    StutteringSimulation (step runtime target) (step runtime source) :=
  linked.reference.simulationOfReplay (LinkedGvn.source_replay sound)

private theorem export_source_entry {linked : LinkedReference edit source target}
    (call : ExportedCall) {point : Point} (entry : call.entry source = some point) :
    ReferenceEntry input point := by
  unfold ExportedCall.entry at entry
  split at entry
  · split at entry
    · rename_i pc found
      cases Option.some.inj entry
      exact linked_reference_function_entry linked.sourceTranslation linked.externalEntries found
    cases entry
  · cases entry

theorem LinkedReference.initial (linked : LinkedReference edit source target)
    (call : ExportedCall) (process : Process World)
    {original optimized : Point} (valid : call.ValidFor source)
    (originalEntry : call.entry source = some original) (optimizedEntry : call.entry target = some optimized) :
    RelatedExecution linked runtime (State.initial original process call.args)
      (State.initial optimized process call.args) := by
  have exportEq := (edit.reference_tables linked.closureRelocation linked.sourceTranslation linked.targetTranslation).1
  have relocation := edit.pcLayout.exportedCall_entry call exportEq
  rw [originalEntry, optimizedEntry] at relocation
  have location : optimized = edit.pcLayout.point original := Option.some.inj relocation
  subst optimized
  obtain ⟨history, _⟩ := ActivationHistory.initial (runtime := runtime) (linked := linked) original
    (export_source_entry (linked := linked) call originalEntry) process call.args []
  exact ⟨.entry call process original valid originalEntry, history, [], .nil,
    ⟨⟨rfl, RegistersAgree.refl _ _⟩, .nil, rfl⟩⟩

theorem LinkedGvn.initial (linked : LinkedGvn run source target)
    (sound : ScanSound (linked := linked) runtime) (call : ExportedCall) (process : Process World)
    {original optimized : Point} (valid : call.ValidFor source)
    (originalEntry : call.entry source = some original) (optimizedEntry : call.entry target = some optimized) :
    (linked.simulation sound).related (State.initial optimized process call.args)
      (State.initial original process call.args) :=
  linked.reference.initial call process valid originalEntry optimizedEntry

end BeamcProofs.Opt.FullPassSound.Gvn
