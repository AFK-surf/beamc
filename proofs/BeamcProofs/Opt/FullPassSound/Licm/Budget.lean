import BeamcProofs.Opt.Extracted.ProgramSimulation
import BeamcProofs.Opt.FullPassSound.Gvn.StepAgreement

namespace BeamcProofs.Opt.FullPassSound.Licm

open Spec FullMachine FullSsa

def outcomeBudget (budget : Nat) : PrimOutcome World → PrimOutcome World
  | .values values process trace => .values values { process with reds := budget } trace
  | .failed exception process trace => .failed exception { process with reds := budget } trace
  | .malformed => .malformed

local elab "primitiveHelper%" helper:ident : term => do
  let namespaceName := `BeamcProofs.Spec
  let moduleName := `BeamcProofs.Spec.FullPrim
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName (namespaceName.append helper.getId))

local macro "unfoldPrimitive " helper:ident : tactic => do
  let namespaceName := `BeamcProofs.Spec
  let moduleName := `BeamcProofs.Spec.FullPrim
  let constant := Lean.mkPrivateNameCore moduleName (namespaceName.append helper.getId)
  `(tactic| unfold $(Lean.mkIdent constant))

private abbrev consume := primitiveHelper% consume
private abbrev arithmetic := primitiveHelper% arithmetic
private abbrev fixnumCheckedOutcome := primitiveHelper% fixnumCheckedOutcome
private abbrev divRem := primitiveHelper% divRem
private abbrev mapGetMany := primitiveHelper% mapGetMany
private abbrev mapPutMany := primitiveHelper% mapPutMany
private abbrev evalIndependent := primitiveHelper% evalIndependent
private abbrev floatArith := primitiveHelper% floatArith
private abbrev consumeDecoded := primitiveHelper% consumeDecoded
private abbrev bsGetFloatAt := primitiveHelper% bsGetFloatAt

private theorem getCtx_budget (process : Process World) (budget : Nat) (arg : FullVal) :
    (primitiveHelper% getCtx) { process with reds := budget } arg =
      (primitiveHelper% getCtx) process arg := by
  cases arg <;> rfl

private theorem oversized_budget (process : Process World) (budget : Nat) (args : List FullVal) :
    oversized { process with reds := budget } args = oversized process args := rfl

private theorem bif_call_budget (runtime : Runtime World) (process : Process World)
    (budget caller modAtom funAtom : Nat) (args : List FullVal) :
    runtime.bifCall { process with reds := budget } caller modAtom funAtom args =
      runtime.bifCall process caller modAtom funAtom args :=
  Runtime.bifCall_congr rfl rfl caller modAtom funAtom args

private theorem consume_budget (process : Process World) (budget : Nat) (arg : FullVal)
    (width : MatchCtx → Option Nat) (read : BitSlice → List FullVal) :
    consume { process with reds := budget } arg width read =
      outcomeBudget budget (consume process arg width read) := by
  unfold consume
  unfoldPrimitive consume
  rw [getCtx_budget]
  split <;> try rfl
  split <;> rfl

private theorem arithmetic_budget (process : Process World) (budget : Nat) (op : FloatOp)
    (operation : Int → Int → Int) (args : List FullVal) :
    arithmetic op operation { process with reds := budget } args =
      outcomeBudget budget (arithmetic op operation process args) := by
  unfold arithmetic
  unfoldPrimitive arithmetic
  split
  · unfold arithOutcome
    split
    · split <;> rfl
    all_goals rfl
  · rfl

private theorem fixnumChecked_budget (process : Process World) (budget : Nat) (op : I64Op)
    (args : List FullVal) :
    fixnumCheckedOutcome op { process with reds := budget } args =
      outcomeBudget budget (fixnumCheckedOutcome op process args) := by
  unfold fixnumCheckedOutcome
  unfoldPrimitive fixnumCheckedOutcome
  split
  · split <;> rfl
  · rfl

private theorem divRem_budget (process : Process World) (budget : Nat) (rem raw : Bool)
    (args : List FullVal) :
    divRem rem raw { process with reds := budget } args =
      outcomeBudget budget (divRem rem raw process args) := by
  unfold divRem
  unfoldPrimitive divRem
  split <;> repeat' (first | rfl | split)

private theorem mapGet_budget (process : Process World) (budget : Nat) (withResults : Bool)
    (args : List FullVal) :
    mapGetMany withResults { process with reds := budget } args =
      outcomeBudget budget (mapGetMany withResults process args) := by
  unfold mapGetMany
  unfoldPrimitive mapGetMany
  split <;> repeat' (first | rfl | split)

private theorem mapPut_budget (process : Process World) (budget : Nat) (exactKeys : Bool)
    (entries : List (FullVal × FullVal)) (args : List FullVal) :
    mapPutMany exactKeys { process with reds := budget } entries args =
      outcomeBudget budget (mapPutMany exactKeys process entries args) := by
  cases args with
  | nil => rfl
  | cons key rest =>
    cases rest with
    | nil => rfl
    | cons value tail =>
      unfold mapPutMany
      unfoldPrimitive mapPutMany
      split
      · rfl
      · exact mapPut_budget process budget exactKeys _ tail
termination_by args.length

private theorem floatArith_budget (process : Process World) (budget : Nat) (op : FloatOp)
    (a b : UInt64) :
    floatArith op { process with reds := budget } a b =
      outcomeBudget budget (floatArith op process a b) := by
  unfold floatArith
  unfoldPrimitive floatArith
  dsimp only
  repeat' (first | rfl | split)

private theorem consumeDecoded_budget (process : Process World) (budget : Nat) (ref : FullVal)
    (decode : List Bool → Option (List FullVal × Nat)) :
    consumeDecoded { process with reds := budget } ref decode =
      outcomeBudget budget (consumeDecoded process ref decode) := by
  unfold consumeDecoded
  unfoldPrimitive consumeDecoded
  rw [getCtx_budget]
  repeat' (first | rfl | split)

private theorem bsGetFloatAt_budget (process : Process World) (budget : Nat) (ref size : FullVal)
    (unit : Nat) (endian : Endian) :
    bsGetFloatAt { process with reds := budget } ref size unit endian =
      outcomeBudget budget (bsGetFloatAt process ref size unit endian) := by
  unfold bsGetFloatAt
  unfoldPrimitive bsGetFloatAt
  split
  · split
    · exact consumeDecoded_budget process budget ref _
    · rfl
  · rfl

private theorem independent_budget (runtime : Runtime World) (process : Process World)
    (budget : Nat) (op : Prim) (args : List FullVal) :
    evalIndependent runtime { process with reds := budget } op args =
      outcomeBudget budget (evalIndependent runtime process op args) := by
  unfold evalIndependent
  unfoldPrimitive evalIndependent
  split
  all_goals dsimp (config := { failIfUnchanged := false }) only
  all_goals simp (config := { failIfUnchanged := false }) only [getCtx_budget, Runtime.lookIn_setReds]
  all_goals first
    | rfl
    | apply arithmetic_budget
    | apply fixnumChecked_budget
    | apply divRem_budget
    | apply mapGet_budget
    | apply mapPut_budget
    | apply consume_budget
    | apply floatArith_budget
    | apply consumeDecoded_budget
    | apply bsGetFloatAt_budget
    | repeat' (first | rfl | split)

/-- The primitive machine cannot observe the scheduler's remaining budget.
Budget changes carry through values and failures without altering their trace. -/
theorem primitive_budget (runtime : Runtime World) (caller : Nat) (process : Process World)
    (budget : Nat) (op : Prim) (args : List FullVal) :
    op.eval runtime caller { process with reds := budget } args =
      outcomeBudget budget (op.eval runtime caller process args) := by
  unfold Prim.eval
  split
  · repeat' (first | rfl | split)
  · repeat' (first | rfl | split)
  · rename_i modAtom funAtom
    simp only [Runtime.callBif_bifStep, bif_call_budget]
    generalize call : runtime.bifCall process caller modAtom funAtom args = response
    obtain ⟨outcome, world, trace⟩ := response
    cases outcome <;> cases runtime <;> simp_all [outcomeBudget]
  · rename_i modAtom funAtom
    rw [oversized_budget]
    split
    · rfl
    · simp only [Runtime.callBif_bifStep, bif_call_budget]
      generalize call : runtime.bifCall process caller modAtom funAtom args = response
      obtain ⟨outcome, world, trace⟩ := response
      cases outcome <;> cases runtime <;> simp_all [outcomeBudget]
  · rename_i modAtom funAtom
    simp only [Runtime.callBif_bifStep, bif_call_budget]
    generalize call : runtime.bifCall process caller modAtom funAtom args = response
    obtain ⟨outcome, world, trace⟩ := response
    cases outcome <;> cases runtime <;> simp_all [outcomeBudget]
  · exact independent_budget runtime process budget _ args

def withBudget (state : State World) (budget : Nat) : State World :=
  { state with process := { state.process with reds := budget } }

/-- Remove scheduler bookkeeping while retaining all observable outcomes
and every non-budget component of the successor state. -/
def observedResult : TracedStep (State World) → TracedStep (State World)
  | .next trace next => .next (eraseInternalEvents trace) (withBudget next 0)
  | .done trace outcome => .done (eraseInternalEvents trace) outcome
  | .blocked trace state => .blocked (eraseInternalEvents trace) (withBudget state 0)
  | .stuck => .stuck

private theorem observed_prepend (trace : Trace) (step : TracedStep (State World)) :
    observedResult (step.prepend trace) = (observedResult step).prepend (eraseInternalEvents trace) := by
  cases step <;> simp [observedResult, TracedStep.prepend, eraseInternalEvents_append]

private theorem erase_charge (slice reds cost : Nat) :
    eraseInternalEvents (Spec.charge slice reds cost).1 = [] := by
  unfold Spec.charge
  split <;> simp [yieldTrace, eraseInternalEvents]

private theorem charged_jump (runtime : Runtime World) (state : State World) (target : Nat) :
    observedResult (jump runtime state target) = .next [] (withBudget (state.atPc target) 0) := by
  unfold jump
  split
  · simp only [State.charge, observedResult, erase_charge]
    rfl
  · rfl

theorem jump_budget (runtime : Runtime World) (s : State World) (budget target : Nat) :
    observedResult (jump runtime (withBudget s budget) target) =
      observedResult (jump runtime s target) := by
  rw [charged_jump, charged_jump]
  rfl

theorem edge_budget (runtime : Runtime World) (s : State World) (budget : Nat) (edge : Edge) :
    observedResult (execEdge runtime (withBudget s budget) edge) =
      observedResult (execEdge runtime s edge) := by
  simp only [execEdge, withBudget]
  split
  · rfl
  · apply jump_budget _ (s.withRegs _)

private theorem unwind_budget (process : Process World) (budget : Nat) (exception : Exception)
    (frame : Frame) (stack : List Continuation) :
    observedResult (unwind { process with reds := budget } exception frame stack) =
      observedResult (unwind process exception frame stack) := by
  induction stack generalizing frame with
  | nil => unfold unwind; split <;> rfl
  | cons continuation stack ih =>
    unfold unwind
    dsimp only
    repeat' split
    all_goals first
      | rfl
      | exact ih _
      | (rename_i heq
         simp only [List.cons.injEq] at heq
         obtain ⟨rfl, rfl⟩ := heq
         exact ih _)

theorem raise_budget (s : State World) (budget : Nat) (exception : Exception) :
    observedResult ((withBudget s budget).raise exception) = observedResult (s.raise exception) :=
  unwind_budget s.process budget exception s.frame s.stack

theorem execPrim_budget (runtime : Runtime World) (s : State World) (budget : Nat) (body : PrimBlock) :
    observedResult (execPrim runtime (withBudget s budget) body) =
      observedResult (execPrim runtime s body) := by
  simp only [execPrim, withBudget, State.currentModule]
  split
  · rfl
  · rename_i args reads
    rw [primitive_budget]
    cases ran : body.op.eval runtime s.frame.point.modAtom s.process args with
    | malformed => rfl
    | values defs process trace =>
      simp only [outcomeBudget]
      split <;> rfl
    | failed exception process trace =>
      simp only [outcomeBudget, observed_prepend]
      cases body.failBlock with
      | none =>
        exact congrArg (fun result : TracedStep (State World) =>
          result.prepend (eraseInternalEvents trace)) (raise_budget { s with process := process } budget exception)
      | some target =>
        exact congrArg (fun result : TracedStep (State World) =>
          result.prepend (eraseInternalEvents trace)) (jump_budget runtime { s with process := process } budget target)


local elab "machineHelper%" helper:ident : term => do
  let moduleName := `BeamcProofs.Spec.FullMachine
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))

private abbrev returnCallImpl {World : Type} := @BeamcProofs.Spec.FullMachine.returnCall World

private theorem returnValues_budget (s : State World) (budget : Nat) (values : List FullVal) :
    observedResult (returnValues (withBudget s budget) values) = observedResult (returnValues s values) := by
  simp only [returnValues, withBudget]
  repeat' (first | rfl | split)

private theorem returnCall_budget (s : State World) (budget : Nat) (mode : CallMode) (value : FullVal) :
    observedResult (returnCallImpl (withBudget s budget) mode value) =
      observedResult (returnCallImpl s mode value) := by
  cases mode
  case tail => exact returnValues_budget s budget [value]
  case keep => rfl
  case keepMany dsts =>
    cases dsts with
    | nil => rfl
    | cons _ rest => cases rest <;> rfl

private theorem enterCall_budget (s : State World) (budget : Nat) (point : Point)
    (args : List FullVal) (mode : CallMode) :
    observedResult (enterCall (withBudget s budget) point args mode) =
      observedResult (enterCall s point args mode) := rfl

private theorem resolved_budget (runtime : Runtime World) (exports : Exports)
    (s : State World) (budget modAtom fn : Nat) (args : List FullVal) (mode : CallMode) :
    observedResult (invokeResolved runtime exports (withBudget s budget) modAtom fn args mode) =
      observedResult (invokeResolved runtime exports s modAtom fn args mode) := by
  cases answer : exports modAtom fn args.length
  case function pc =>
    simpa only [invokeResolved, answer] using
      enterCall_budget s budget ⟨modAtom, pc⟩ args mode
  case undefined => simp only [invokeResolved, answer, raise_budget]
  case builtin =>
    simp only [invokeResolved, answer, Runtime.callBif_bifStep, withBudget, State.currentModule, bif_call_budget]
    generalize r : runtime.bifCall s.process s.frame.point.modAtom modAtom fn args = response
    obtain ⟨outcome, world, trace⟩ := response
    cases outcome with
    | returned value =>
      cases runtime
      simp_all only [observed_prepend]
      exact congrArg (fun result => TracedStep.prepend _ result)
        (returnCall_budget { s with process := { s.process with world } } budget mode value)
    | raised exception =>
      cases runtime
      simp_all only [observed_prepend]
      exact congrArg (fun result => TracedStep.prepend _ result)
        (raise_budget { s with process := { s.process with world } } budget exception)

private theorem observe_charge (runtime : Runtime World) (s : State World) (cost : Nat)
    (perform : State World → TracedStep (State World))
    (same : ∀ budget, observedResult (perform (withBudget s budget)) = observedResult (perform s)) :
    observedResult ((perform (s.charge runtime cost).2).prepend (s.charge runtime cost).1) =
      observedResult (perform s) := by
  rw [observed_prepend]
  change (observedResult (perform (withBudget s (Spec.charge runtime.sliceReds s.process.reds cost).2))).prepend
    (eraseInternalEvents (Spec.charge runtime.sliceReds s.process.reds cost).1) = _
  rw [erase_charge, same]
  cases observedResult (perform s) <;> simp [TracedStep.prepend]

private theorem enterLocal_budget (runtime : Runtime World) (funs : FunEntries) (s : State World) (budget : Nat)
    (funVal : FullVal) (m i a : Nat) (captures args : List FullVal) (mode : CallMode) :
    observedResult (enterLocalFun runtime funs (withBudget s budget) funVal m i a captures args mode) =
      observedResult (enterLocalFun runtime funs s funVal m i a captures args mode) := by
  unfold enterLocalFun
  by_cases accepted : args.length = a
  · simp only [accepted, ne_eq, not_true_eq_false, ite_false]
    cases funs m i with
    | none => exact raise_budget s budget _
    | some found =>
      by_cases correct : found.signature = ⟨a, captures.length⟩
      · simp only [correct, ite_true]
        exact enterCall_budget s budget _ _ _
      · simp only [correct, ite_false]
        exact raise_budget s budget _
  · simp only [accepted, ne_eq, not_false_eq_true, ite_true]
    exact raise_budget s budget _

/-- A reduction charge in front of a budget-independent continuation leaves the observed result
budget-independent. -/
private theorem charged_budget (runtime : Runtime World) (s : State World) (budget cost : Nat)
    (perform : State World → TracedStep (State World))
    (same : ∀ st b, observedResult (perform (withBudget st b)) = observedResult (perform st)) :
    observedResult ((perform ((withBudget s budget).charge runtime cost).2).prepend
        ((withBudget s budget).charge runtime cost).1) =
      observedResult ((perform (s.charge runtime cost).2).prepend (s.charge runtime cost).1) := by
  rw [observe_charge runtime (withBudget s budget) cost perform (fun b => same _ b),
    observe_charge runtime s cost perform (fun b => same _ b), same]

private theorem invokeExport_budget (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (s : State World) (budget modAtom fn : Nat) (args : List FullVal) (mode : CallMode) :
    observedResult (invokeExport runtime exports funs (withBudget s budget) modAtom fn args mode) =
      observedResult (invokeExport runtime exports funs s modAtom fn args mode) := by
  unfold invokeExport
  split
  · cases unwrapApply runtime modAtom fn args with
    | call m f xs evs cost =>
      exact charged_budget runtime s budget cost
        (fun st => (invokeResolved runtime exports st m f xs mode).prepend evs)
        (fun st b => by simp only [observed_prepend, resolved_budget])
    | localFun funVal m i a captures xs evs cost =>
      exact charged_budget runtime s budget cost
        (fun st => (enterLocalFun runtime funs st funVal m i a captures xs mode).prepend evs)
        (fun st b => by simp only [observed_prepend, enterLocal_budget])
    | raise exc evs cost =>
      exact charged_budget runtime s budget cost
        (fun st => (st.raise exc).prepend evs)
        (fun st b => by simp only [observed_prepend, raise_budget])
  · exact resolved_budget runtime exports s budget modAtom fn args mode

private theorem local_call_observed (runtime : Runtime World) (s : State World) (target : Nat)
    (args : List FullVal) (mode : CallMode) :
    observedResult (callLocal runtime s target args mode) =
      observedResult (enterCall s ⟨s.currentModule, target⟩ args mode) :=
  observe_charge runtime s 1 (fun state => enterCall state ⟨state.currentModule, target⟩ args mode)
    (fun budget => enterCall_budget s budget ⟨s.currentModule, target⟩ args mode)

private theorem external_call_observed (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (s : State World) (m n : Nat) (args : List FullVal) (mode : CallMode) :
    observedResult (callExt runtime exports funs s m n args mode) =
      observedResult (invokeExport runtime exports funs s m n args mode) :=
  observe_charge runtime s 1 (fun state => invokeExport runtime exports funs state m n args mode)
    (fun budget => invokeExport_budget runtime exports funs s budget m n args mode)

private def applyWithoutCharge (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (s : State World) (m n : FullVal) (args : List FullVal) (mode : CallMode) : TracedStep (State World) :=
  match m, n with
  | .atom m, .atom n =>
    (invokeExport runtime exports funs s m n args mode).prepend [.evApply m n args]
  | _, _ => s.raise badarg

private theorem applyWithoutCharge_budget (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (s : State World) (budget : Nat) (m n : FullVal) (args : List FullVal) (mode : CallMode) :
    observedResult (applyWithoutCharge runtime exports funs (withBudget s budget) m n args mode) =
      observedResult (applyWithoutCharge runtime exports funs s m n args mode) := by
  unfold applyWithoutCharge
  split
  · simp only [observed_prepend, invokeExport_budget]
  · exact raise_budget s budget badarg

private theorem apply_observed (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (s : State World) (m n : FullVal) (args : List FullVal) (mode : CallMode) :
    observedResult (FullMachine.apply runtime exports funs s m n args mode) =
      observedResult (applyWithoutCharge runtime exports funs s m n args mode) :=
  observe_charge runtime s 1 (fun state => applyWithoutCharge runtime exports funs state m n args mode)
    (fun budget => applyWithoutCharge_budget runtime exports funs s budget m n args mode)

private def closureWithoutCharge (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (s : State World) (funVal : FullVal) (args : List FullVal) (mode : CallMode) :
    TracedStep (State World) :=
  match funVal with
  | .fn target captures =>
    let argList := args.foldr FullVal.cons .nil
    let badArity := s.raise ⟨.error, .tuple [.atom atomBadarity, .tuple [funVal, argList]], .nil⟩
    TracedStep.prepend [.evFunCall target args] <| match target with
    | .local modAtom index arity =>
      if args.length ≠ arity then badArity
      else match funs modAtom index with
        | some entry =>
          if entry.signature = ⟨arity, captures.length⟩ then
            enterCall s ⟨modAtom, entry.pc⟩ (args ++ captures) mode
          else s.raise (unresolvedLocalExc runtime funVal modAtom args captures)
        | none => s.raise (unresolvedLocalExc runtime funVal modAtom args captures)
    | .exported modAtom funAtom arity =>
      if args.length = arity then invokeExport runtime exports funs s modAtom funAtom args mode
      else badArity
    | .legacy _ => s.raise (legacyFunExc funVal)
  | _ => s.raise ⟨.error, .tuple [.atom atomBadfun, funVal], .nil⟩

private theorem closureWithoutCharge_budget (runtime : Runtime World) (exports : Exports)
    (funs : FunEntries) (s : State World) (budget : Nat) (funVal : FullVal)
    (args : List FullVal) (mode : CallMode) :
    observedResult (closureWithoutCharge runtime exports funs (withBudget s budget) funVal args mode) =
      observedResult (closureWithoutCharge runtime exports funs s funVal args mode) := by
  cases funVal
  all_goals try exact raise_budget s budget _
  case fn target captures =>
    simp only [closureWithoutCharge, observed_prepend]
    congr 1
    cases target
    case «local» m i a =>
      dsimp only
      by_cases accepted : args.length = a
      · rw [ite_eq_right (not_not_intro accepted), ite_eq_right (not_not_intro accepted)]
        cases funs m i with
        | none => exact raise_budget s budget _
        | some found =>
          by_cases correct : found.signature = ⟨a, captures.length⟩
          · simp only [correct, ite_true]
            exact enterCall_budget s budget _ _ _
          · simp only [correct, ite_false]; exact raise_budget s budget _
      · simp only [ite_eq_left accepted]
        exact raise_budget s budget _
    case exported m n a =>
      dsimp only
      by_cases accepted : args.length = a
      · simp only [accepted, ite_true, invokeExport_budget]
      · simp only [accepted, ite_false]
        exact raise_budget s budget _
    case legacy => exact raise_budget s budget _

private theorem closure_observed (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (s : State World) (funVal : FullVal) (args : List FullVal) (mode : CallMode) :
    observedResult (callFun runtime exports funs s funVal args mode) =
      observedResult (closureWithoutCharge runtime exports funs s funVal args mode) :=
  observe_charge runtime s 1 (fun state => closureWithoutCharge runtime exports funs state funVal args mode)
    (fun budget => closureWithoutCharge_budget runtime exports funs s budget funVal args mode)

/-- The reference bridge's control instructions are budget-independent
after scheduler events and the remaining reductions are erased. -/
theorem execTerm_budget (runtime : Runtime World) (p : Program) (s : State World) (budget : Nat)
    (term : Term) (supported : Gvn.ReferenceBlock (.control term)) :
    observedResult (execTerm runtime p (withBudget s budget) term) =
      observedResult (execTerm runtime p s term) := by
  cases term
  all_goals try exact False.elim supported
  all_goals simp only [execTerm]
  case checkReductions =>
    simp only [State.charge, observedResult, erase_charge]
    rfl
  all_goals simp only [withBudget]
  all_goals
    split
    all_goals
      first
      | rfl
      | exact edge_budget runtime s budget _
      | exact returnValues_budget s budget _
      | rw [local_call_observed, local_call_observed]; exact enterCall_budget s budget _ _ _
      | rw [external_call_observed, external_call_observed]; exact invokeExport_budget _ _ _ s budget _ _ _ _
      | rw [apply_observed, apply_observed]; exact applyWithoutCharge_budget _ _ _ s budget _ _ _ _
      | rw [closure_observed, closure_observed]; exact closureWithoutCharge_budget _ _ _ s budget _ _ _
      | split
        · rw [local_call_observed, local_call_observed]; exact enterCall_budget s budget _ _ _
        · rfl

theorem stateAgreement_withBudget {layout : PcLayout} {mask : Nat → Bool}
    {saved : List (Nat → Bool)} {source target : State World}
    (agrees : Gvn.StateAgreement layout mask saved source target) (budget : Nat) :
    Gvn.StateAgreement layout mask saved (withBudget source budget) (withBudget target budget) :=
  ⟨agrees.frame, agrees.callers,
    congrArg (fun process : Process World => { process with reds := budget }) agrees.process⟩

/-- Scheduler direction may change at an inserted block. The projected
jump still agrees whenever its destination uses the paired code address. -/
theorem observed_jump_agrees {layout : PcLayout} {mask : Nat → Bool}
    {saved : List (Nat → Bool)} {source target : State World}
    (runtime : Runtime World) (agrees : Gvn.StateAgreement layout mask saved source target) (dest : Nat) :
    Gvn.StepAgreement layout mask saved (observedResult (jump runtime source dest))
      (observedResult (jump runtime target (layout source.currentModule dest))) := by
  rw [charged_jump, charged_jump]
  exact .next (stateAgreement_withBudget (agrees.atPc dest) 0)

/-- Operand and frame agreement give equal observed primitive transitions,
including a backward edge whose relocated branch pays a different budget. -/
theorem observed_primitive_agrees {layout : PcLayout} {mask : Nat → Bool}
    {saved : List (Nat → Bool)} {source target : State World}
    (runtime : Runtime World) (agrees : Gvn.StateAgreement layout mask saved source target)
    (body : PrimBlock)
    (oldHandlers : Gvn.NoReferenceHandlers source) (newHandlers : Gvn.NoReferenceHandlers target)
    (adjacent : layout source.currentModule (source.frame.point.pc + 1) = target.frame.point.pc + 1)
    (sameReads : body.args.mapM (Operand.read target.frame.regs) =
      body.args.mapM (Operand.read source.frame.regs)) :
    Gvn.StepAgreement layout mask saved (observedResult (execPrim runtime source body))
      (observedResult (execPrim runtime target
        {body with failBlock := body.failBlock.map (layout source.currentModule)})) := by
  unfold execPrim
  simp only [sameReads, agrees.moduleAtom, agrees.process]
  cases fetched : body.args.mapM (Operand.read source.frame.regs) with
  | none => exact .stuck
  | some operands =>
    dsimp only
    cases result : body.op.eval runtime source.currentModule source.process operands with
    | malformed => exact .stuck
    | values values process trace =>
      dsimp only
      cases written : bindResults source.frame.regs body.replacements values with
      | none =>
        have missing : bindResults target.frame.regs body.replacements values = none := by
          cases possible : bindResults target.frame.regs body.replacements values with
          | none => rfl
          | some regs =>
            have reversed : Gvn.RegistersAgree mask target.frame.regs source.frame.regs :=
              fun index visible => (agrees.frame.registers index visible).symm
            obtain ⟨_, writes, _⟩ := reversed.bindResults possible
            rw [writes] at written
            cases written
        rw [missing]
        exact .stuck
      | some regs =>
        obtain ⟨other, installed, together⟩ := agrees.frame.registers.bindResults written
        rw [installed]
        exact .next (stateAgreement_withBudget (((agrees.withProcess process).advance adjacent).withRegs together) 0)
    | failed exception process trace =>
      dsimp only
      simp only [observed_prepend]
      apply Gvn.StepAgreement.prepend
      cases exit : body.failBlock with
      | some dest =>
        exact observed_jump_agrees runtime (agrees.withProcess process) dest
      | none =>
        change Gvn.StepAgreement layout mask saved
          (observedResult ({source with process}.raise exception))
          (observedResult ({target with process}.raise exception))
        unfold State.raise
        rw [Gvn.unwind_empty_handlers _ _ oldHandlers.1 oldHandlers.2,
          Gvn.unwind_empty_handlers _ _ newHandlers.1 newHandlers.2]
        exact .done _ _

end BeamcProofs.Opt.FullPassSound.Licm
