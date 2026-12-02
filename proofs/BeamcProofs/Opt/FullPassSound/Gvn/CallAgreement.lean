import BeamcProofs.Opt.FullPassSound.Gvn.StepAgreement

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Spec FullMachine FullSsa

inductive MatchedMachineResult (post : State World → State World → Prop) :
    TracedStep (State World) → TracedStep (State World) → Prop
  | stuck : MatchedMachineResult post .stuck .stuck
  | done trace final : MatchedMachineResult post (.done trace final) (.done trace final)
  | next {trace source target} : post source target →
      MatchedMachineResult post (.next trace source) (.next trace target)
  | blocked {trace source target} : post source target →
      MatchedMachineResult post (.blocked trace source) (.blocked trace target)

theorem MatchedMachineResult.prepend {post : State World → State World → Prop}
    {left right : TracedStep (State World)} (matched : MatchedMachineResult post left right)
    (trace : Trace) : MatchedMachineResult post (left.prepend trace) (right.prepend trace) := by
  cases matched
  · exact .stuck
  · exact .done _ _
  · exact .next ‹_›
  · exact .blocked ‹_›

theorem StepAgreement.map {layout : PcLayout} {mask : Nat → Bool} {masks : List (Nat → Bool)}
    {left right : TracedStep (State World)}
    {post : State World → State World → Prop}
    (matched : StepAgreement layout mask masks left right)
    (next : ∀ {trace a b}, left = .next trace a →
      StateAgreement layout mask masks a b → post a b)
    (blocked : ∀ {trace a b}, left = .blocked trace a →
      StateAgreement layout mask masks a b → post a b) :
    MatchedMachineResult post left right := by
  cases matched
  · exact .stuck
  · exact .done _ _
  · exact .next (next rfl ‹_›)
  · exact .blocked (blocked rfl ‹_›)

def inlineReturnSlot : CallMode → Option Nat
  | .keep dst | .keepMany [dst] => some dst
  | _ => none

/-- The proof of a call's continuation supplies the invariant at the
callee's entry, after an inline result, and on a tail return. -/
structure CallPost (layout : PcLayout) (mask : Nat → Bool) (masks : List (Nat → Bool))
    (maskAt : Point → Nat → Bool) (isEntry : Point → Prop) (mode : CallMode)
    (source target : State World) (after : State World → State World → Prop) : Prop where
  enter : ∀ process point args a b, isEntry point →
    FullMachine.enterCall {source with process} point args mode = .next [] a →
    StateAgreement layout (maskAt point) (savedMasks mode mask masks) a b → after a b
  write : ∀ process dst value, inlineReturnSlot mode = some dst →
    let a : State World := {source with process}
    let b : State World := {target with process}
    StateAgreement layout mask masks (a.advance.withRegs (a.frame.regs.write dst value))
      (b.advance.withRegs (b.frame.regs.write dst value)) →
    after (a.advance.withRegs (a.frame.regs.write dst value))
      (b.advance.withRegs (b.frame.regs.write dst value))
  returnValues : ∀ process values a b trace, mode = .tail →
    FullMachine.returnValues {source with process} values = .next trace a →
    StateAgreement layout (masks.head?.getD mask) masks.tail a b → after a b

private theorem StateAgreement.enterMatched {layout : PcLayout} {mask : Nat → Bool}
    {masks : List (Nat → Bool)} {maskAt : Point → Nat → Bool} {isEntry : Point → Prop}
    {mode : CallMode} {source target : State World} {after : State World → State World → Prop}
    (same : StateAgreement layout mask masks source target)
    (adjacent : layout source.currentModule (source.frame.point.pc + 1) = target.frame.point.pc + 1)
    (post : CallPost layout mask masks maskAt isEntry mode source target after)
    (process : Process World) (point : Point) (args : List FullVal) (entry : isEntry point) :
    MatchedMachineResult after
      (FullMachine.enterCall ({source with process} : State World) point args mode)
      (FullMachine.enterCall ({target with process} : State World) (layout.point point) args mode) := by
  have paired := (same.withProcess process).enterCall (calleeMask := maskAt point) adjacent point args mode
  refine paired.map ?_ ?_
  · intro trace a b executed relation
    have continuing : ∃ entered, FullMachine.enterCall ({source with process} : State World) point args mode = .next [] entered := by
      cases mode <;> exact ⟨_, rfl⟩
    obtain ⟨entered, takes⟩ := continuing
    obtain ⟨_, rfl⟩ := TracedStep.next_deterministic takes executed
    exact post.enter process point args entered b entry takes relation
  · intro trace a b executed _
    cases mode <;> cases executed

local elab "callHelper%" helper:ident : term => do
  let moduleName := `BeamcProofs.Spec.FullMachine
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))

private abbrev returnCall := callHelper% returnCall

private theorem StateAgreement.returnInline {layout : PcLayout} {mask : Nat → Bool}
    {masks : List (Nat → Bool)} {maskAt : Point → Nat → Bool} {isEntry : Point → Prop}
    {mode : CallMode} {source target : State World} {after : State World → State World → Prop}
    (same : StateAgreement layout mask masks source target)
    (adjacent : layout source.currentModule (source.frame.point.pc + 1) = target.frame.point.pc + 1)
    (post : CallPost layout mask masks maskAt isEntry mode source target after)
    (process : Process World) (value : FullVal) :
    MatchedMachineResult after (returnCall {source with process} mode value)
      (returnCall {target with process} mode value) := by
  have handled := same.withProcess process
  have written (dst : Nat) (slot : inlineReturnSlot mode = some dst) :=
    post.write process dst value slot ((handled.advance adjacent).withRegs (handled.frame.registers.write dst value))
  cases mode with
  | tail =>
    have returned := handled.returnValues [value]
    refine returned.map (fun taken linked => post.returnValues process [value] _ _ _ rfl taken linked) ?_
    intro trace a b blocked _
    cases saved : source.stack with
    | nil => simp [FullMachine.returnValues, saved] at blocked
    | cons caller rest =>
      simp only [FullMachine.returnValues, saved] at blocked
      split at blocked <;> cases blocked
  | keep dst => exact .next (written dst rfl)
  | keepMany destinations =>
    cases destinations with
    | nil => exact .stuck
    | cons dst rest =>
      cases rest with
      | nil => exact .next (written dst rfl)
      | cons _ _ => exact .stuck

structure MatchedCallContext (layout : PcLayout) (mask : Nat → Bool) (masks : List (Nat → Bool))
    (maskAt : Point → Nat → Bool) (isEntry : Point → Prop) (mode : CallMode)
    (source target : State World) (after : State World → State World → Prop) : Prop where
  related : StateAgreement layout mask masks source target
  adjacent : layout source.currentModule (source.frame.point.pc + 1) = target.frame.point.pc + 1
  oldHandlers : source.frame.handlers = []
  newHandlers : target.frame.handlers = []
  oldSaved : ∀ continuation ∈ source.stack, continuation.frame.handlers = []
  newSaved : ∀ continuation ∈ target.stack, continuation.frame.handlers = []
  post : CallPost layout mask masks maskAt isEntry mode source target after

variable {layout : PcLayout} {mask : Nat → Bool} {masks : List (Nat → Bool)}
  {maskAt : Point → Nat → Bool} {isEntry : Point → Prop}
  {mode : CallMode} {source target : State World} {after : State World → State World → Prop}

private theorem MatchedCallContext.raises
    (ctx : MatchedCallContext layout mask masks maskAt isEntry mode source target after)
    (process : Process World) (exception : Exception) :
    MatchedMachineResult after ({source with process}.raise exception)
      ({target with process}.raise exception) := by
  unfold State.raise
  rw [unwind_empty_handlers process exception ctx.oldHandlers ctx.oldSaved,
    unwind_empty_handlers process exception ctx.newHandlers ctx.newSaved]
  exact .done _ _

private theorem MatchedCallContext.invoke
    (ctx : MatchedCallContext layout mask masks maskAt isEntry mode source target after)
    (runtime : Runtime World) (exports : Exports) (process : Process World)
    (modAtom funAtom : Nat) (args : List FullVal)
    (entries : ∀ m n arity pc, exports m n arity = .function pc → isEntry ⟨m, pc⟩) :
    MatchedMachineResult after (invokeExport runtime exports {source with process} modAtom funAtom args mode)
      (invokeExport runtime (layout.exports exports) {target with process} modAtom funAtom args mode) := by
  cases exported : exports modAtom funAtom args.length with
  | function pc =>
    simp only [invokeExport, PcLayout.exports, exported]
    exact ctx.related.enterMatched ctx.adjacent ctx.post process ⟨modAtom, pc⟩ args
      (entries _ _ _ _ exported)
  | builtin =>
    simp only [invokeExport, PcLayout.exports, exported, State.currentModule]
    have moduleAt : target.frame.point.modAtom = source.frame.point.modAtom := ctx.related.moduleAtom
    rw [moduleAt]
    cases actual : runtime.callBif process source.frame.point.modAtom modAtom funAtom args with
    | mk outcome rest =>
      cases rest with
      | mk next event =>
        cases outcome with
        | returned value =>
          exact (ctx.related.returnInline ctx.adjacent ctx.post next value).prepend [event]
        | raised exception => exact (ctx.raises next exception).prepend [event]
  | undefined =>
    simp only [invokeExport, PcLayout.exports, exported]
    exact ctx.raises process _

private theorem StateAgreement.chargedProcess
    (related : StateAgreement layout mask masks source target) (runtime : Runtime World) (cost : Nat) :
    (target.charge runtime cost).2.process = (source.charge runtime cost).2.process :=
  (related.charge runtime cost).2.process

theorem MatchedCallContext.localCall
    (ctx : MatchedCallContext layout mask masks maskAt isEntry mode source target after)
    (runtime : Runtime World) (pc : Nat) (args : List FullVal)
    (callee : isEntry ⟨source.currentModule, pc⟩) :
    MatchedMachineResult after (callLocal runtime source pc args mode)
      (callLocal runtime target (layout source.currentModule pc) args mode) := by
  unfold callLocal
  change MatchedMachineResult after
    ((FullMachine.enterCall {source with process := (source.charge runtime 1).2.process}
      ⟨source.currentModule, pc⟩ args mode).prepend (source.charge runtime 1).1)
    ((FullMachine.enterCall {target with process := (target.charge runtime 1).2.process}
      ⟨target.currentModule, layout source.currentModule pc⟩ args mode).prepend (target.charge runtime 1).1)
  rw [(ctx.related.charge runtime 1).1, ctx.related.chargedProcess runtime 1, ctx.related.moduleAtom]
  exact (ctx.related.enterMatched ctx.adjacent ctx.post _ _ _ callee).prepend _

theorem MatchedCallContext.externalCall
    (ctx : MatchedCallContext layout mask masks maskAt isEntry mode source target after)
    (runtime : Runtime World) (exports : Exports) (m n : Nat) (args : List FullVal)
    (entries : ∀ m n arity pc, exports m n arity = .function pc → isEntry ⟨m, pc⟩) :
    MatchedMachineResult after (callExt runtime exports source m n args mode)
      (callExt runtime (layout.exports exports) target m n args mode) := by
  unfold callExt
  change MatchedMachineResult after
    ((invokeExport runtime exports {source with process := (source.charge runtime 1).2.process}
      m n args mode).prepend (source.charge runtime 1).1)
    ((invokeExport runtime (layout.exports exports)
      {target with process := (target.charge runtime 1).2.process}
      m n args mode).prepend (target.charge runtime 1).1)
  rw [(ctx.related.charge runtime 1).1, ctx.related.chargedProcess runtime 1]
  exact (ctx.invoke runtime exports _ m n args entries).prepend _

theorem MatchedCallContext.applyCall
    (ctx : MatchedCallContext layout mask masks maskAt isEntry mode source target after)
    (runtime : Runtime World) (exports : Exports) (modVal funVal : FullVal) (args : List FullVal)
    (entries : ∀ m n arity pc, exports m n arity = .function pc → isEntry ⟨m, pc⟩) :
    MatchedMachineResult after (FullMachine.apply runtime exports source modVal funVal args mode)
      (FullMachine.apply runtime (layout.exports exports) target modVal funVal args mode) := by
  let process := (source.charge runtime 1).2.process
  have chargeTrace := (ctx.related.charge runtime 1).1
  have left : (source.charge runtime 1).2 = {source with process} := rfl
  have right : (target.charge runtime 1).2 = {target with process} := by
    change (target.charge runtime 1).2 =
      {target with process := (source.charge runtime 1).2.process}
    rw [← ctx.related.chargedProcess runtime 1]
    rfl
  simp only [FullMachine.apply, chargeTrace, left, right]
  apply MatchedMachineResult.prepend
  cases modVal <;> try exact ctx.raises process _
  case atom m =>
    cases funVal <;> try exact ctx.raises process _
    case atom n => exact (ctx.invoke runtime exports process m n args entries).prepend _

theorem MatchedCallContext.closureCall
    (ctx : MatchedCallContext layout mask masks maskAt isEntry mode source target after)
    (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (funVal : FullVal) (args : List FullVal)
    (entries : ∀ m n arity pc, exports m n arity = .function pc → isEntry ⟨m, pc⟩)
    (closures : ∀ m id handle, funs m id = some handle → isEntry ⟨m, handle.pc⟩) :
    MatchedMachineResult after (FullMachine.callFun runtime exports funs source funVal args mode)
      (FullMachine.callFun runtime (layout.exports exports) (layout.closures funs) target funVal args mode) := by
  let process := (source.charge runtime 1).2.process
  have chargeTrace := (ctx.related.charge runtime 1).1
  have left : (source.charge runtime 1).2 = {source with process} := rfl
  have right : (target.charge runtime 1).2 = {target with process} := by
    change (target.charge runtime 1).2 =
      {target with process := (source.charge runtime 1).2.process}
    rw [← ctx.related.chargedProcess runtime 1]
    rfl
  simp only [FullMachine.callFun, chargeTrace, left, right]
  apply MatchedMachineResult.prepend
  cases funVal <;> try exact ctx.raises process _
  case fn handle captures =>
    apply MatchedMachineResult.prepend
    cases handle with
    | legacy _ => exact .stuck
    | exported modAtom funAtom arity =>
      by_cases arityFits : args.length = arity
      · simp only [ite_eq_left arityFits]
        exact ctx.invoke runtime exports process modAtom funAtom args entries
      · simp only [ite_eq_right arityFits]
        exact ctx.raises process _
    | «local» modAtom id arity =>
      by_cases count : args.length = arity
      · simp only [count, ne_eq, not_true_eq_false, ite_false]
        cases found : funs modAtom id with
        | none =>
          simp only [PcLayout.closures, found, Option.map_none]
          exact .stuck
        | some entry =>
          simp only [PcLayout.closures, found, Option.map_some]
          by_cases signature : entry.signature = ⟨arity, captures.length⟩
          · simp only [ite_eq_left signature]
            exact ctx.related.enterMatched ctx.adjacent ctx.post process ⟨modAtom, entry.pc⟩
              (args ++ captures) (closures modAtom id entry found)
          · simp only [ite_eq_right signature]
            exact .stuck
      · simp only [count, ne_eq, not_false_eq_true, ite_true]
        exact ctx.raises process _

end BeamcProofs.Opt.FullPassSound.Gvn
