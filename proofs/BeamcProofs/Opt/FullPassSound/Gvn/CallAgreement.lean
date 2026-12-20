import BeamcProofs.Opt.FullPassSound.Gvn.StepAgreement
import BeamcProofs.Opt.FullPassSound.Gvn.DirectOrigins

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Spec FullMachine FullSsa
open Aeneas Aeneas.Std
open BeamcCore.Opt
open Compaction (blockOperands)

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

/-- For continuation-sensitive clients, retain the actual result on both
sides when advancing the relation. -/
theorem StepAgreement.mapBoth {layout : PcLayout} {mask : Nat → Bool} {masks : List (Nat → Bool)}
    {left right : TracedStep (State World)} {post : State World → State World → Prop}
    (matched : StepAgreement layout mask masks left right)
    (next : ∀ {trace a b}, left = .next trace a → right = .next trace b →
      StateAgreement layout mask masks a b → post a b)
    (blocked : ∀ {trace a b}, left = .blocked trace a → right = .blocked trace b →
      StateAgreement layout mask masks a b → post a b) :
    MatchedMachineResult post left right := by
  cases matched
  · exact .stuck
  · exact .done _ _
  · exact .next (next rfl rfl ‹_›)
  · exact .blocked (blocked rfl rfl ‹_›)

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
    FullMachine.enterCall {target with process} (layout.point point) args mode = .next [] b →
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
    FullMachine.returnValues {target with process} values = .next trace b →
    StateAgreement layout (masks.head?.getD mask) masks.tail a b → after a b

private theorem StateAgreement.enterCallWithMode {layout : PcLayout} {mask calleeMask : Nat → Bool}
    {masks : List (Nat → Bool)} {source target : State World}
    (same : StateAgreement layout mask masks source target) (mode : CallMode)
    (adjacent : mode ≠ .tail → layout source.currentModule (source.frame.point.pc + 1) = target.frame.point.pc + 1)
    (point : Point) (args : List FullVal) :
    StepAgreement layout calleeMask (savedMasks mode mask masks)
      (FullMachine.enterCall source point args mode)
      (FullMachine.enterCall target (layout.point point) args mode) := by
  cases mode with
  | tail => exact .next ⟨⟨rfl, RegistersAgree.refl _ _⟩, same.callers, same.process⟩
  | keep dst => exact same.enterCall (adjacent (by simp)) point args (.keep dst)
  | keepMany dsts => exact same.enterCall (adjacent (by simp)) point args (.keepMany dsts)

private theorem StateAgreement.enterMatched {layout : PcLayout} {mask : Nat → Bool}
    {masks : List (Nat → Bool)} {maskAt : Point → Nat → Bool} {isEntry : Point → Prop}
    {mode : CallMode} {source target : State World} {after : State World → State World → Prop}
    (same : StateAgreement layout mask masks source target)
    (adjacent : mode ≠ .tail → layout source.currentModule (source.frame.point.pc + 1) = target.frame.point.pc + 1)
    (post : CallPost layout mask masks maskAt isEntry mode source target after)
    (process : Process World) (point : Point) (args : List FullVal) (entry : isEntry point) :
    MatchedMachineResult after
      (FullMachine.enterCall ({source with process} : State World) point args mode)
      (FullMachine.enterCall ({target with process} : State World) (layout.point point) args mode) := by
  have paired := (same.withProcess process).enterCallWithMode (calleeMask := maskAt point) mode adjacent point args
  refine paired.mapBoth ?_ ?_
  · intro trace a b executed linked relation
    have continuing : ∃ entered, FullMachine.enterCall ({source with process} : State World) point args mode = .next [] entered := by
      cases mode <;> exact ⟨_, rfl⟩
    obtain ⟨entered, takes⟩ := continuing
    obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic takes executed
    exact post.enter process point args entered b entry takes linked relation
  · intro trace a b executed _ _
    cases mode <;> cases executed

local elab "callHelper%" helper:ident : term => do
  let moduleName := `BeamcProofs.Spec.FullMachine
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))


private theorem StateAgreement.returnInlineWith {layout : PcLayout} {mask : Nat → Bool}
    {masks : List (Nat → Bool)}
    {mode : CallMode} {source target : State World} {after : State World → State World → Prop}
    (same : StateAgreement layout mask masks source target)
    (adjacent : mode ≠ .tail → layout source.currentModule (source.frame.point.pc + 1) = target.frame.point.pc + 1)
    (process : Process World) (value : FullVal)
    (write : ∀ dst, inlineReturnSlot mode = some dst →
      let a : State World := {source with process}
      let b : State World := {target with process}
      StateAgreement layout mask masks (a.advance.withRegs (a.frame.regs.write dst value))
        (b.advance.withRegs (b.frame.regs.write dst value)) →
      after (a.advance.withRegs (a.frame.regs.write dst value)) (b.advance.withRegs (b.frame.regs.write dst value)))
    (tailReturn : ∀ a b trace, mode = .tail →
      FullMachine.returnValues {source with process} [value] = .next trace a →
      FullMachine.returnValues {target with process} [value] = .next trace b →
      StateAgreement layout (masks.head?.getD mask) masks.tail a b → after a b) :
    MatchedMachineResult after (returnCall {source with process} mode value)
      (returnCall {target with process} mode value) := by
  have handled := same.withProcess process
  have written (dst : Nat) (slot : inlineReturnSlot mode = some dst) := by
    have saves : mode ≠ .tail := by
      intro equal
      subst mode
      cases slot
    exact write dst slot
      ((handled.advance (adjacent saves)).withRegs (handled.frame.registers.write dst value))
  cases mode with
  | tail =>
    have returned := handled.returnValues [value]
    refine returned.mapBoth (fun taken follows linked => tailReturn _ _ _ rfl taken follows linked) ?_
    intro trace a b blocked _ _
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

private theorem StateAgreement.returnInline {layout : PcLayout} {mask : Nat → Bool}
    {masks : List (Nat → Bool)} {maskAt : Point → Nat → Bool} {isEntry : Point → Prop}
    {mode : CallMode} {source target : State World} {after : State World → State World → Prop}
    (same : StateAgreement layout mask masks source target)
    (adjacent : mode ≠ .tail → layout source.currentModule (source.frame.point.pc + 1) = target.frame.point.pc + 1)
    (post : CallPost layout mask masks maskAt isEntry mode source target after)
    (process : Process World) (value : FullVal) :
    MatchedMachineResult after (returnCall {source with process} mode value)
      (returnCall {target with process} mode value) :=
  same.returnInlineWith adjacent process value (fun dst => post.write process dst value)
    (post.returnValues process [value])

structure MatchedCallContext (layout : PcLayout) (mask : Nat → Bool) (masks : List (Nat → Bool))
    (maskAt : Point → Nat → Bool) (isEntry : Point → Prop) (mode : CallMode)
    (source target : State World) (after : State World → State World → Prop) : Prop where
  related : StateAgreement layout mask masks source target
  adjacent : mode ≠ .tail → layout source.currentModule (source.frame.point.pc + 1) = target.frame.point.pc + 1
  oldHandlers : source.frame.handlers = []
  newHandlers : target.frame.handlers = []
  oldSaved : ∀ continuation ∈ source.stack, continuation.frame.handlers = [] ∧ continuation.callHandler = none
  newSaved : ∀ continuation ∈ target.stack, continuation.frame.handlers = [] ∧ continuation.callHandler = none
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

private theorem MatchedCallContext.resolved
    (ctx : MatchedCallContext layout mask masks maskAt isEntry mode source target after)
    (runtime : Runtime World) (exports : Exports) (process : Process World)
    (modAtom funAtom : Nat) (args : List FullVal)
    (entries : ∀ m n arity pc, exports m n arity = .function pc → isEntry ⟨m, pc⟩) :
    MatchedMachineResult after (invokeResolved runtime exports {source with process} modAtom funAtom args mode)
      (invokeResolved runtime (layout.exports exports) {target with process} modAtom funAtom args mode) := by
  cases exported : exports modAtom funAtom args.length with
  | function pc =>
    simp only [invokeResolved, PcLayout.exports, exported]
    exact ctx.related.enterMatched ctx.adjacent ctx.post process ⟨modAtom, pc⟩ args
      (entries _ _ _ _ exported)
  | builtin =>
    simp only [invokeResolved, PcLayout.exports, exported, State.currentModule]
    have moduleAt : target.frame.point.modAtom = source.frame.point.modAtom := ctx.related.moduleAtom
    rw [moduleAt]
    cases actual : runtime.callBif process source.frame.point.modAtom modAtom funAtom args with
    | mk outcome rest =>
      cases rest with
      | mk next event =>
        cases outcome with
        | returned value =>
          exact (ctx.related.returnInline ctx.adjacent ctx.post next value).prepend event
        | raised exception => exact (ctx.raises next exception).prepend event
  | undefined =>
    simp only [invokeResolved, PcLayout.exports, exported]
    exact ctx.raises process _

private theorem MatchedCallContext.enterLocal {runtime : Runtime World}
    (ctx : MatchedCallContext layout mask masks maskAt isEntry mode source target after)
    (funs : FunEntries) (process : Process World) (funVal : FullVal) (modAtom id arity : Nat)
    (captures args : List FullVal)
    (closures : ∀ m id handle, funs m id = some handle → isEntry ⟨m, handle.pc⟩) :
    MatchedMachineResult after
      (enterLocalFun runtime funs {source with process} funVal modAtom id arity captures args mode)
      (enterLocalFun runtime (layout.closures funs) {target with process} funVal modAtom id arity captures args mode) := by
  by_cases count : args.length = arity
  · simp only [enterLocalFun, count, ne_eq, not_true_eq_false, ite_false]
    cases found : funs modAtom id with
    | none =>
      simp only [PcLayout.closures, found, Option.map_none]
      exact ctx.raises process _
    | some entry =>
      simp only [PcLayout.closures, found, Option.map_some]
      by_cases signature : entry.signature = ⟨arity, captures.length⟩
      · simp only [ite_eq_left signature]
        exact ctx.related.enterMatched ctx.adjacent ctx.post process ⟨modAtom, entry.pc⟩
          (args ++ captures) (closures modAtom id entry found)
      · simp only [ite_eq_right signature]
        exact ctx.raises process _
  · simp only [enterLocalFun, count, ne_eq, not_false_eq_true, ite_true]
    exact ctx.raises process _

/-- An external call, `erlang:apply/2,3` unwrapping included: both sides unwrap alike (the
unwrap reads only the runtime and the arguments) and charge the same process. -/
private theorem MatchedCallContext.invoke
    (ctx : MatchedCallContext layout mask masks maskAt isEntry mode source target after)
    (runtime : Runtime World) (exports : Exports) (funs : FunEntries) (process : Process World)
    (modAtom funAtom : Nat) (args : List FullVal)
    (entries : ∀ m n arity pc, exports m n arity = .function pc → isEntry ⟨m, pc⟩)
    (closures : ∀ m id handle, funs m id = some handle → isEntry ⟨m, handle.pc⟩) :
    MatchedMachineResult after
      (invokeExport runtime exports funs {source with process} modAtom funAtom args mode)
      (invokeExport runtime (layout.exports exports) (layout.closures funs) {target with process}
        modAtom funAtom args mode) := by
  unfold invokeExport
  split
  · cases unwrapApply runtime modAtom funAtom args with
    | call m f xs evs cost =>
      exact ((ctx.resolved runtime exports (({source with process}.charge runtime cost).2.process)
        m f xs entries).prepend evs).prepend _
    | localFun funVal m id arity captures xs evs cost =>
      exact ((ctx.enterLocal funs (({source with process}.charge runtime cost).2.process)
        funVal m id arity captures xs closures).prepend evs).prepend _
    | raise exc evs cost =>
      exact ((ctx.raises (({source with process}.charge runtime cost).2.process) exc).prepend evs).prepend _
  · exact ctx.resolved runtime exports process modAtom funAtom args entries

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
    (runtime : Runtime World) (exports : Exports) (funs : FunEntries) (m n : Nat) (args : List FullVal)
    (entries : ∀ m n arity pc, exports m n arity = .function pc → isEntry ⟨m, pc⟩)
    (closures : ∀ m id handle, funs m id = some handle → isEntry ⟨m, handle.pc⟩) :
    MatchedMachineResult after (callExt runtime exports funs source m n args mode)
      (callExt runtime (layout.exports exports) (layout.closures funs) target m n args mode) := by
  unfold callExt
  change MatchedMachineResult after
    ((invokeExport runtime exports funs {source with process := (source.charge runtime 1).2.process}
      m n args mode).prepend (source.charge runtime 1).1)
    ((invokeExport runtime (layout.exports exports) (layout.closures funs)
      {target with process := (target.charge runtime 1).2.process}
      m n args mode).prepend (target.charge runtime 1).1)
  rw [(ctx.related.charge runtime 1).1, ctx.related.chargedProcess runtime 1]
  exact (ctx.invoke runtime exports funs _ m n args entries closures).prepend _

/-- Match a static import while giving the continuation proof the actual
export lookup and returned builtin value. Other callers use the ordinary
call postcondition, which need not inspect either of these results. -/
theorem static_import_matches
    {layout : PcLayout} {mask : Nat → Bool} {masks : List (Nat → Bool)}
    {maskAt : Point → Nat → Bool} {isEntry : Point → Prop}
    {mode : CallMode} {source target : State World} {after : State World → State World → Prop}
    (same : StateAgreement layout mask masks source target)
    (adjacent : mode ≠ .tail → layout source.currentModule (source.frame.point.pc + 1) = target.frame.point.pc + 1)
    (sourceHandlers : NoReferenceHandlers source) (targetHandlers : NoReferenceHandlers target)
    (runtime : Runtime World) (exports : Exports) (funs : FunEntries) (m n : Nat) (args : List FullVal)
    (notApply : runtime.isApply m n args.length = false)
    (entries : ∀ pc, exports m n args.length = .function pc → isEntry ⟨m, pc⟩)
    (entered : ∀ pc, exports m n args.length = .function pc →
      CallPost layout mask masks maskAt isEntry mode source target after)
    (write : ∀ process value event, exports m n args.length = .builtin →
      runtime.callBif (source.charge runtime 1).2.process source.currentModule m n args =
        (.returned value, process, event) →
      ∀ dst, inlineReturnSlot mode = some dst →
      let a : State World := {source with process}
      let b : State World := {target with process}
      StateAgreement layout mask masks (a.advance.withRegs (a.frame.regs.write dst value))
        (b.advance.withRegs (b.frame.regs.write dst value)) →
      after (a.advance.withRegs (a.frame.regs.write dst value)) (b.advance.withRegs (b.frame.regs.write dst value)))
    (tailReturn : ∀ process value a b trace, mode = .tail →
      FullMachine.returnValues {source with process} [value] = .next trace a →
      FullMachine.returnValues {target with process} [value] = .next trace b →
      StateAgreement layout (masks.head?.getD mask) masks.tail a b → after a b) :
    MatchedMachineResult after (callExt runtime exports funs source m n args mode)
      (callExt runtime (layout.exports exports) (layout.closures funs) target m n args mode) := by
  let charged := (source.charge runtime 1).2.process
  have raises (process : Process World) (exception : Exception) :
      MatchedMachineResult after ({source with process}.raise exception) ({target with process}.raise exception) := by
    unfold State.raise
    rw [unwind_empty_handlers process exception sourceHandlers.1 sourceHandlers.2,
      unwind_empty_handlers process exception targetHandlers.1 targetHandlers.2]
    exact .done _ _
  unfold callExt
  change MatchedMachineResult after
    ((invokeExport runtime exports funs {source with process := charged} m n args mode).prepend
      (source.charge runtime 1).1)
    ((invokeExport runtime (layout.exports exports) (layout.closures funs)
      {target with process := (target.charge runtime 1).2.process} m n args mode).prepend
      (target.charge runtime 1).1)
  rw [invokeExport_of_not_apply _ _ _ _ _ notApply, invokeExport_of_not_apply _ _ _ _ _ notApply]
  rw [(same.charge runtime 1).1, same.chargedProcess runtime 1]
  apply MatchedMachineResult.prepend
  cases resolved : exports m n args.length with
  | function pc =>
    simp only [invokeResolved, PcLayout.exports, resolved]
    exact same.enterMatched adjacent (entered pc resolved) charged ⟨m, pc⟩ args (entries pc resolved)
  | builtin =>
    simp only [invokeResolved, PcLayout.exports, resolved, State.currentModule]
    have moduleAt : target.frame.point.modAtom = source.frame.point.modAtom := same.moduleAtom
    rw [moduleAt]
    dsimp only [charged] at *
    cases returned : runtime.callBif (source.charge runtime 1).2.process source.frame.point.modAtom m n args with
    | mk outcome response =>
      obtain ⟨process, event⟩ := response
      cases outcome with
      | returned value =>
        exact (same.returnInlineWith adjacent process value
          (write process value event resolved returned) (tailReturn process value)).prepend event
      | raised exception => exact (raises process exception).prepend event
  | undefined =>
    simp only [invokeResolved, PcLayout.exports, resolved]
    exact raises charged _

theorem MatchedCallContext.applyCall
    (ctx : MatchedCallContext layout mask masks maskAt isEntry mode source target after)
    (runtime : Runtime World) (exports : Exports) (funs : FunEntries) (modVal funVal : FullVal)
    (args : List FullVal)
    (entries : ∀ m n arity pc, exports m n arity = .function pc → isEntry ⟨m, pc⟩)
    (closures : ∀ m id handle, funs m id = some handle → isEntry ⟨m, handle.pc⟩) :
    MatchedMachineResult after (FullMachine.apply runtime exports funs source modVal funVal args mode)
      (FullMachine.apply runtime (layout.exports exports) (layout.closures funs) target modVal funVal args mode) := by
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
    case atom n => exact (ctx.invoke runtime exports funs process m n args entries closures).prepend _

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
    | legacy _ => exact ctx.raises process _
    | exported modAtom funAtom arity =>
      by_cases arityFits : args.length = arity
      · simp only [ite_eq_left arityFits]
        exact ctx.invoke runtime exports funs process modAtom funAtom args entries closures
      · simp only [ite_eq_right arityFits]
        exact ctx.raises process _
    | «local» modAtom id arity =>
      by_cases count : args.length = arity
      · simp only [count, ne_eq, not_true_eq_false, ite_false]
        cases found : funs modAtom id with
        | none =>
          simp only [PcLayout.closures, found, Option.map_none]
          exact ctx.raises process _
        | some entry =>
          simp only [PcLayout.closures, found, Option.map_some]
          by_cases signature : entry.signature = ⟨arity, captures.length⟩
          · simp only [ite_eq_left signature]
            exact ctx.related.enterMatched ctx.adjacent ctx.post process ⟨modAtom, entry.pc⟩
              (args ++ captures) (closures modAtom id entry found)
          · simp only [ite_eq_right signature]
            exact ctx.raises process _
      · simp only [count, ne_eq, not_false_eq_true, ite_true]
        exact ctx.raises process _

def controlCallMode : Term → Option CallMode
  | .callDirect _ _ mode | .callWorker _ _ _ mode | .callImport _ _ _ mode
  | .callClosure _ _ mode | .callApply _ _ _ mode => some mode
  | _ => none

theorem call_mode_nonlocal {term : Term} {mode : CallMode}
    (called : controlCallMode term = some mode) : ssaLocalBlock (.control term) = false := by
  cases term <;> first | rfl | cases called

def callDestinations : CallMode → Option (List Nat)
  | .tail => none
  | .keep dst => some [dst]
  | .keepMany dsts => some dsts

theorem call_continuation {term : Term} {mode : CallMode} {dsts : List Nat}
    (modeAt : controlCallMode term = some mode) (destinations : callDestinations mode = some dsts)
    (pc : Nat) :
    (pc + 1, dsts) ∈ controlSuccessors pc [] term := by
  cases term
  all_goals try contradiction
  all_goals
    have equality := Option.some.inj modeAt
    cases equality
    cases mode
    all_goals try contradiction
    all_goals
      have equality := Option.some.inj destinations
      cases equality
      exact List.mem_cons_self

theorem inline_call_destination {mode : CallMode} {dst : Nat}
    (written : inlineReturnSlot mode = some dst) :
    callDestinations mode = some [dst] := by
  cases mode with
  | tail => cases written
  | keep index =>
    cases written
    rfl
  | keepMany indices =>
    cases indices with
    | nil => cases written
    | cons index rest =>
      cases rest with
      | nil => cases written; rfl
      | cons _ _ => cases written

open Lean Elab Tactic in
local elab "lowerRewrite" : tactic => do
  let moduleName := `BeamcProofs.Opt.FullPassSound.Layout
  let ns := `BeamcProofs.Opt.FullPassSound
  let control := mkIdent (Lean.mkPrivateNameCore moduleName (ns.append `rewriteControl))
  let edge := mkIdent (Lean.mkPrivateNameCore moduleName (ns.append `rewriteEdge))
  evalTactic (← `(tactic| simp only [rewriteBlock, exec, $control:ident, $edge:ident]))

/-- Cross-activation instructions are paired using the actual linker
tables and the continuation postconditions supplied by the caller. -/
theorem reference_nonlocal_matches {core : ssa.SsaProgram} {program relocated : Program}
    {layout : PcLayout} {mask : Nat → Bool} {masks : List (Nat → Bool)}
    {maskAt : Point → Nat → Bool} {post : State World → State World → Prop}
    {before compared : State World} (runtime : Runtime World) {term : Term}
    (sourceShape : ReferenceBlock (.control term)) (nonlocal : ssaLocalBlock (.control term) = false)
    (direct : DirectEntry core before.currentModule (.control term))
    (context : ∀ mode, controlCallMode term = some mode →
      MatchedCallContext layout mask masks maskAt (ReferenceEntry core) mode before compared post)
    (exports : relocated.exports = layout.exports program.exports)
    (closures : relocated.funs = layout.closures program.funs)
    (entries : ∀ m n arity pc, program.exports m n arity = .function pc → ReferenceEntry core ⟨m, pc⟩)
    (closureEntries : ∀ m id handle, program.funs m id = some handle → ReferenceEntry core ⟨m, handle.pc⟩)
    (matchReturn : ∀ values, MatchedMachineResult post
      (FullMachine.returnValues before values) (FullMachine.returnValues compared values))
    (rewrite : Operand → Operand)
    (reads : ∀ arg ∈ blockOperands (.control term), (rewrite arg).read compared.frame.regs = arg.read before.frame.regs) :
    MatchedMachineResult post (exec runtime program before (.control term))
      (exec runtime relocated compared (rewriteBlock (layout before.currentModule) rewrite (.control term))) := by
  cases term
  case callDirect pc args mode =>
    lowerRewrite
    simp only [execTerm, mapM_read_agreement args reads]
    split
    · exact (context _ rfl).localCall runtime pc _ direct
    · exact .stuck
  case callWorker pc reps args mode =>
    lowerRewrite
    simp only [execTerm, mapM_read_agreement args reads]
    split
    · split
      · exact (context _ rfl).localCall runtime pc _ direct
      · exact .stuck
    · exact .stuck
  case callImport m n args mode =>
    lowerRewrite
    simp only [execTerm, mapM_read_agreement args reads, exports, closures]
    split
    · exact (context _ rfl).externalCall runtime program.exports program.funs m n _ entries closureEntries
    · exact .stuck
  case callClosure funArg args mode =>
    have fn := reads funArg (by simp [blockOperands, controlOperands])
    have arguments : ∀ a ∈ args, (rewrite a).read compared.frame.regs = a.read before.frame.regs :=
      fun a found => reads a (by simp [blockOperands, controlOperands, found])
    lowerRewrite
    simp only [execTerm, fn, mapM_read_agreement args arguments, exports, closures]
    split
    · exact (context _ rfl).closureCall runtime program.exports program.funs _ _ entries closureEntries
    · exact .stuck
  case callApply m n args mode =>
    have modName := reads m (by simp [blockOperands, controlOperands])
    have funName := reads n (by simp [blockOperands, controlOperands])
    have arguments : ∀ a ∈ args, (rewrite a).read compared.frame.regs = a.read before.frame.regs :=
      fun a found => reads a (by simp [blockOperands, controlOperands, found])
    lowerRewrite
    simp only [execTerm, modName, funName, mapM_read_agreement args arguments, exports, closures]
    split
    · exact (context _ rfl).applyCall runtime program.exports program.funs _ _ _ entries closureEntries
    · exact .stuck
  case ret value =>
    have equal := reads value (by simp [blockOperands, controlOperands])
    lowerRewrite
    simp only [execTerm, equal]
    split
    · exact matchReturn [_]
    · exact .stuck
  case retMany values =>
    lowerRewrite
    simp only [execTerm, mapM_read_agreement values reads]
    split
    · exact matchReturn _
    · exact .stuck
  all_goals first | exact False.elim sourceShape | cases nonlocal

end BeamcProofs.Opt.FullPassSound.Gvn
