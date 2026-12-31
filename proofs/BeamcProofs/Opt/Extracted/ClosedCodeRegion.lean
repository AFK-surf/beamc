import BeamcProofs.Opt.Extracted.ForwardRewrite
import BeamcProofs.Opt.Extracted.ClosedCodeCalls
import BeamcProofs.Spec.FullSsaExtTargets

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted

open Spec FullMachine FullSsa FullPassSound
open ClosedCodeRegion

private def pointAt (point : Point) (pc : Nat) : Point := { point with pc }

/-- A constant restricts a dynamic lookup to its literal value. Register
operands can supply any value, so their lookups must be checked uniformly. -/
def OperandMayRead (operand : Operand) (value : FullVal) : Prop :=
  match operand with
  | .param _ => True
  | .constant literal => literal = value

private theorem OperandMayRead.of_read {operand : Operand} {value : FullVal} {regs : RegFile}
    (read : operand.read regs = some value) : OperandMayRead operand value := by
  cases operand with
  | param => trivial
  | constant => exact Option.some.inj read

/-- `erlang:apply/2,3` by name over an atom table (`Runtime.isApply` over `runtime.atomNames`). -/
def applyName (table : List String) (modAtom funAtom arity : Nat) : Bool :=
  table[modAtom]? == some "erlang" && table[funAtom]? == some "apply" && (arity == 2 || arity == 3)

theorem isApply_eq_applyName {World : Type} (runtime : Runtime World) (modAtom funAtom arity : Nat) :
    runtime.isApply modAtom funAtom arity = applyName runtime.atomNames modAtom funAtom arity := rfl

/-- The lookups a call of `M:F/N` can make: the export entry itself and, when `M:F/N` is
`erlang:apply/2,3` by the program's atom table, every lookup its unwrapping may reach. -/
def CallLookup (inside : Point → Prop) (source target : Program) (modAtom funAtom arity : Nat) : Prop :=
  ExportLookup inside source.exports target.exports modAtom funAtom arity ∧
    (applyName source.atomTable modAtom funAtom arity = true →
      WholeLookup inside source.exports target.exports source.funs target.funs)

/-- The conditions of a call that a protected row runs. -/
def ClosedCallTerm (inside : Point → Prop) (source target : Program) (point : Point) : Term → Prop
  | .callDirect pc _ mode | .callWorker pc _ _ mode =>
    inside (pointAt point pc) ∧ ReturnAddressInside inside point mode
  | .callImport m n args mode =>
    ReturnAddressInside inside point mode ∧ CallLookup inside source target m n args.length
  | .callApply modOperand funOperand args mode =>
    ReturnAddressInside inside point mode ∧
      ∀ m n, OperandMayRead modOperand (.atom m) → OperandMayRead funOperand (.atom n) →
        CallLookup inside source target m n args.length
  | .callClosure operand args mode =>
    ReturnAddressInside inside point mode ∧
      (∀ m index captures, OperandMayRead operand (.fn (.local m index args.length) captures) →
        LocalLookup inside source.funs target.funs m index args.length captures.length) ∧
      (∀ m n captures, OperandMayRead operand (.fn (.exported m n args.length) captures) →
        CallLookup inside source target m n args.length)
  | _ => False

/-- Check the instruction's explicit targets and fallthrough statically.
Only table lookups that the instruction can use must agree. Returns and
exceptions use the addresses tracked in the frames. -/
def ClosedInstruction (inside : Point → Prop) (source target : Program) (point : Point) : Block → Prop
  | .prim body =>
    inside (pointAt point (point.pc + 1)) ∧ ∀ pc, body.failBlock = some pc → inside (pointAt point pc)
  | .control (.branch pc) => inside (pointAt point pc)
  | .control (.condBr _ yes no) => inside (pointAt point yes.target) ∧ inside (pointAt point no.target)
  | .control (.reenterLocal pc _) => inside (pointAt point pc)
  | .control (.callDirect pc _ mode) | .control (.callWorker pc _ _ mode) =>
    inside (pointAt point pc) ∧ ReturnAddressInside inside point mode
  | .control (.callImport m n args mode) =>
    ReturnAddressInside inside point mode ∧ CallLookup inside source target m n args.length
  | .control (.callApply modOperand funOperand args mode) =>
    ReturnAddressInside inside point mode ∧
      ∀ m n, OperandMayRead modOperand (.atom m) → OperandMayRead funOperand (.atom n) →
        CallLookup inside source target m n args.length
  | .control (.callClosure operand args mode) =>
    ReturnAddressInside inside point mode ∧
      (∀ m index captures, OperandMayRead operand (.fn (.local m index args.length) captures) →
        LocalLookup inside source.funs target.funs m index args.length captures.length) ∧
      (∀ m n captures, OperandMayRead operand (.fn (.exported m n args.length) captures) →
        CallLookup inside source target m n args.length)
  | .control (.recvWait resume _) | .control (.recvWaitForever resume) =>
    inside (pointAt point resume) ∧ inside (pointAt point (point.pc + 1))
  | .control (.installHandler _ target _) =>
    inside (pointAt point (point.pc + 1)) ∧ inside (pointAt point target)
  | .control (.removeTry _) | .control (.landingPad _) | .control (.finishCatch _)
  | .control (.checkReductions _) => inside (pointAt point (point.pc + 1))
  | .control (.raiseTryClause _) | .control (.throwException ..)
  | .control (.ret ..) | .control (.retMany ..) => True
  | .ext (.primitive _ _ _ failure) =>
    inside (pointAt point (point.pc + 1)) ∧ ∀ pc, failure = some pc → inside (pointAt point pc)
  | .ext (.landing ..) | .ext (.recvPeek ..) => inside (pointAt point (point.pc + 1))
  | .ext (.caughtPrimitive _ _ _ handler) =>
    inside (pointAt point (point.pc + 1)) ∧ inside (pointAt point handler.pc)
  | .ext (.caughtCall call handler) =>
    inside (pointAt point (point.pc + 1)) ∧ inside (pointAt point handler.pc) ∧
      ClosedCallTerm inside source target point call
  | .ext (.select _ _ cases fallback) =>
    inside (pointAt point fallback.target) ∧ ∀ entry ∈ cases, inside (pointAt point entry.2.target)
  | .ext (.recvWait _ timedOut resume) =>
    inside (pointAt point (point.pc + 1)) ∧ inside (pointAt point timedOut) ∧
      inside (pointAt point resume.target)
  | .ext (.recvWaitForever resume) =>
    inside (pointAt point (point.pc + 1)) ∧ inside (pointAt point resume.target)
  | .ext (.nifStart ..) => inside (pointAt point (point.pc + 1))

theorem ClosedCallTerm.control {inside : Point → Prop} {source target : Program} {point : Point}
    {call : Term} (closed : ClosedCallTerm inside source target point call) :
    ClosedInstruction inside source target point (.control call) := by
  cases call <;> first | exact closed | exact closed.elim

/-- Retained rows agree at their linked addresses. Code outside the region
may be rewritten or removed. -/
structure ClosedCodeRegion (source target : Program) where
  inside : Point → Prop
  agree : ∀ point, inside point → (source.blocks point.modAtom)[point.pc]? =
    (target.blocks point.modAtom)[point.pc]?
  closed : ∀ point, inside point → ∀ row,
    (source.blocks point.modAtom)[point.pc]? = some row → ClosedInstruction inside source target point row

def ClosedCodeRegion.Starts {World : Type} {source target : Program}
    (region : ClosedCodeRegion source target) (state : State World) : Prop :=
  StateInside region.inside state

theorem ClosedCodeRegion.starts_initial {World : Type} {source target : Program}
    (region : ClosedCodeRegion source target) {point : Point} (inside : region.inside point)
    (process : Process World) (args : List FullVal) :
    region.Starts (State.initial point process args) :=
  ⟨⟨inside, by simp [State.initial]⟩, by simp [State.initial], by simp [State.initial]⟩

private theorem edge_stays {World : Type} {runtime : Runtime World} {inside : Point → Prop}
    {s : State World} {edge : Edge} (insideTarget : inside (pointAt s.frame.point edge.target))
    (started : StateInside inside s) :
    Stays inside (execEdge runtime s edge) := by
  unfold execEdge
  split
  · trivial
  · refine StateInside.jump (runtime := runtime) ?_ insideTarget
    exact ⟨⟨started.frame.point, started.frame.handlers⟩, started.callers, started.edges⟩

private theorem prim_stays {World : Type} {runtime : Runtime World} {inside : Point → Prop}
    {s : State World} {body : PrimBlock} {source target : Program}
    (closed : ClosedInstruction inside source target s.frame.point (.prim body))
    (started : StateInside inside s) :
    Stays inside (execPrim runtime s body) := by
  unfold execPrim
  split
  · trivial
  · split
    · trivial
    · dsimp only
      split
      · exact ⟨⟨closed.1, started.frame.handlers⟩, started.callers, started.edges⟩
      · trivial
    · apply Stays.prepend
      split
      · rename_i pc failed
        refine StateInside.jump (runtime := runtime) ?_ (closed.2 pc failed)
        exact ⟨started.frame, started.callers, started.edges⟩
      · refine StateInside.raise ?_ _
        exact ⟨started.frame, started.callers, started.edges⟩

private theorem argument_count {regs : RegFile} {args : List Operand} {values : List FullVal}
    (read : args.mapM (Operand.read regs) = some values) : values.length = args.length := by
  induction args generalizing values with
  | nil =>
    cases Option.some.inj read
    rfl
  | cons operand rest ih =>
    cases first : operand.read regs with
    | none => simp [List.mapM_cons, first] at read
    | some value =>
      cases later : rest.mapM (Operand.read regs) with
      | none => simp [List.mapM_cons, first, later] at read
      | some suffix =>
        simp only [List.mapM_cons, first, later, Option.pure_def] at read
        cases Option.some.inj read
        simp [ih later]

private theorem control_checked {World : Type} {runtime : Runtime World} {source target : Program}
    {inside : Point → Prop} {s : State World} {term : Term}
    (atoms : runtime.atomNames = source.atomTable)
    (closed : ClosedInstruction inside source target s.frame.point (.control term))
    (started : StateInside inside s) :
    execTerm runtime source s term = execTerm runtime target s term ∧
      Stays inside (execTerm runtime source s term) := by
  cases term with
  | branch pc => exact ⟨rfl, started.jump runtime closed⟩
  | condBr condition yes no =>
    refine ⟨rfl, ?_⟩
    simp only [execTerm]
    split
    · rename_i value _
      cases value
      · exact edge_stays closed.2 started
      · exact edge_stays closed.1 started
    · trivial
  | reenterLocal pc args =>
    refine ⟨rfl, ?_⟩
    simp only [execTerm]
    split
    · trivial
    · exact ⟨⟨closed, by simp⟩, started.callers, started.edges⟩
  | callDirect pc args mode =>
    refine ⟨rfl, ?_⟩
    simp only [execTerm]
    split
    · exact started.callLocal runtime closed.1 _ mode closed.2
    · trivial
  | callWorker pc params args mode =>
    refine ⟨rfl, ?_⟩
    simp only [execTerm]
    split
    · split
      · exact started.callLocal runtime closed.1 _ mode closed.2
      · trivial
    · trivial
  | callImport m n args mode =>
    cases read : args.mapM (Operand.read s.frame.regs) with
    | none => simp [execTerm, read, Stays]
    | some values =>
      simp only [execTerm, read]
      have count := argument_count read
      have look : CallLookup inside source target m n values.length := by rw [count]; exact closed.2
      exact started.callExt look.1 (fun h => look.2 (by rwa [isApply_eq_applyName, atoms] at h)) closed.1
  | callApply modOperand funOperand args mode =>
    cases readMod : modOperand.read s.frame.regs with
    | none => simp [execTerm, readMod, Stays]
    | some modVal =>
      cases readFun : funOperand.read s.frame.regs with
      | none => simp [execTerm, readMod, readFun, Stays]
      | some funVal =>
        cases readArgs : args.mapM (Operand.read s.frame.regs) with
        | none => simp [execTerm, readMod, readFun, readArgs, Stays]
        | some values =>
          simp only [execTerm, readMod, readFun, readArgs]
          have count := argument_count readArgs
          have look : ∀ m n, modVal = .atom m → funVal = .atom n →
              CallLookup inside source target m n values.length := by
            intro m n modIs funIs
            rw [count]
            exact closed.2 m n (modIs ▸ OperandMayRead.of_read readMod) (funIs ▸ OperandMayRead.of_read readFun)
          refine started.apply ?_ ?_ closed.1
          · intro m n modIs funIs
            exact (look m n modIs funIs).1
          · intro m n modIs funIs h
            exact (look m n modIs funIs).2 (by rwa [isApply_eq_applyName, atoms] at h)
  | callClosure operand args mode =>
    cases readFun : operand.read s.frame.regs with
    | none => simp [execTerm, readFun, Stays]
    | some funVal =>
      cases readArgs : args.mapM (Operand.read s.frame.regs) with
      | none => simp [execTerm, readFun, readArgs, Stays]
      | some values =>
        simp only [execTerm, readFun, readArgs]
        have count := argument_count readArgs
        refine started.callFun ?_ ?_ ?_ closed.1
        · intro m index captures isLocal
          rw [count]
          have reads := OperandMayRead.of_read readFun
          rw [isLocal, count] at reads
          exact closed.2.1 m index captures reads
        · intro m n captures isExported
          rw [count]
          have reads := OperandMayRead.of_read readFun
          rw [isExported, count] at reads
          exact (closed.2.2 m n captures reads).1
        · intro m n captures isExported h
          have reads := OperandMayRead.of_read readFun
          rw [isExported, count] at reads
          rw [count] at h
          exact (closed.2.2 m n captures reads).2 (by rwa [isApply_eq_applyName, atoms] at h)
  | recvWait resume timeout =>
    refine ⟨rfl, ?_⟩
    simp only [execTerm]
    split
    · exact started.waitTimeout runtime resume _ closed.1 closed.2
    · trivial
  | recvWaitForever resume =>
    refine ⟨rfl, ?_⟩
    simp only [execTerm]
    exact started.waitTimeout runtime resume _ closed.1 closed.2
  | installHandler slot pc kind => exact ⟨rfl, started.pushHandler slot pc kind closed.1 closed.2⟩
  | removeTry slot => exact ⟨rfl, started.tryEnd slot closed⟩
  | landingPad slot => exact ⟨rfl, started.tryCase slot closed⟩
  | finishCatch slot => exact ⟨rfl, started.catchEnd runtime slot closed⟩
  | raiseTryClause =>
    refine ⟨rfl, ?_⟩
    simp only [execTerm]
    split
    · exact started.raise _
    · trivial
  | checkReductions cost => exact ⟨rfl, ⟨⟨closed, started.frame.handlers⟩, started.callers, started.edges⟩⟩
  | throwException =>
    refine ⟨rfl, ?_⟩
    simp only [execTerm]
    split
    · exact started.raise _
    · trivial
  | ret =>
    refine ⟨rfl, ?_⟩
    simp only [execTerm]
    split
    · exact started.returnValues _
    · trivial
  | retMany =>
    refine ⟨rfl, ?_⟩
    simp only [execTerm]
    split
    · exact started.returnValues _
    · trivial

private theorem extPrimitive_stays {World : Type} {runtime : Runtime World} {inside : Point → Prop}
    {s : State World} {op : ExtPrim} {args : List Operand} {writes : List Nat}
    {fail : State World → Exception → TracedStep (State World)}
    (next : inside (pointAt s.frame.point (s.frame.point.pc + 1)))
    (failed : ∀ process exc, Stays inside (fail { s with process } exc))
    (started : StateInside inside s) :
    Stays inside (execExtPrimitive runtime s op args writes fail) := by
  unfold execExtPrimitive
  split
  · trivial
  · split
    · trivial
    · split
      · trivial
      · exact ⟨⟨next, started.frame.handlers⟩, started.callers, started.edges⟩
    · exact Stays.prepend (failed _ _) _

private theorem wait_stays {World : Type} {runtime : Runtime World} {inside : Point → Prop}
    {s : State World} {value : FullVal} {timedOut : Option Nat} {resume : Edge}
    (next : inside (pointAt s.frame.point (s.frame.point.pc + 1)))
    (expired : ∀ pc, timedOut = some pc → inside (pointAt s.frame.point pc))
    (resumed : inside (pointAt s.frame.point resume.target))
    (started : StateInside inside s) :
    Stays inside (execWait runtime s value timedOut resume) := by
  have waited := started.waitTimeout runtime s.advance.frame.point.pc value next next
  unfold execWait
  revert waited
  cases result : waitTimeout runtime s s.advance.frame.point.pc value with
  | next trace mid =>
    intro midInside
    simp only
    split
    · exact midInside
    · rename_i present
      have valid : (timeoutValue runtime value).isSome := by
        cases h : timeoutValue runtime value <;> simp_all
      obtain ⟨module, -, -⟩ := waitTimeout_frame valid result
      split
      · cases timedOut with
        | none => exact midInside
        | some pc =>
          refine ⟨⟨?_, midInside.frame.handlers⟩, midInside.callers, midInside.edges⟩
          have target := expired pc rfl
          simp only [State.atPc, pointAt] at target ⊢
          rw [module]
          exact target
      · apply Stays.prepend
        have edgeTarget : inside (pointAt mid.frame.point resume.target) := by
          simp only [pointAt] at resumed ⊢
          rw [module]
          exact resumed
        exact edge_stays edgeTarget midInside
  | _ => intro waited; exact waited

private theorem caughtCall_stays {World : Type} {s : State World} {inside : Point → Prop}
    {handler : Handler} (landing : inside ⟨s.frame.point.modAtom, handler.target⟩)
    (started : StateInside inside s) (result : TracedStep (State World)) (stays : Stays inside result)
    (modules : ∀ events next, result = .next events next →
      ∀ saved ∈ next.stack, saved.frame.point.modAtom = s.frame.point.modAtom) :
    Stays inside (finishCaughtCall s handler result) := by
  cases result with
  | next events next =>
    refine ⟨⟨stays.frame.point, by simp⟩, ?_, ?_⟩
    · intro caller member
      rcases List.mem_append.mp member with marked | old
      · obtain ⟨saved, savedMember, rfl⟩ := List.mem_map.mp marked
        exact ⟨(stays.callers saved savedMember).point, by simp⟩
      · exact started.callers caller old
    · intro caller member recorded found
      rcases List.mem_append.mp member with marked | old
      · obtain ⟨saved, savedMember, rfl⟩ := List.mem_map.mp marked
        simp only [Option.some.injEq] at found
        subst found
        rw [modules events next rfl saved savedMember]
        exact landing
      · exact started.edges caller old recorded found
  | done => trivial
  | blocked events suspended =>
    refine ⟨stays.frame, ?_, ?_⟩
    · intro caller member
      rcases List.mem_append.mp member with inner | old
      · exact stays.callers caller inner
      · exact started.callers caller old
    · intro caller member
      rcases List.mem_append.mp member with inner | old
      · exact stays.edges caller inner
      · exact started.edges caller old
  | stuck => trivial

private theorem ext_checked {World : Type} {runtime : Runtime World} {source target : Program}
    {inside : Point → Prop} {s : State World} {body : ExtBlock}
    (atoms : runtime.atomNames = source.atomTable)
    (closed : ClosedInstruction inside source target s.frame.point (.ext body))
    (started : StateInside inside s) :
    execExt runtime source s body = execExt runtime target s body ∧
      Stays inside (execExt runtime source s body) := by
  cases body with
  | primitive op args writes failure =>
    refine ⟨rfl, ?_⟩
    simp only [execExt]
    refine extPrimitive_stays closed.1 (fun process exc => ?_) started
    cases failure with
    | some pc =>
      dsimp only
      exact StateInside.jump (runtime := runtime) (s := { s with process := process })
        ⟨started.frame, started.callers, started.edges⟩ (closed.2 pc rfl)
    | none =>
      dsimp only
      exact StateInside.raise (s := { s with process := process })
        ⟨started.frame, started.callers, started.edges⟩ _
  | caughtPrimitive op args writes handler =>
    refine ⟨rfl, ?_⟩
    simp only [execExt]
    refine extPrimitive_stays closed.1 (fun process exc => ?_) started
    exact ⟨⟨closed.2, started.frame.handlers⟩, started.callers, started.edges⟩
  | caughtCall call handler =>
    simp only [execExt]
    split
    · exact ⟨rfl, trivial⟩
    · let inner : State World :=
        { s with frame := { s.frame with handlers := [handler.handler] }, stack := [] }
      have innerStarted : StateInside inside inner := by
        refine ⟨⟨started.frame.point, ?_⟩, by simp [inner], by simp [inner]⟩
        intro h member
        simp only [inner, List.mem_singleton] at member
        subst member
        exact closed.2.1
      obtain ⟨same, stays⟩ := control_checked (runtime := runtime) (s := inner) atoms closed.2.2.control innerStarted
      rename_i guard
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at guard
      refine ⟨by rw [same], caughtCall_stays closed.2.1 started _ stays ?_⟩
      intro events next result saved member
      rcases protected_out handler.handler rfl guard.2 result with ⟨-, all⟩ | ⟨empty, -⟩
      · rcases all saved member with nothing | ⟨-, module⟩
        · cases nothing
        · exact module
      · rw [empty] at member
        cases member
  | landing kind writes =>
    refine ⟨rfl, ?_⟩
    simp only [execExt]
    repeat first
      | exact ⟨⟨closed, started.frame.handlers⟩, started.callers, started.edges⟩
      | trivial
      | split
  | select kind operand cases fallback =>
    refine ⟨rfl, ?_⟩
    simp only [execExt]
    split
    · trivial
    · rename_i value _
      apply edge_stays _ started
      rcases selectDestination_mem kind value cases fallback with same | member
      · rw [same]
        exact closed.1
      · obtain ⟨entry, entryMember, entryEdge⟩ := List.mem_map.mp member
        rw [← entryEdge]
        exact closed.2 entry entryMember
  | recvPeek message flag =>
    exact ⟨rfl, ⟨⟨closed, started.frame.handlers⟩, started.callers, started.edges⟩⟩
  | recvWait duration timedOut resume =>
    refine ⟨rfl, ?_⟩
    simp only [execExt]
    split
    · exact wait_stays closed.1 (fun pc same => by cases same; exact closed.2.1) closed.2.2 started
    · trivial
  | recvWaitForever resume =>
    refine ⟨rfl, ?_⟩
    simp only [execExt]
    exact wait_stays closed.1 (fun pc same => by cases same) closed.2 started
  | nifStart modOp funOp arityOp args writes boxed =>
    refine ⟨rfl, ?_⟩
    simp only [execExt, execNifStart]
    repeat' split
    all_goals first
      | trivial
      | exact ⟨⟨closed, started.frame.handlers⟩, started.callers, started.edges⟩
      | exact (started.apply (runtime := runtime) (source := nifExports) (target := nifExports)
          (sourceFuns := nifFuns) (targetFuns := nifFuns) (mode := .tail)
          (fun _ _ _ _ => ⟨rfl, fun _ found => by simp [nifExports] at found⟩)
          (fun _ _ _ _ _ => ⟨fun _ _ _ => ⟨rfl, fun _ found => by simp [nifExports] at found⟩,
            fun _ _ _ _ => ⟨rfl, fun _ found => by simp [nifFuns] at found⟩⟩) trivial).2

private theorem exec_checked {World : Type} {runtime : Runtime World} {source target : Program}
    {inside : Point → Prop} {s : State World} {row : Block}
    (atoms : runtime.atomNames = source.atomTable)
    (closed : ClosedInstruction inside source target s.frame.point row)
    (started : StateInside inside s) :
    exec runtime source s row = exec runtime target s row ∧ Stays inside (exec runtime source s row) := by
  cases row with
  | prim => exact ⟨rfl, prim_stays closed started⟩
  | control term => exact control_checked atoms closed started
  | ext body => exact ext_checked atoms closed started

/-- The step agrees exactly and keeps both running and suspended frames in
the region, so a blocked receive may resume under the same invariant. The runtime reads atom
names through the source's table (`erlang:apply/2,3` is unwrapped by name, `CallLookup`). -/
theorem ClosedCodeRegion.step_eq_and_stays {World : Type} (runtime : Runtime World)
    {source target : Program} (region : ClosedCodeRegion source target)
    (atoms : runtime.atomNames = source.atomTable) {s : State World} (started : region.Starts s) :
    step runtime source s = step runtime target s ∧ Stays region.inside (step runtime source s) := by
  simp only [step, State.currentModule]
  have same := region.agree s.frame.point started.frame.point
  cases fetched : (source.blocks s.frame.point.modAtom)[s.frame.point.pc]? with
  | none => simp only [← same, fetched, Stays, and_self]
  | some row =>
    have closed := region.closed s.frame.point started.frame.point row fetched
    simp only [← same, fetched]
    exact exec_checked atoms closed started

/-- Every fuel budget has exactly the same trace and result in the two
projections when started in the checked region. -/
theorem ClosedCodeRegion.run_eq {World : Type} {runtime : Runtime World}
    {source target : Program} (region : ClosedCodeRegion source target)
    (atoms : runtime.atomNames = source.atomTable)
    {start : State World} (started : region.Starts start) (fuel : Nat) :
    TracedStep.run (step runtime source) fuel start = TracedStep.run (step runtime target) fuel start := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
    obtain ⟨same, stays⟩ := region.step_eq_and_stays runtime atoms started
    simp only [TracedStep.run, ← same]
    cases next : step runtime source start with
    | next trace state =>
      rw [next] at stays
      dsimp only
      rw [ih stays]
    | _ => rfl

theorem ClosedCodeRegion.refines {World : Type} {runtime : Runtime World}
    {source target : Program} (region : ClosedCodeRegion source target)
    (atoms : runtime.atomNames = source.atomTable)
    {start : State World} (started : region.Starts start) :
    ForwardRewrite.Refines runtime source target start start := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨events, ⟨fuel, ran⟩, visible⟩
    exact ⟨events, ⟨fuel, (congrArg Prod.fst (region.run_eq atoms started fuel)).trans ran⟩, visible⟩
  · intro fuel trace _ ran
    exact ⟨fuel, trace, (region.run_eq atoms started fuel).trans ran, rfl⟩

end BeamcProofs.Opt.Extracted
