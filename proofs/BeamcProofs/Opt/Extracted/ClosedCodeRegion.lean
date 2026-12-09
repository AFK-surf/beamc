import BeamcProofs.Opt.Extracted.ForwardRewrite
import BeamcProofs.Opt.Extracted.ClosedCodeCalls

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
    ReturnAddressInside inside point mode ∧ ExportLookup inside source.exports target.exports m n args.length
  | .control (.callApply modOperand funOperand args mode) =>
    ReturnAddressInside inside point mode ∧
      ∀ m n, OperandMayRead modOperand (.atom m) → OperandMayRead funOperand (.atom n) →
        ExportLookup inside source.exports target.exports m n args.length
  | .control (.callClosure operand args mode) =>
    ReturnAddressInside inside point mode ∧
      (∀ m index captures, OperandMayRead operand (.fn (.local m index args.length) captures) →
        LocalLookup inside source.funs target.funs m index args.length captures.length) ∧
      (∀ m n captures, OperandMayRead operand (.fn (.exported m n args.length) captures) →
        ExportLookup inside source.exports target.exports m n args.length)
  | .control (.recvWait resume _) =>
    inside (pointAt point resume) ∧ inside (pointAt point (point.pc + 1))
  | .control (.installHandler _ target _) =>
    inside (pointAt point (point.pc + 1)) ∧ inside (pointAt point target)
  | .control (.removeTry _) | .control (.landingPad _) | .control (.finishCatch _)
  | .control (.checkReductions _) => inside (pointAt point (point.pc + 1))
  | .control (.raiseTryClause _) | .control (.throwException ..)
  | .control (.ret ..) | .control (.retMany ..) => True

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
  ⟨⟨inside, by simp [State.initial]⟩, by simp [State.initial]⟩

private theorem edge_stays {World : Type} {runtime : Runtime World} {inside : Point → Prop}
    {s : State World} {edge : Edge} (insideTarget : inside (pointAt s.frame.point edge.target))
    (started : StateInside inside s) :
    Stays inside (execEdge runtime s edge) := by
  unfold execEdge
  split
  · trivial
  · refine StateInside.jump (runtime := runtime) ?_ insideTarget
    exact ⟨⟨started.frame.point, started.frame.handlers⟩, started.callers⟩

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
      · exact ⟨⟨closed.1, started.frame.handlers⟩, started.callers⟩
      · trivial
    · apply Stays.prepend
      split
      · rename_i pc failed
        refine StateInside.jump (runtime := runtime) ?_ (closed.2 pc failed)
        exact ⟨started.frame, started.callers⟩
      · refine StateInside.raise ?_ _
        exact ⟨started.frame, started.callers⟩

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

private theorem exec_checked {World : Type} {runtime : Runtime World} {source target : Program}
    {inside : Point → Prop} {s : State World} {row : Block}
    (closed : ClosedInstruction inside source target s.frame.point row)
    (started : StateInside inside s) :
    exec runtime source s row = exec runtime target s row ∧ Stays inside (exec runtime source s row) := by
  cases row with
  | prim => exact ⟨rfl, prim_stays closed started⟩
  | control term =>
    change execTerm runtime source s term = execTerm runtime target s term ∧
      Stays inside (execTerm runtime source s term)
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
      · exact ⟨⟨closed, by simp⟩, started.callers⟩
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
        refine started.callExt ?_ closed.1
        rw [count]
        exact closed.2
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
            refine started.apply ?_ closed.1
            intro m n modIs funIs
            rw [count]
            exact closed.2 m n (modIs ▸ OperandMayRead.of_read readMod) (funIs ▸ OperandMayRead.of_read readFun)
    | callClosure operand args mode =>
      cases readFun : operand.read s.frame.regs with
      | none => simp [execTerm, readFun, Stays]
      | some funVal =>
        cases readArgs : args.mapM (Operand.read s.frame.regs) with
        | none => simp [execTerm, readFun, readArgs, Stays]
        | some values =>
          simp only [execTerm, readFun, readArgs]
          have count := argument_count readArgs
          refine started.callFun ?_ ?_ closed.1
          · intro m index captures isLocal
            rw [count]
            have reads := OperandMayRead.of_read readFun
            rw [isLocal, count] at reads
            exact closed.2.1 m index captures reads
          · intro m n captures isExported
            rw [count]
            have reads := OperandMayRead.of_read readFun
            rw [isExported, count] at reads
            exact closed.2.2 m n captures reads
    | recvWait resume timeout =>
      refine ⟨rfl, ?_⟩
      simp only [execTerm]
      split
      · exact started.waitTimeout runtime resume _ closed.1 closed.2
      · trivial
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
    | checkReductions cost => exact ⟨rfl, ⟨⟨closed, started.frame.handlers⟩, started.callers⟩⟩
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

/-- The step agrees exactly and keeps both running and suspended frames in
the region, so a blocked receive may resume under the same invariant. -/
theorem ClosedCodeRegion.step_eq_and_stays {World : Type} (runtime : Runtime World)
    {source target : Program} (region : ClosedCodeRegion source target)
    {s : State World} (started : region.Starts s) :
    step runtime source s = step runtime target s ∧ Stays region.inside (step runtime source s) := by
  simp only [step, State.currentModule]
  have same := region.agree s.frame.point started.frame.point
  cases fetched : (source.blocks s.frame.point.modAtom)[s.frame.point.pc]? with
  | none => simp only [← same, fetched, Stays, and_self]
  | some row =>
    have closed := region.closed s.frame.point started.frame.point row fetched
    simp only [← same, fetched]
    exact exec_checked closed started

/-- Every fuel budget has exactly the same trace and result in the two
projections when started in the checked region. -/
theorem ClosedCodeRegion.run_eq {World : Type} {runtime : Runtime World}
    {source target : Program} (region : ClosedCodeRegion source target)
    {start : State World} (started : region.Starts start) (fuel : Nat) :
    TracedStep.run (step runtime source) fuel start = TracedStep.run (step runtime target) fuel start := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
    obtain ⟨same, stays⟩ := region.step_eq_and_stays runtime started
    simp only [TracedStep.run, ← same]
    cases next : step runtime source start with
    | next trace state =>
      rw [next] at stays
      dsimp only
      rw [ih stays]
    | _ => rfl

theorem ClosedCodeRegion.refines {World : Type} {runtime : Runtime World}
    {source target : Program} (region : ClosedCodeRegion source target)
    {start : State World} (started : region.Starts start) :
    ForwardRewrite.Refines runtime source target start start := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨events, ⟨fuel, ran⟩, visible⟩
    exact ⟨events, ⟨fuel, (congrArg Prod.fst (region.run_eq started fuel)).trans ran⟩, visible⟩
  · intro fuel trace _ ran
    exact ⟨fuel, trace, (region.run_eq started fuel).trans ran, rfl⟩

end BeamcProofs.Opt.Extracted
