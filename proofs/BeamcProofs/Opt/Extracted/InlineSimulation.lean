import BeamcProofs.Opt.Extracted.ForwardRewrite
import BeamcProofs.Opt.Extracted.LiftCfgSimulation
import BeamcProofs.Opt.Extracted.UnrollSimulation

namespace BeamcProofs.Opt.Extracted.InlineSimulation

open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open ProgramSimulation LiftCfgSimulation
open InstDceFull (readArguments writeArguments)

variable {World : Type}

/-- A direct source call can be projected as a module-local entry,
a worker with verified argument representations, or a known linked import. -/
inductive CallSite (p : Program) (s : State World) (operands : List Operand) : Point → Prop where
  | localCall {destination : Nat} {dsts : List Nat} :
      CoreToFullSsa.codeAt p s = some (.control (.callDirect destination operands (.keepMany dsts))) →
      CallSite p s operands ⟨s.currentModule, destination⟩
  | worker {destination : Nat} {params : List CallRep} {dsts : List Nat} {values : List FullVal} :
      CoreToFullSsa.codeAt p s = some (.control (.callWorker destination params operands (.keepMany dsts))) →
      operands.mapM (Operand.read s.frame.regs) = some values →
      CallRep.acceptsAll params values = true →
      CallSite p s operands ⟨s.currentModule, destination⟩
  | imported {moduleId functionId destination : Nat} {dsts : List Nat} {values : List FullVal} :
      CoreToFullSsa.codeAt p s = some (.control (.callImport moduleId functionId operands (.keepMany dsts))) →
      operands.mapM (Operand.read s.frame.regs) = some values →
      p.exports moduleId functionId values.length = .function destination →
      CallSite p s operands ⟨moduleId, destination⟩

/-- The source really pushes one frame and charges one call reduction.
The inlined target retains its existing frame. -/
theorem CallSite.enter {p : Program} {s : State World} {operands : List Operand} {point : Point}
    (site : CallSite p s operands point) (runtime : Runtime World)
    {values : List FullVal} (read : operands.mapM (Operand.read s.frame.regs) = some values)
    (notApply : ∀ m n dsts, CoreToFullSsa.codeAt p s = some (.control (.callImport m n operands (.keepMany dsts))) →
      runtime.isApply m n values.length = false) :
    ∃ (saved : Continuation) (entered : State World),
      ControlStep runtime p s 1 entered ∧ entered.frame.point = point ∧
      entered.frame.regs = (fun slot => values[slot]?) ∧
      entered.stack = saved :: s.stack ∧ saved.frame = s.advance.frame := by
  have step_at (b : Block) (code : CoreToFullSsa.codeAt p s = some b) :
      step runtime p s = exec runtime p s b := by
    change (match CoreToFullSsa.codeAt p s with | none => TracedStep.stuck | some b => exec runtime p s b) = _
    rw [code]
  cases site with
  | @localCall dst dsts code =>
    let saved : Continuation := ⟨s.advance.frame, 0, some dsts, none⟩
    let entered : State World :=
      ⟨⟨⟨s.currentModule, dst⟩, fun slot => values[slot]?, [], none⟩,
        saved :: s.stack, (s.charge runtime 1).2.process⟩
    refine ⟨saved, entered, ⟨?_, rfl⟩, rfl, rfl, rfl, rfl⟩
    rw [step_at _ code]
    simp only [exec, execTerm, read, callLocal, enterCall, TracedStep.prepend, List.append_nil]
    rfl
  | @worker dst params dsts args code workerRead allowed =>
    have same := Option.some.inj (workerRead.symm.trans read)
    subst args
    let saved : Continuation := ⟨s.advance.frame, 0, some dsts, none⟩
    let entered : State World :=
      ⟨⟨⟨s.currentModule, dst⟩, fun slot => values[slot]?, [], none⟩,
        saved :: s.stack, (s.charge runtime 1).2.process⟩
    refine ⟨saved, entered, ⟨?_, rfl⟩, rfl, rfl, rfl, rfl⟩
    rw [step_at _ code]
    simp only [exec, execTerm, read, allowed, ↓reduceIte, callLocal, enterCall,
      TracedStep.prepend, List.append_nil]
    rfl
  | @imported m n entry dsts args code externalRead linked =>
    have same := Option.some.inj (externalRead.symm.trans read)
    subst args
    let saved : Continuation := ⟨s.advance.frame, 0, some dsts, none⟩
    let entered : State World :=
      ⟨⟨⟨m, entry⟩, fun slot => values[slot]?, [], none⟩,
        saved :: s.stack, (s.charge runtime 1).2.process⟩
    refine ⟨saved, entered, ⟨?_, rfl⟩, rfl, rfl, rfl, rfl⟩
    rw [step_at _ code]
    simp only [exec, execTerm, read, callExt,
      invokeExport_of_not_apply _ _ _ _ _ (notApply m n dsts code), invokeResolved, linked, enterCall,
      TracedStep.prepend, List.append_nil]
    rfl

/-- The arguments of the jump are read simultaneously from the inlined
register file. The edge can have zero bindings when the entry parameters
already name caller arguments. -/
theorem jump_step (runtime : Runtime World) (program : Program) (state : State World)
    {edge : Edge} {bindings : List (Nat × FullVal)}
    (code : CoreToFullSsa.codeAt program state =
      some (.control (.condBr (.constant (.bool true)) edge edge)))
    (read : readArguments state.frame.regs edge.arguments = some bindings) :
    let reds := if edge.target ≤ state.frame.point.pc then 1 else 0
    let next := (state.withRegs (writeArguments state.frame.regs bindings)).atPc edge.target
    let budget := (charge runtime.sliceReds state.process.reds reds).2
    ControlStep runtime program state reds { next with process := { next.process with reds := budget } } := by
  exact control_edge_step runtime program state (choose := true) code rfl read

/-- A true inlined return is an internal source return. The source pops
its saved continuation while the target binds the same values on the
new jump to the caller suffix. -/
theorem return_steps (runtime : Runtime World) (source target : Program) (s t : State World)
    {operands : List Operand} {values : List FullVal} {saved : Continuation} {rest : List Continuation}
    {written : RegFile} {edge : Edge} {bindings : List (Nat × FullVal)}
    (sourceCode : CoreToFullSsa.codeAt source s = some (.control (.retMany operands)))
    (sourceRead : operands.mapM (Operand.read s.frame.regs) = some values)
    (stack : s.stack = saved :: rest)
    (bindReturn : saved.frame.regs.writeMany (saved.workerDsts.getD [saved.dst]) values = some written)
    (targetCode : CoreToFullSsa.codeAt target t = some (.control (.condBr (.constant (.bool true)) edge edge)))
    (targetRead : readArguments t.frame.regs edge.arguments = some bindings)
    (sameResults : bindings.map Prod.snd = values) :
    ∃ sf tf cost, s.stack = saved :: rest ∧ sf.stack = rest ∧ tf.stack = t.stack ∧
      sf.frame.regs = written ∧ tf.frame.regs = writeArguments t.frame.regs bindings ∧
      bindings.map Prod.snd = values ∧
      ControlStep runtime source s 0 sf ∧ ControlStep runtime target t cost tf := by
  let cost := if edge.target ≤ t.frame.point.pc then 1 else 0
  let next := (t.withRegs (writeArguments t.frame.regs bindings)).atPc edge.target
  let tf : State World := { next with
    process := { next.process with reds := (charge runtime.sliceReds t.process.reds cost).2 } }
  have before := control_return_step runtime source s sourceCode sourceRead stack bindReturn
  have after := jump_step runtime target t targetCode targetRead
  exact ⟨_, tf, cost, stack, rfl, rfl, rfl, rfl, sameResults, before, after⟩

/-- Calls, returns and their replacement edges can have different charge
points. The two independent budgets remain exact through this matching. -/
theorem match_transfer {runtime : Runtime World} {source target : Program}
    {s t sf tf : State World} {a b : Nat} {related : State World → State World → Prop}
    (sourceStep : ControlStep runtime source s a sf)
    (targetStep : ControlStep runtime target t b tf) (same : related sf tf) :
    MatchStep (step runtime source) related s (step runtime target t) :=
  (UnrollSimulation.Segment.charge sourceStep (.refl sf)).match_boundary targetStep same

end BeamcProofs.Opt.Extracted.InlineSimulation
