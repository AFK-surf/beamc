/- Reference allocation for the full SSA observable semantics. -/
import BeamcProofs.Spec.MachSpec
import BeamcProofs.Opt.FullPassSound.Trace

namespace BeamcProofs.Sim.SsaToMach.FullTrace

open BeamcProofs.Spec
open Spec.FullMachine (State)
open Spec.Mach (Loc)
open Opt.FullPassSound (ExternalTraceRefines executionTraces)

structure Placement where
  place : Nat → Nat → Loc
  slot : Nat → Loc → Option Nat
  recover : ∀ modAtom n, slot modAtom (place modAtom n) = some n

inductive Operand where
  | location (loc : Loc)
  | constant (value : FullVal)
  | undefined

def Operand.read (s : State World) (layout : Placement) : Operand → Option FullVal
  | .location loc => (layout.slot s.currentModule loc).bind s.frame.regs
  | .constant value => some value
  | .undefined => none

def lowerOperand (layout : Placement) (modAtom : Nat) : FullSsa.Operand → Operand
  | .param 0 => .undefined
  | .param (slot + 1) => .location (layout.place modAtom slot)
  | .constant value => .constant value

@[simp] theorem lowered_read (s : State World) (layout : Placement) (op : FullSsa.Operand) :
    (lowerOperand layout s.currentModule op).read s layout = op.read s.frame.regs := by
  cases op with
  | constant => rfl
  | param i => cases i <;> simp [lowerOperand, Operand.read, FullSsa.Operand.read, layout.recover]

def readOperands (layout : Placement) (s : State World) (args : List FullSsa.Operand) :
    Option (List FullVal) :=
  (args.map (lowerOperand layout s.currentModule)).mapM (Operand.read s layout)

@[simp] theorem lowered_reads (s : State World) (layout : Placement) (args : List FullSsa.Operand) :
    readOperands layout s args = args.mapM (FullSsa.Operand.read s.frame.regs) := by
  induction args with
  | nil => rfl
  | cons a rest ih =>
    simp only [readOperands, List.map_cons, List.mapM_cons, lowered_read] at ih ⊢
    rw [ih]

/-- Execute a selected primitive with the operands read from their allocated
locations. Runtime results and errors use the shared process contract. -/
def execPrim (runtime : Runtime World) (layout : Placement) (s : State World)
    (body : FullSsa.PrimBlock) : TracedStep (State World) :=
  match readOperands layout s body.args with
  | none => .stuck
  | some args =>
    match body.op.eval runtime s.currentModule s.process args with
    | .malformed => .stuck
    | .values values process events =>
      let next := { s with process }
      match FullSsa.bindResults next.frame.regs body.replacements values with
      | some regs => .next events (next.advance.withRegs regs)
      | none => .stuck
    | .failed exception process events =>
      let next := { s with process }
      let transfer := match body.failBlock with
        | some target => FullMachine.jump runtime next target
        | none => next.raise exception
      transfer.prepend events

private def execEdge (runtime : Runtime World) (layout : Placement) (s : State World)
    (edge : FullSsa.Edge) : TracedStep (State World) :=
  match edge.arguments.mapM (fun (dst, operand) =>
      ((lowerOperand layout s.currentModule operand).read s layout).map (dst, ·)) with
  | none => .stuck
  | some args =>
    let regs := args.foldl (fun regs (dst, value) => FullMachine.RegFile.write regs dst value)
      s.frame.regs
    FullMachine.jump runtime (s.withRegs regs) edge.target

private theorem execEdge_correct (runtime : Runtime World) (layout : Placement) (s : State World)
    (edge : FullSsa.Edge) :
    execEdge runtime layout s edge = FullSsa.execEdge runtime s edge := by
  simp only [execEdge, FullSsa.execEdge, lowered_read]
  rfl

def execTerm (runtime : Runtime World) (exports : FullMachine.Exports)
    (funs : FullMachine.FunEntries) (layout : Placement) (s : State World) : FullSsa.Term → TracedStep (State World)
  | .branch target => FullMachine.jump runtime s target
  | .condBr condition yes no =>
    match (lowerOperand layout s.currentModule condition).read s layout with
    | some (.bool value) => execEdge runtime layout s (if value then yes else no)
    | _ => .stuck
  | .installHandler slot target kind => FullMachine.pushHandler s slot target kind
  | .removeTry slot => FullMachine.tryEnd s slot
  | .landingPad slot => FullMachine.tryCase s slot
  | .raiseTryClause operand =>
    match (lowerOperand layout s.currentModule operand).read s layout with
    | some value => FullMachine.tryCaseEnd runtime s value
    | none => .stuck
  | .finishCatch slot => FullMachine.catchEnd runtime s slot
  | .throwException cls reason stacktrace =>
    match (lowerOperand layout s.currentModule reason).read s layout,
          (lowerOperand layout s.currentModule stacktrace).read s layout with
    | some v, some tr => s.raise ⟨cls, v, tr⟩
    | _, _ => .stuck
  | .callDirect target args mode =>
    match readOperands layout s args with
    | some values => FullMachine.callLocal runtime s target values mode
    | none => .stuck
  | .reenterLocal target args =>
    match readOperands layout s args with
    | none => .stuck
    | some values =>
      let (trace, next) := s.charge runtime 1
      let frame : FullMachine.Frame := ⟨⟨s.currentModule, target⟩, fun slot => values[slot]?, [], none⟩
      .next trace { next with frame }
  | .callWorker target params args mode =>
    match readOperands layout s args with
    | some values =>
      if CallRep.acceptsAll params values then
        FullMachine.callLocal runtime s target values mode
      else .stuck
    | none => .stuck
  | .callImport modAtom funAtom args mode =>
    match readOperands layout s args with
    | some values => FullMachine.callExt runtime exports funs s modAtom funAtom values mode
    | none => .stuck
  | .callClosure funOperand args mode =>
    match (lowerOperand layout s.currentModule funOperand).read s layout, readOperands layout s args with
    | some funVal, some values => FullMachine.callFun runtime exports funs s funVal values mode
    | _, _ => .stuck
  | .callApply modOperand funOperand args mode =>
    match (lowerOperand layout s.currentModule modOperand).read s layout,
          (lowerOperand layout s.currentModule funOperand).read s layout, readOperands layout s args with
    | some modVal, some funVal, some values => FullMachine.apply runtime exports funs s modVal funVal values mode
    | _, _, _ => .stuck
  | .recvWait resume timeout =>
    match (lowerOperand layout s.currentModule timeout).read s layout with
    | some val => FullMachine.waitTimeout runtime s resume val
    | none => .stuck
  | .recvWaitForever resume => FullMachine.waitTimeout runtime s resume (.atom runtime.infinityAtom)
  | .checkReductions cost =>
    let (tr, next) := s.charge runtime cost
    .next tr next.advance
  | .ret operand =>
    match (lowerOperand layout s.currentModule operand).read s layout with
    | some val => FullMachine.returnValue s val
    | none => .stuck
  | .retMany operands =>
    match readOperands layout s operands with
    | some values => FullMachine.returnValues s values
    | none => .stuck

/-- The reference Mach effect groups keep the module-local SSA program points.
Code selection and byte layout subsequently refine these groups. -/
def step (runtime : Runtime World) (program : FullSsa.Program) (layout : Placement)
    (s : State World) : TracedStep (State World) :=
  match (program.blocks s.currentModule)[s.frame.point.pc]? with
  | none => .stuck
  | some (.prim body) => execPrim runtime layout s body
  | some (.control term) => execTerm runtime program.exports program.funs layout s term
  | some (.ext body) => FullSsa.execExt runtime program s body

theorem execPrim_correct (runtime : Runtime World) (layout : Placement) (s : State World)
    (body : FullSsa.PrimBlock) : execPrim runtime layout s body = FullSsa.execPrim runtime s body := by
  simp only [execPrim, FullSsa.execPrim, lowered_reads]
  rfl

theorem execTerm_correct (runtime : Runtime World) (program : FullSsa.Program)
    (layout : Placement) (s : State World) (term : FullSsa.Term) :
    execTerm runtime program.exports program.funs layout s term = FullSsa.execTerm runtime program s term := by
  cases term <;> simp only [execTerm, FullSsa.execTerm, lowered_reads, lowered_read, execEdge_correct] <;> rfl

theorem step_correct (runtime : Runtime World) (program : FullSsa.Program)
    (layout : Placement) (s : State World) :
    step runtime program layout s = FullSsa.step runtime program s := by
  unfold step FullSsa.step
  cases (program.blocks s.currentModule)[s.frame.point.pc]? with
  | none => rfl
  | some block =>
    cases block with
    | prim body => exact execPrim_correct runtime layout s body
    | control term => exact execTerm_correct runtime program layout s term
    | ext body => rfl

def traces (runtime : Runtime World) (program : FullSsa.Program) (layout : Placement)
    (initial : State World) (tr : Trace) : Prop :=
  ∃ fuel, (TracedStep.run (step runtime program layout) fuel initial).1 = tr

theorem trace_refines (runtime : Runtime World) (program : FullSsa.Program) (layout : Placement)
    (initial : State World) :
    TraceRefines (traces runtime program layout initial) (executionTraces runtime program initial) := by
  intro tr h
  rw [traces, show step runtime program layout = FullSsa.step runtime program
    from funext (step_correct runtime program layout)] at h
  exact h

theorem external_trace_refines (runtime : Runtime World) (program : FullSsa.Program)
    (layout : Placement) (initial : State World) :
    ExternalTraceRefines (traces runtime program layout initial)
      (executionTraces runtime program initial) :=
  ExternalTraceRefines.of_traceRefines (trace_refines runtime program layout initial)

end BeamcProofs.Sim.SsaToMach.FullTrace
