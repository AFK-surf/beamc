import BeamcProofs.Spec.FullBeamSpec
import BeamcProofs.Spec.FullSsaSpec

namespace BeamcProofs.Sim.BeamToSsa.FullTrace

open BeamcProofs.Spec
open FullMachine

def lowerOperand : FullBeam.Src → FullSsa.Operand
  | .lit value => .constant value
  | .reg slot => .param (slot + 1)

def lower : FullBeam.Instr → FullSsa.Block
  | .exec op args dsts fail => .prim ⟨op, args.map lowerOperand, dsts, fail⟩
  | .jump target => .control (.branch target)
  | .tryEnter slot target => .control (.installHandler slot target .tryHandler)
  | .tryEnd slot => .control (.removeTry slot)
  | .tryCase slot => .control (.landingPad slot)
  | .tryCaseEnd arg => .control (.raiseTryClause (lowerOperand arg))
  | .catchEnter slot target => .control (.installHandler slot target .catchHandler)
  | .catchEnd slot => .control (.finishCatch slot)
  | .raise cls reason trace =>
    .control (.throwException cls (lowerOperand reason) (lowerOperand trace))
  | .callLocal target args mode =>
    .control (.callDirect target (args.map lowerOperand) mode)
  | .callExt modAtom funAtom args mode =>
    .control (.callImport modAtom funAtom (args.map lowerOperand) mode)
  | .callFun funArg args mode =>
    .control (.callClosure (lowerOperand funArg) (args.map lowerOperand) mode)
  | .apply modArg funArg args mode =>
    .control (.callApply (lowerOperand modArg) (lowerOperand funArg) (args.map lowerOperand) mode)
  | .waitTimeout resume timeout => .control (.recvWait resume (lowerOperand timeout))
  | .wait resume => .control (.recvWaitForever resume)
  | .redsCheck cost => .control (.checkReductions cost)
  | .ret val => .control (.ret (lowerOperand val))
  | .nifStart modAtom funAtom args =>
    .ext (.nifStart (.constant (.atom modAtom)) (.constant (.atom funAtom))
      (.constant (.int args.length)) (args.map lowerOperand) [] true)

/-- Lowering emits one block per decoded instruction. The block boundary represents
the register file by its parameter vector. Program points and module ids are retained,
including those in suspended continuations and handler landing pads. -/
def compile (p : FullBeam.Program) : FullSsa.Program :=
  ⟨fun modAtom => (p.code modAtom).map lower, p.exports, p.atomTable, p.funs⟩

@[simp] theorem lowerOperand_read (regs : RegFile) (src : FullBeam.Src) :
    (lowerOperand src).read regs = src.read regs := by
  cases src <;> rfl

@[simp] theorem lowerOperands_read (regs : RegFile) (srcs : List FullBeam.Src) :
    (srcs.map lowerOperand).mapM (FullSsa.Operand.read regs) =
      srcs.mapM (FullBeam.Src.read regs) := by
  simp [List.mapM_map, Function.comp_def]

@[simp] theorem lowerOperand_comp (regs : RegFile) :
    FullSsa.Operand.read regs ∘ lowerOperand = FullBeam.Src.read regs :=
  funext (lowerOperand_read regs)

theorem bindResults_simulates (params : RegFile) (dsts : List Nat) (vals : List FullVal) :
    FullSsa.bindResults params dsts vals = params.writeMany dsts vals := by
  induction dsts generalizing params vals with
  | nil => cases vals <;> simp [FullSsa.bindResults, RegFile.writeMany]
  | cons dst dsts ih =>
    cases vals with
    | nil => simp [FullSsa.bindResults, RegFile.writeMany]
    | cons val vals =>
      simpa [FullSsa.bindResults, RegFile.writeMany] using ih (params.write dst val) vals

theorem exec_simulates (runtime : Runtime World) (p : FullBeam.Program) (s : State World)
    (ins : FullBeam.Instr) :
    FullSsa.exec runtime (compile p) s (lower ins) = FullBeam.exec runtime p s ins := by
  cases ins
  case nifStart modAtom funAtom args =>
    simp only [FullSsa.exec, FullSsa.execExt, FullSsa.execNifStart, FullBeam.exec, lower,
      FullSsa.Operand.read, lowerOperands_read, nifTarget]
    split
    · rfl
    · simp [FullSsa.bindResults, State.advance, State.atPc, State.withRegs]
  all_goals
    simp [FullSsa.exec, FullSsa.execPrim, FullSsa.execTerm, FullBeam.exec, lower, compile,
      State.advance, State.atPc, State.withRegs, bindResults_simulates] <;> try rfl
  case exec op args dsts fail =>
    cases h : args.mapM (FullBeam.Src.read s.frame.regs) with
    | none => rfl
    | some vals =>
      cases hEval : op.eval runtime s.currentModule s.process vals with
      | malformed => simp [hEval]
      | failed exc process tr => cases fail <;> simp [hEval]
      | values vals process tr =>
        cases hWrite : s.frame.regs.writeMany dsts vals <;> simp [hEval, hWrite]

/-- Each source step is matched by a target block step with the same observations and
same next semantic state. This includes the whole heap and world, reductions, the
active module, and suspended continuations and exception handlers. -/
theorem step_simulates (runtime : Runtime World) (p : FullBeam.Program) (s : State World) :
    FullSsa.step runtime (compile p) s = FullBeam.step runtime p s := by
  unfold FullSsa.step FullBeam.step
  rw [show ((compile p).blocks s.currentModule)[s.frame.point.pc]? =
      ((p.code s.currentModule)[s.frame.point.pc]?).map lower by
    exact Array.getElem?_map]
  cases h : (p.code s.currentModule)[s.frame.point.pc]? with
  | none => rfl
  | some ins => exact exec_simulates runtime p s ins

theorem matched_next (runtime : Runtime World) (p : FullBeam.Program)
    {s s' : State World} {tr : Trace} (h : FullBeam.step runtime p s = .next tr s') :
    FullSsa.step runtime (compile p) s = .next tr s' :=
  (step_simulates runtime p s).trans h

theorem matched_final (runtime : Runtime World) (p : FullBeam.Program)
    {s : State World} {trace : Trace} {final : Final}
    (h : FullBeam.step runtime p s = .done trace final) :
    FullSsa.step runtime (compile p) s = .done trace final :=
  (step_simulates runtime p s).trans h

theorem run_simulates (runtime : Runtime World) (p : FullBeam.Program)
    (fuel : Nat) (s : State World) :
    TracedStep.run (FullSsa.step runtime (compile p)) fuel s =
      TracedStep.run (FullBeam.step runtime p) fuel s := by
  have steps : FullSsa.step runtime (compile p) = FullBeam.step runtime p :=
    funext (step_simulates runtime p)
  rw [steps]

theorem trace_refines (runtime : Runtime World) (p : FullBeam.Program) (s : State World) :
    TraceRefines
      (fun trace => ∃ fuel, (TracedStep.run (FullSsa.step runtime (compile p)) fuel s).1 = trace)
      (fun trace => ∃ fuel, (TracedStep.run (FullBeam.step runtime p) fuel s).1 = trace) := by
  rintro trace ⟨fuel, h⟩
  exact ⟨fuel, (congrArg Prod.fst (run_simulates runtime p fuel s)).symm.trans h⟩

/-- An infinite execution retains the per-step trace, including silent steps.
Finite trace agreement alone would not assert that an infinite run exists. -/
def InfiniteExecution (step : State World → TracedStep (State World)) (start : State World)
    (states : Nat → State World) (events : Nat → Trace) : Prop :=
  states 0 = start ∧ ∀ n, step (states n) = .next (events n) (states (n + 1))

theorem infinite_execution_simulates (runtime : Runtime World) (p : FullBeam.Program)
    (start : State World) (states : Nat → State World) (events : Nat → Trace) :
    InfiniteExecution (FullSsa.step runtime (compile p)) start states events ↔
      InfiniteExecution (FullBeam.step runtime p) start states events := by
  simp [InfiniteExecution, step_simulates]

end BeamcProofs.Sim.BeamToSsa.FullTrace
