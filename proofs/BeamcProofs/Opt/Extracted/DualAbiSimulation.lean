import BeamcProofs.Opt.Extracted.DualAbiValues

namespace BeamcProofs.Opt.Extracted.DualAbi

open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open ProgramSimulation LiftCfgSimulation

variable {World : Type}

/-- Both ordinary calls and tail calls charge the real call reduction.
Only an ordinary call saves a continuation. -/
def entered (runtime : Runtime World) (s : State World) (pc : Nat)
    (values : List FullVal) (mode : CallMode) : State World :=
  let stack := match mode with
    | .tail => s.stack
    | .keep dst => ⟨s.advance.frame, dst, none, none⟩ :: s.stack
    | .keepMany dsts => ⟨s.advance.frame, 0, some dsts, none⟩ :: s.stack
  ⟨⟨⟨s.currentModule, pc⟩, fun slot => values[slot]?, [], none⟩,
    stack, (s.charge runtime 1).2.process⟩

theorem boxed_call (runtime : Runtime World) (program : Program) (s : State World)
    {pc : Nat} {args : List Operand} {values : List FullVal} {mode : CallMode}
    (code : CoreToFullSsa.codeAt program s = some (.control (.callDirect pc args mode)))
    (read : args.mapM (Operand.read s.frame.regs) = some values) :
    ControlStep runtime program s 1 (entered runtime s pc values mode) := by
  refine ⟨?_, rfl⟩
  change (match CoreToFullSsa.codeAt program s with
    | none => TracedStep.stuck | some b => exec runtime program s b) = _
  rw [code]
  simp only [exec, execTerm, read, callLocal, enterCall, entered, TracedStep.prepend, List.append_nil]
  rfl

theorem worker_call (runtime : Runtime World) (program : Program) (s : State World)
    {pc : Nat} {reps : List CallRep} {args : List Operand} {values boxed : List FullVal} {mode : CallMode}
    (code : CoreToFullSsa.codeAt program s = some (.control (.callWorker pc reps args mode)))
    (read : args.mapM (Operand.read s.frame.regs) = some values) (same : CallValues reps boxed values) :
    ControlStep runtime program s 1 (entered runtime s pc values mode) := by
  refine ⟨?_, rfl⟩
  change (match CoreToFullSsa.codeAt program s with
    | none => TracedStep.stuck | some b => exec runtime program s b) = _
  rw [code]
  have allowed := same.accepted
  simp only [exec, execTerm, read, allowed, ↓reduceIte, callLocal, enterCall, entered,
    TracedStep.prepend, List.append_nil]
  rfl

/-- The new call reaches the worker with the same ordered logical arguments,
while the enclosing simulation relates the respective continuations. -/
structure CallSite (runtime : Runtime World) (source target : Program)
    (related : State World → State World → Prop) (s t : State World) where
  sourceEntry : Nat
  workerEntry : Nat
  sourceArgs : List Operand
  workerArgs : List Operand
  sourceMode : CallMode
  workerMode : CallMode
  reps : List CallRep
  boxed : List FullVal
  raw : List FullVal
  sourceCode : CoreToFullSsa.codeAt source s = some (.control (.callDirect sourceEntry sourceArgs sourceMode))
  workerCode : CoreToFullSsa.codeAt target t = some (.control (.callWorker workerEntry reps workerArgs workerMode))
  sourceRead : sourceArgs.mapM (Operand.read s.frame.regs) = some boxed
  workerRead : workerArgs.mapM (Operand.read t.frame.regs) = some raw
  representations : CallValues reps boxed raw
  continuations : related (entered runtime s sourceEntry boxed sourceMode)
    (entered runtime t workerEntry raw workerMode)

theorem CallSite.matches {runtime : Runtime World} {source target : Program}
    {related : State World → State World → Prop} {s t : State World}
    (site : CallSite runtime source target related s t) :
    MatchStep (step runtime source) related s (step runtime target t) :=
  InlineSimulation.match_transfer (boxed_call runtime source s site.sourceCode site.sourceRead)
    (worker_call runtime target t site.workerCode site.workerRead site.representations) site.continuations

/-- The original return and the worker return write corresponding values
into the continuations actually waiting for each representation. -/
structure ReturnSite (source target : Program) (related : State World → State World → Prop)
    (s t : State World) where
  sourceOperands : List Operand
  workerOperands : List Operand
  boxed : List FullVal
  raw : List FullVal
  reps : List CallRep
  representations : CallValues reps boxed raw
  sourceCode : CoreToFullSsa.codeAt source s = some (.control (.retMany sourceOperands))
  workerCode : CoreToFullSsa.codeAt target t = some (.control (.retMany workerOperands))
  sourceRead : sourceOperands.mapM (Operand.read s.frame.regs) = some boxed
  workerRead : workerOperands.mapM (Operand.read t.frame.regs) = some raw
  sourceCaller : Continuation
  workerCaller : Continuation
  sourceRest : List Continuation
  workerRest : List Continuation
  sourceStack : s.stack = sourceCaller :: sourceRest
  workerStack : t.stack = workerCaller :: workerRest
  boxedRegs : RegFile
  rawRegs : RegFile
  sourceWrite : sourceCaller.frame.regs.writeMany (sourceCaller.workerDsts.getD [sourceCaller.dst]) boxed = some boxedRegs
  workerWrite : workerCaller.frame.regs.writeMany (workerCaller.workerDsts.getD [workerCaller.dst]) raw = some rawRegs
  continuations : related ⟨{ sourceCaller.frame with regs := boxedRegs }, sourceRest, s.process⟩
    ⟨{ workerCaller.frame with regs := rawRegs }, workerRest, t.process⟩

theorem ReturnSite.matches {runtime : Runtime World} {source target : Program}
    {related : State World → State World → Prop} {s t : State World}
    (site : ReturnSite source target related s t) :
    MatchStep (step runtime source) related s (step runtime target t) :=
  InlineSimulation.match_transfer
    (control_return_step runtime source s site.sourceCode site.sourceRead site.sourceStack site.sourceWrite)
    (control_return_step runtime target t site.workerCode site.workerRead site.workerStack site.workerWrite)
    site.continuations

/-- This makes the extra successful box, unbox or type test an internal
step while the source stays at the same related program point. -/
theorem conversion_step {runtime : Runtime World} {program : Program} {state : State World}
    {op : Prim} {operand : Operand} {slot : Nat} {input output : FullVal} {regs : RegFile}
    {failure : Option Nat}
    (code : CoreToFullSsa.codeAt program state = some (.prim ⟨op, [operand], [slot], failure⟩))
    (read : operand.read state.frame.regs = some input)
    (eval : op.eval runtime state.currentModule state.process [input] = .values [output] state.process)
    (written : bindResults state.frame.regs [slot] [output] = some regs) :
    Specret.ReplayStep runtime program state (state.advance.withRegs regs) :=
  Specret.ReplayStep.primitive code (by simp [read]) eval written

theorem float_guard_value (runtime : Runtime World) (caller : Nat) (process : Process World) (value : FullVal) :
    Prim.eval runtime caller process (.isFloat false) [value] =
      .values [.bool (match value with | .floatBits _ => true | _ => false)] process := by
  cases value <;> rfl

def failsIntegerGuard : FullVal → Prop
  | .int n => ¬ (fixMin ≤ n ∧ n ≤ fixMax)
  | _ => True

theorem integer_guard_failure (runtime : Runtime World) (caller : Nat) (process : Process World)
    (value : FullVal)
    (failed : failsIntegerGuard value) :
    Prim.eval runtime caller process .unboxI64 [value] = .failed badarg process := by
  cases value <;> try rfl
  rename_i integer
  change (if _ then _ else _) = _
  exact ite_eq_right failed

/-- The failed integer conversion takes the installed slow edge without a
language event, with the same reduction effect as the FullSsa jump. -/
theorem slow_integer_edge {runtime : Runtime World} {program : Program} {state : State World}
    {operand : Operand} {value : FullVal} {dst slow : Nat}
    (code : CoreToFullSsa.codeAt program state = some (.prim ⟨.unboxI64, [operand], [dst], some slow⟩))
    (read : operand.read state.frame.regs = some value)
    (failed : failsIntegerGuard value) :
    let cost := if slow ≤ state.frame.point.pc then 1 else 0
    let budget := (charge runtime.sliceReds state.process.reds cost).2
    Specret.ReplayStep runtime program state { state.atPc slow with process := { state.process with reds := budget } } :=
  Specret.ReplayStep.failure (args := [value]) code (by simp [read])
    (integer_guard_failure runtime state.currentModule state.process value failed) rfl

/-- The wrapper leaves its continuation and argument values intact when
tail-calling the boxed generic clone. -/
theorem generic_tail {runtime : Runtime World} {program : Program} {state : State World}
    {pc : Nat} {args : List Operand} {values : List FullVal}
    (code : CoreToFullSsa.codeAt program state = some (.control (.callDirect pc args .tail)))
    (read : args.mapM (Operand.read state.frame.regs) = some values) :
    Specret.ReplayStep runtime program state (entered runtime state pc values .tail) :=
  Specret.ReplayStep.control (boxed_call runtime program state code read) rfl

end BeamcProofs.Opt.Extracted.DualAbi
