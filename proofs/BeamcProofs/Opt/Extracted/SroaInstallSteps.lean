import BeamcProofs.Opt.Extracted.SroaInstallWrapper
import BeamcProofs.Opt.Extracted.SroaReturnWindow
/-
  The pairs of the install step and how they progress.

  A source state reached by the program with the worker appended pairs with
  a target state either by the lockstep relation, or in the wrapper's
  epilogue (`AppliedOne.Epilogue`): the source sits at a converted return
  whose tuple holds some values, the target in the wrapper after the worker
  returned those values, at its heap check, tuple construction or return.
  Lockstep matches one source step to one target step
  (`AppliedOne.lock_progress`). The epilogue's heap check and tuple
  construction are target steps alone, and its return matches the source's
  return (`AppliedOne.epilogue_progress`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.ProgramSimulation (MatchStep Steps SameProcess)
open BeamcProofs.Opt.Extracted.SroaLock (Related LockStep Stack)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc programLink)

variable {World : Type} {p q : ssa.SsaProgram} {fi : Usize} {arity : U32} (out : AppliedOne p q fi arity)

/-- The wrapper's result registers hold the worker's values. -/
def AppliedOne.ResultsHold (regs : RegFile) (values : List FullVal) : Prop :=
  out.wrapperCode.results.val.mapM (fun v => regs (CoreToFullSsa.slot out.params v)) = some values

/-- **The wrapper's epilogue**: the source returns a tuple of some values,
the target is in the wrapper at a stage after the worker returned them. -/
def AppliedOne.Epilogue (source : Program) (s t : State World) : Prop :=
  ∃ (stage : Nat) (values : List FullVal) (operand : Operand),
    1 ≤ stage ∧ stage ≤ 3 ∧ t.frame.point = ⟨out.module, out.base + stage⟩ ∧
    (stage ≤ 2 → out.ResultsHold t.frame.regs values) ∧
    (stage = 3 → t.frame.regs (CoreToFullSsa.slot out.params out.wrapperCode.boxedId) = some (.tuple values)) ∧
    (source.blocks s.frame.point.modAtom)[s.frame.point.pc]? = some (.control (.retMany [operand])) ∧
    operand.read s.frame.regs = some (.tuple values) ∧
    Stack out.rel out.inWrap out.Wrapper false s.stack t.stack ∧ SameProcess s.process t.process ∧
    (∀ c ∈ s.stack, c.frame.handlers = [] ∧ c.callHandler = none) ∧
      (∀ c ∈ t.stack, c.frame.handlers = [] ∧ c.callHandler = none) ∧ t.frame.handlers = []

/-- The pairs of the install step. -/
def AppliedOne.Paired (runtime : Runtime World) (source : Program) (s t : State World) : Prop :=
  ProgramReachable runtime source s ∧ (Related out.rel out.inWrap out.Wrapper s t ∨ out.Epilogue source s t)

/-- The progress a target step makes on a pair. -/
def AppliedOne.Progress (runtime : Runtime World) (source target : Program) (rank : State World → Nat)
    (s t : State World) : Prop :=
  MatchStep (step runtime source) (out.Paired runtime source) s (step runtime target t) ∧
    ∀ {output t'}, step runtime target t = .next output t' →
      ∃ n trace s', Segment (step runtime source) s n trace s' ∧ out.Paired runtime source s' t' ∧
        eraseInternalEvents trace = eraseInternalEvents output ∧ (n = 0 → rank t' < rank t)

/-- **One source step matches one target step in lockstep.** -/
theorem AppliedOne.lock_progress {runtime : Runtime World} {source target : Program} (rank : State World → Nat)
    {s t : State World} (reached : ProgramReachable runtime source s)
    (lock : LockStep out.rel out.inWrap out.Wrapper (step runtime source s) (step runtime target t)) :
    out.Progress runtime source target rank s t := by
  constructor
  · generalize sourceStep : step runtime source s = left at lock
    generalize targetStep : step runtime target t = right at lock
    cases left <;> cases right <;> simp only [SroaLock.LockStep] at lock <;> simp only [MatchStep]
    case next.next a s' b t' =>
      exact ⟨a, s', by simpa using Steps.next sourceStep (.refl s'), lock.1, .next reached sourceStep, .inl lock.2⟩
    case done.done a f b g =>
      obtain ⟨events, rfl⟩ := lock
      exact ⟨[], a, s, .refl s, sourceStep, by simpa using events⟩
    case blocked.blocked a s' b t' =>
      exact ⟨[], a, s, s', .refl s, sourceStep, by simpa using lock.1, .blocked reached sourceStep, .inl lock.2⟩
  · intro output t' next
    rw [next] at lock
    generalize sourceStep : step runtime source s = left at lock
    cases left <;> simp only [SroaLock.LockStep] at lock
    case next a s' =>
      exact ⟨1, a ++ [], s', .cons sourceStep (.nil s'), ⟨.next reached sourceStep, .inl lock.2⟩,
        by simpa using lock.1, fun zero => by omega⟩

/-- A target PC of the worker at a converted return. -/
def AppliedOne.WorkerReturnPc (tp : Point) : Prop :=
  ∃ row blk values, out.original.blocks.val[row]? = some blk ∧ blk.term = .Return values ∧
    tp = ⟨out.module, out.workerTarget + (blockPc out.original out.base row + blk.instrs.val.length - out.base)⟩

/-- The rank of a target state: the wrapper's prologue, a worker return,
and the epilogue's stages, ahead of everything else. -/
noncomputable def AppliedOne.rank (t : State World) : Nat := by
  classical
  exact if t.frame.point = ⟨out.module, out.base⟩ then 5
    else if t.frame.point = ⟨out.module, out.base + 1⟩ then 3
    else if t.frame.point = ⟨out.module, out.base + 2⟩ then 2
    else if t.frame.point = ⟨out.module, out.base + 3⟩ then 1
    else if out.WorkerReturnPc t.frame.point then 4 else 0

theorem AppliedOne.rank_stage {t : State World} {stage : Nat} (low : 1 ≤ stage) (high : stage ≤ 3)
    (at_ : t.frame.point = ⟨out.module, out.base + stage⟩) : out.rank t = 4 - stage := by
  unfold AppliedOne.rank
  rw [at_]
  rcases (by omega : stage = 1 ∨ stage = 2 ∨ stage = 3) with rfl | rfl | rfl <;> simp

theorem gc_step (runtime : Runtime World) (t : State World) (words : Nat) :
    execPrim runtime t ⟨.gcSafepoint words, [], [], none⟩ = .next [.evGcSafepoint words] t.advance := by
  simp [execPrim, Prim.eval, bindResults, State.advance, State.withRegs, State.atPc]

theorem make_tuple_exec (runtime : Runtime World) (t : State World) {operands : List Operand} {dst : Nat}
    {values : List FullVal} (read : operands.mapM (Operand.read t.frame.regs) = some values) :
    execPrim runtime t ⟨.makeTuple, operands, [dst], none⟩ =
      .next [] (t.advance.withRegs (t.frame.regs.write dst (.tuple values))) := by
  simp [execPrim, read, Prim.eval, bindResults, State.advance, State.withRegs, State.atPc]

/-- **The wrapper's epilogue progresses**: its heap check and tuple
construction are target steps alone, ranked down, and its return matches
the source's return of the same tuple. -/
theorem AppliedOne.epilogue_progress (ids : FunctionIds p) (fits : p.functions.val.length < 2 ^ 32)
    (entryArity : ∀ entry, out.original.blocks.val[0]? = some entry →
      entry.params.val.length = out.original.param_types.val.length ∧ entry.params.val.length < 2 ^ 32)
    (registers : RegisterParams out.original) {external : Exports} {source target : Program}
    (lowT : CoreToFullSsa.program (funIndex := none) out.installedProgram external = some target) (runtime : Runtime World)
    {s t : State World} (reached : ProgramReachable runtime source s) (epilogue : out.Epilogue source s t) :
    out.Progress runtime source target out.rank s t := by
  obtain ⟨stage, values, operand, low, high, point, results, boxed, sourceCode, sourceRead, stack, process, saved,
    savedT, handlers⟩ := epilogue
  obtain ⟨reps, _, c1, c2, c3⟩ := out.wrapper_code ids fits entryArity registers lowT
  have module : t.currentModule = out.module := by simp [State.currentModule, point]
  have pc : t.frame.point.pc = out.base + stage := by simp [point]
  have stutter (t' : State World) (trace : Trace) (stepT : step runtime target t = .next trace t')
      (erased : eraseInternalEvents trace = []) (paired : out.Epilogue source s t')
      (lower : out.rank t' < out.rank t) : out.Progress runtime source target out.rank s t := by
    refine ⟨?_, fun next => ?_⟩
    · rw [stepT]
      exact ⟨[], s, .refl s, by rw [erased]; rfl, reached, .inr paired⟩
    · rw [stepT] at next
      cases next
      exact ⟨0, [], s, .nil s, ⟨reached, .inr paired⟩, by rw [erased]; rfl, fun _ => lower⟩
  rcases (by omega : stage = 1 ∨ stage = 2 ∨ stage = 3) with rfl | rfl | rfl
  · have stepT : step runtime target t = .next [.evGcSafepoint out.wrapperCode.words.val] t.advance := by
      unfold FullSsa.step
      rw [module, pc, c1]
      exact gc_step runtime t _
    refine stutter _ _ stepT (by simp [eraseInternalEvents]) ⟨2, values, operand, by omega, by omega, ?_,
      fun _ => results (by omega), fun two => by omega, sourceCode, sourceRead, stack, process, saved, savedT,
      handlers⟩ ?_
    · simp [State.advance, State.atPc, point]
    · rw [out.rank_stage (t := t.advance) (stage := 2) (by omega) (by omega)
          (by simp [State.advance, State.atPc, point]), out.rank_stage (by omega) (by omega) point]
      omega
  · have read : (out.wrapperCode.results.val.map (CoreToFullSsa.operand out.params)).mapM
        (Operand.read t.frame.regs) = some values := by
      rw [read_operands]
      exact results (by omega)
    have stepT : step runtime target t = .next [] (t.advance.withRegs (t.frame.regs.write
        (CoreToFullSsa.slot out.params out.wrapperCode.boxedId) (.tuple values))) := by
      unfold FullSsa.step
      rw [module, pc, c2]
      exact make_tuple_exec runtime t read
    refine stutter _ _ stepT rfl ⟨3, values, operand, by omega, by omega, ?_, fun three => by omega,
      fun _ => ?_, sourceCode, sourceRead, stack, process, saved, savedT, handlers⟩ ?_
    · simp [State.advance, State.atPc, State.withRegs, point]
    · simp [State.advance, State.atPc, State.withRegs, RegFile.write]
    · rw [out.rank_stage (stage := 3) (by omega) (by omega)
          (by simp [State.advance, State.atPc, State.withRegs, point]), out.rank_stage (by omega) (by omega) point]
      omega
  · have readT : (CoreToFullSsa.operand out.params out.wrapperCode.boxedId).read t.frame.regs =
        some (.tuple values) := boxed rfl
    have stepT : step runtime target t = returnValues t [.tuple values] := by
      unfold FullSsa.step
      rw [module, pc, c3]
      simp [exec, FullSsa.execTerm, readT]
    have stepS : step runtime source s = returnValues s [.tuple values] := by
      unfold FullSsa.step
      simp only [State.currentModule] at sourceCode ⊢
      rw [sourceCode]
      simp [exec, FullSsa.execTerm, sourceRead]
    have lock := SroaLock.Stack.returnValues (sf := s.frame) (tf := t.frame) stack process saved savedT
      [.tuple values]
    rw [← stepS, ← stepT] at lock
    exact out.lock_progress out.rank reached lock

end BeamcProofs.Opt.Extracted.Sroa
