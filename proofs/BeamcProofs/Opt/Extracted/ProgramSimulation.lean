import BeamcProofs.Opt.Extracted.CoreToFullSsa

namespace BeamcProofs.Opt.Extracted.ProgramSimulation

open Spec FullMachine FullSsa FullPassSound
open CoreToFullSsa (codeAt)

/-- A finite sequence of continuing steps, with the events in execution order. -/
inductive Steps (step : State World → TracedStep (State World)) :
    State World → Trace → State World → Prop where
  | refl (state) : Steps step state [] state
  | next {start middle finish first rest} :
      step start = .next first middle → Steps step middle rest finish →
      Steps step start (first ++ rest) finish

theorem Steps.append {step : State World → TracedStep (State World)}
    {start middle finish : State World} {first rest : Trace}
    (initialSteps : Steps step start first middle) (suffix : Steps step middle rest finish) :
    Steps step start (first ++ rest) finish := by
  induction initialSteps with
  | refl => exact suffix
  | next step _ ih => simpa only [List.append_assoc] using Steps.next step (ih suffix)

theorem Steps.run_before {step : State World → TracedStep (State World)}
    {start finish : State World} {events : Trace} (steps : Steps step start events finish)
    (fuel : Nat) :
    ∃ total, (TracedStep.run step total start).1 =
      events ++ (TracedStep.run step fuel finish).1 := by
  induction steps with
  | refl => exact ⟨fuel, rfl⟩
  | next first _ ih =>
    obtain ⟨total, after⟩ := ih
    exact ⟨total + 1, by simp only [TracedStep.run, first, after, List.append_assoc]⟩

/-- A target step may match several original steps when deleted instructions
are crossed, or zero original steps for a silent entry trampoline. -/
def MatchStep (step : State World → TracedStep (State World))
    (related : State World → State World → Prop) (source : State World) :
    TracedStep (State World) → Prop
  | .next observed target => ∃ actual next, Steps step source actual next ∧
      eraseRuntimeEvents actual = eraseRuntimeEvents observed ∧ related next target
  | .done observed final => ∃ before last atEnd, Steps step source before atEnd ∧
      step atEnd = .done last final ∧
      eraseRuntimeEvents (before ++ last) = eraseRuntimeEvents observed
  | .blocked observed target => ∃ before last atWait suspended,
      Steps step source before atWait ∧ step atWait = .blocked last suspended ∧
      eraseRuntimeEvents (before ++ last) = eraseRuntimeEvents observed ∧
      related suspended target
  | .stuck => True

theorem MatchStep.prepend_silent {step : State World → TracedStep (State World)}
    {related : State World → State World → Prop} {start middle : State World}
    {target : TracedStep (State World)}
    (initialSteps : Steps step start [] middle) (matched : MatchStep step related middle target) :
    MatchStep step related start target := by
  cases target with
  | stuck => trivial
  | next =>
    obtain ⟨observed, finish, suffix, observation, agreement⟩ := matched
    exact ⟨observed, finish, initialSteps.append suffix, observation, agreement⟩
  | done =>
    obtain ⟨observed, last, finish, suffix, terminal, observation⟩ := matched
    exact ⟨observed, last, finish, initialSteps.append suffix, terminal, observation⟩
  | blocked =>
    obtain ⟨observed, last, finish, suspended, suffix, terminal, observation, agreement⟩ := matched
    exact ⟨observed, last, finish, suspended, initialSteps.append suffix, terminal, observation, agreement⟩

theorem observable_trace_refines (runtime : Runtime World) (source target : Program)
    (related : State World → State World → Prop) (startSource startTarget : State World)
    (entry : related startSource startTarget)
    (step : ∀ s t, related s t → MatchStep (FullSsa.step runtime source) related s
      (FullSsa.step runtime target t)) :
    ObservableTraceRefines (executionTraces runtime target startTarget)
      (executionTraces runtime source startSource) := by
  have matchRun (fuel : Nat) (s t : State World) (rel : related s t) :
      ∃ total, eraseRuntimeEvents (TracedStep.run (FullSsa.step runtime source) total s).1 =
        eraseRuntimeEvents (TracedStep.run (FullSsa.step runtime target) fuel t).1 := by
    induction fuel generalizing s t with
    | zero => exact ⟨0, rfl⟩
    | succ fuel ih =>
      have one := step s t rel
      cases outcome : FullSsa.step runtime target t with
      | stuck => exact ⟨0, by simp only [TracedStep.run, outcome]⟩
      | next observed targetNext =>
        rw [outcome] at one
        obtain ⟨actual, sourceNext, steps, events, next⟩ := one
        obtain ⟨rest, restEvents⟩ := ih sourceNext targetNext next
        obtain ⟨total, run⟩ := steps.run_before rest
        exact ⟨total, by simp only [TracedStep.run, outcome, run, eraseRuntimeEvents_append,
          events, restEvents]⟩
      | done observed final =>
        rw [outcome] at one
        obtain ⟨before, last, atEnd, steps, terminal, events⟩ := one
        obtain ⟨total, run⟩ := steps.run_before 1
        refine ⟨total, ?_⟩
        simpa only [TracedStep.run, outcome, run, terminal] using events
      | blocked observed targetWait =>
        rw [outcome] at one
        obtain ⟨before, last, atWait, suspended, steps, terminal, events, _⟩ := one
        obtain ⟨total, run⟩ := steps.run_before 1
        refine ⟨total, ?_⟩
        simpa only [TracedStep.run, outcome, run, terminal] using events
  rintro visible ⟨trace, ⟨fuel, run⟩, projection⟩
  obtain ⟨total, same⟩ := matchRun fuel startSource startTarget entry
  exact ⟨_, ⟨total, rfl⟩, same.trans ((congrArg eraseRuntimeEvents run).trans projection)⟩

/-- The slot map is partial to permit dead registers to disappear from either
frame. Its image is injective so writes to different live slots commute with
the correspondence. The map is indexed by both PCs for entry trampolines. -/
structure Relocation where
  points : Point → Point → Prop
  slots : Point → Point → Nat → Option Nat
  injective : ∀ source target left right mapped,
    slots source target left = some mapped → slots source target right = some mapped → left = right

def Registers (mapping : Nat → Option Nat) (source target : RegFile) : Prop :=
  ∀ left right, mapping left = some right → source left = target right

inductive OperandAgreement (mapping : Nat → Option Nat) : Operand → Operand → Prop where
  | constant (value : FullVal) : OperandAgreement mapping (.constant value) (.constant value)
  | register {source target : Nat} : mapping source = some target →
      OperandAgreement mapping (.param (source + 1)) (.param (target + 1))

theorem OperandAgreement.read {mapping : Nat → Option Nat} {source target : RegFile}
    {left right : Operand} (operands : OperandAgreement mapping left right)
    (registers : Registers mapping source target) : left.read source = right.read target := by
  cases operands with
  | constant => rfl
  | register same => exact registers _ _ same

theorem read_operands {mapping : Nat → Option Nat} {source target : RegFile}
    {left right : List Operand} (operands : List.Forall₂ (OperandAgreement mapping) left right)
    (registers : Registers mapping source target) :
    left.mapM (Operand.read source) = right.mapM (Operand.read target) := by
  induction operands with
  | nil => rfl
  | cons operand _ ih => simp only [List.mapM_cons, operand.read registers, ih]

structure FrameAgreement (layout : Relocation) (source target : Frame) : Prop where
  location : layout.points source.point target.point
  regs : Registers (layout.slots source.point target.point) source.regs target.regs
  sourceHandlers : source.handlers = []
  targetHandlers : target.handlers = []
  sourceCaught : source.caught = none
  targetCaught : target.caught = none

/-- A saved continuation also remembers its return destinations. They are
related in the caller's slot space at the resumption point. -/
structure ContinuationAgreement (layout : Relocation) (source target : Continuation) : Prop where
  frame : FrameAgreement layout source.frame target.frame
  destinations : List.Forall₂
    (fun left right => layout.slots source.frame.point target.frame.point left = some right)
    (source.workerDsts.getD [source.dst]) (target.workerDsts.getD [target.dst])

def SameProcess (source target : Process World) : Prop :=
  { source with reds := 0 } = { target with reds := 0 }

structure StateAgreement (layout : Relocation) (source target : State World) : Prop where
  frame : FrameAgreement layout source.frame target.frame
  stack : List.Forall₂ (ContinuationAgreement layout) source.stack target.stack
  process : SameProcess source.process target.process

theorem Registers.write {mapping : Nat → Option Nat} {source target : RegFile}
    (agree : Registers mapping source target)
    (injective : ∀ left right mapped, mapping left = some mapped →
      mapping right = some mapped → left = right)
    {src dst : Nat} (slot : mapping src = some dst) (value : FullVal) :
    Registers mapping (source.write src value) (target.write dst value) := by
  intro left right lookup
  by_cases same : src = left
  · have equal : dst = right := Option.some.inj
      (slot.symm.trans (by simpa only [same] using lookup))
    simp [RegFile.write, same, equal]
  · have disjoint : dst ≠ right := fun equal =>
      same (injective src left right (by simpa only [equal] using slot) lookup)
    simpa [RegFile.write, same, disjoint] using agree left right lookup

theorem Registers.writeMany {mapping : Nat → Option Nat} {source target : RegFile}
    (agree : Registers mapping source target)
    (injective : ∀ left right mapped, mapping left = some mapped →
      mapping right = some mapped → left = right)
    {sources targets : List Nat}
    (slots : List.Forall₂ (fun left right => mapping left = some right) sources targets)
    {values : List FullVal} {targetRegs : RegFile}
    (written : target.writeMany targets values = some targetRegs) :
    ∃ sourceRegs, source.writeMany sources values = some sourceRegs ∧
      Registers mapping sourceRegs targetRegs := by
  induction slots generalizing source target values targetRegs with
  | nil =>
    cases values with
    | nil =>
      simp only [RegFile.writeMany, Option.some.injEq] at written
      exact ⟨source, rfl, written ▸ agree⟩
    | cons _ _ => simp [RegFile.writeMany] at written
  | cons paired _ ih =>
    cases values with
    | nil => simp [RegFile.writeMany] at written
    | cons value vals =>
      exact ih (agree.write injective paired value) written

/-- A return restores the corresponding caller frame and transfers all
results to its mapped destinations. A top-level return emits the same event. -/
theorem return_values {layout : Relocation} {s t : State World}
    {sourceStep : State World → TracedStep (State World)} {values : List FullVal}
    (related : StateAgreement layout s t) (source : sourceStep s = returnValues s values) :
    MatchStep sourceStep (StateAgreement layout) s (returnValues t values) := by
  have stackAgreement := related.stack
  cases sourceStack : s.stack with
  | nil =>
    rw [sourceStack] at stackAgreement
    have targetStack := List.forall₂_nil_left_iff.mp stackAgreement
    cases values with
    | nil => simp [returnValues, targetStack, MatchStep]
    | cons value rest =>
      cases rest with
      | nil =>
        simp only [returnValues, targetStack, MatchStep]
        exact ⟨[], [.evReturn value], s, .refl s,
          by simpa only [returnValues, sourceStack] using source, rfl⟩
      | cons _ _ => simp [returnValues, targetStack, MatchStep]
  | cons caller callers =>
    rw [sourceStack] at stackAgreement
    cases targetStack : t.stack with
    | nil => simp [targetStack] at stackAgreement
    | cons targetCaller targetCallers =>
      rw [targetStack] at stackAgreement
      have ⟨saved, rest⟩ := List.forall₂_cons.mp stackAgreement
      simp only [returnValues, targetStack]
      split
      · rename_i targetRegs written
        obtain ⟨sourceRegs, installed, regs⟩ := saved.frame.regs.writeMany
          (layout.injective _ _) saved.destinations written
        let next : State World := ⟨{ caller.frame with regs := sourceRegs }, callers, s.process⟩
        refine ⟨[], next, .next (first := []) (rest := []) ?_ (.refl next), rfl, ?_⟩
        · simpa only [returnValues, sourceStack, installed, next] using source
        · exact ⟨{ saved.frame with regs := regs }, rest, related.process⟩
      · exact True.intro

private theorem charge_events (slice budget : Nat) :
    eraseRuntimeEvents (charge slice budget 1).1 = [] := by
  unfold charge
  split <;> simp [yieldTrace, eraseRuntimeEvents]

/-- Call entry stores a continuation at the relocated return PC. This also
applies to a worker once its argument representations have been checked. -/
theorem call_local_many {layout : Relocation} {s t : State World}
    {sourceStep : State World → TracedStep (State World)} (runtime : Runtime World)
    (related : StateAgreement layout s t) (sourcePc targetPc : Nat) (args : List FullVal)
    (sourceDsts targetDsts : List Nat)
    (entry : FrameAgreement layout
      ⟨⟨s.currentModule, sourcePc⟩, fun index => args[index]?, [], none⟩
      ⟨⟨t.currentModule, targetPc⟩, fun index => args[index]?, [], none⟩)
    (saved : ContinuationAgreement layout
      ⟨s.advance.frame, 0, some sourceDsts⟩ ⟨t.advance.frame, 0, some targetDsts⟩)
    (source : sourceStep s = callLocal runtime s sourcePc args (.keepMany sourceDsts)) :
    MatchStep sourceStep (StateAgreement layout) s
      (callLocal runtime t targetPc args (.keepMany targetDsts)) := by
  let chargeSource := charge runtime.sliceReds s.process.reds 1
  let chargeTarget := charge runtime.sliceReds t.process.reds 1
  let sourceNext : State World :=
    ⟨⟨⟨s.currentModule, sourcePc⟩, fun index => args[index]?, [], none⟩,
      ⟨s.advance.frame, 0, some sourceDsts⟩ :: s.stack, { s.process with reds := chargeSource.2 }⟩
  let targetNext : State World :=
    ⟨⟨⟨t.currentModule, targetPc⟩, fun index => args[index]?, [], none⟩,
      ⟨t.advance.frame, 0, some targetDsts⟩ :: t.stack, { t.process with reds := chargeTarget.2 }⟩
  have left : sourceStep s = .next chargeSource.1 sourceNext := by
    simpa [callLocal, enterCall, State.charge, State.advance, State.atPc, State.currentModule, TracedStep.prepend,
      sourceNext, chargeSource] using source
  have right : callLocal runtime t targetPc args (.keepMany targetDsts) =
      .next chargeTarget.1 targetNext := by
    simp [callLocal, enterCall, State.charge, State.advance, State.atPc, State.currentModule, TracedStep.prepend,
      targetNext, chargeTarget]
  rw [right]
  refine ⟨chargeSource.1, sourceNext, ?_, ?_, ⟨entry, .cons saved related.stack, ?_⟩⟩
  · simpa only [List.append_nil] using Steps.next left (.refl sourceNext)
  · exact (charge_events _ _).trans (charge_events _ _).symm
  · exact related.process

/-- The translated return uses the frame's relocated operand slots, then
restores the continuation through its own resumption layout. -/
theorem return_match (runtime : Runtime World) (source target : Program)
    {layout : Relocation} {s t : State World} (related : StateAgreement layout s t)
    {before after : List Operand}
    (operands : List.Forall₂ (OperandAgreement (layout.slots s.frame.point t.frame.point))
      before after)
    (sourceCode : codeAt source s = some (.control (.retMany before)))
    (targetCode : codeAt target t = some (.control (.retMany after))) :
    MatchStep (FullSsa.step runtime source) (StateAgreement layout) s
      (FullSsa.step runtime target t) := by
  have reads := read_operands operands related.frame.regs
  change MatchStep _ _ s (match codeAt target t with
    | none => TracedStep.stuck
    | some block => FullSsa.exec runtime target t block)
  rw [targetCode]
  simp only [FullSsa.exec, FullSsa.execTerm]
  cases evaluated : after.mapM (Operand.read t.frame.regs) with
  | none => trivial
  | some values =>
    apply return_values related
    change (match codeAt source s with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime source s block) = _
    simp only [sourceCode, FullSsa.exec, FullSsa.execTerm, reads, evaluated]

def localMany (pc : Nat) (reps : Option (List CallRep)) (args : List Operand)
    (destinations : List Nat) : Term :=
  match reps with
  | none => .callDirect pc args (.keepMany destinations)
  | some parameters => .callWorker pc parameters args (.keepMany destinations)

/-- Boxed direct calls and workers read the same arguments before saving the
relocated caller. The same worker signature accepts or rejects both reads. -/
theorem local_call_match (runtime : Runtime World) (source target : Program)
    {layout : Relocation} {s t : State World} (related : StateAgreement layout s t)
    {sourcePc targetPc : Nat} {reps : Option (List CallRep)} {before after : List Operand}
    {sourceDsts targetDsts : List Nat}
    (operands : List.Forall₂ (OperandAgreement (layout.slots s.frame.point t.frame.point))
      before after)
    (sourceCode : codeAt source s = some (.control (localMany sourcePc reps before sourceDsts)))
    (targetCode : codeAt target t = some (.control (localMany targetPc reps after targetDsts)))
    (entry : ∀ args : List FullVal, FrameAgreement layout
      ⟨⟨s.currentModule, sourcePc⟩, fun index => args[index]?, [], none⟩
      ⟨⟨t.currentModule, targetPc⟩, fun index => args[index]?, [], none⟩)
    (saved : ContinuationAgreement layout
      ⟨s.advance.frame, 0, some sourceDsts⟩ ⟨t.advance.frame, 0, some targetDsts⟩) :
    MatchStep (FullSsa.step runtime source) (StateAgreement layout) s
      (FullSsa.step runtime target t) := by
  have reads := read_operands operands related.frame.regs
  have left : FullSsa.step runtime source s =
      FullSsa.execTerm runtime source s (localMany sourcePc reps before sourceDsts) := by
    change (match codeAt source s with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime source s block) = _
    simp only [sourceCode, FullSsa.exec]
  have right : FullSsa.step runtime target t =
      FullSsa.execTerm runtime target t (localMany targetPc reps after targetDsts) := by
    change (match codeAt target t with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime target t block) = _
    simp only [targetCode, FullSsa.exec]
  rw [right]
  cases reps with
  | none =>
    cases evaluated : after.mapM (Operand.read t.frame.regs) with
    | none => simp [localMany, FullSsa.execTerm, evaluated, MatchStep]
    | some args =>
      simp only [localMany, FullSsa.execTerm, evaluated]
      apply call_local_many runtime related _ _ args _ _ (entry args) saved
      simpa only [localMany, FullSsa.execTerm, reads, evaluated] using left
  | some parameters =>
    cases evaluated : after.mapM (Operand.read t.frame.regs) with
    | none => simp [localMany, FullSsa.execTerm, evaluated, MatchStep]
    | some args =>
      by_cases accepted : CallRep.acceptsAll parameters args = true
      · simp only [localMany, FullSsa.execTerm, evaluated, accepted, ↓reduceIte]
        apply call_local_many runtime related _ _ args _ _ (entry args) saved
        simpa only [localMany, FullSsa.execTerm, reads, evaluated, accepted, ↓reduceIte] using left
      · simp [localMany, FullSsa.execTerm, evaluated, accepted, MatchStep]

end BeamcProofs.Opt.Extracted.ProgramSimulation
