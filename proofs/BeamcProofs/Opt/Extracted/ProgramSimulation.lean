import BeamcProofs.Opt.Extracted.InstDceFull

namespace BeamcProofs.Opt.Extracted.ProgramSimulation

open Spec FullMachine FullSsa FullPassSound
open BeamcCore.Opt
open CoreToFullSsa (codeAt operand slot slot_injective)
open InstDceFull (readArguments writeArguments)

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

/-- A state occurring along a finite prefix of continuing steps from the entry. -/
def Reachable (step : State World → TracedStep (State World))
    (entry state : State World) : Prop :=
  ∃ trace, Steps step entry trace state

theorem Reachable.extend {step : State World → TracedStep (State World)}
    {entry current next : State World} {trace : Trace}
    (reached : Reachable step entry current) (suffix : Steps step current trace next) :
    Reachable step entry next := by
  obtain ⟨initial, steps⟩ := reached
  exact ⟨initial ++ trace, steps.append suffix⟩

/-- Two executions have reached their current states through prefixes with
the same observable events. -/
def PairedReachable (source target : State World → TracedStep (State World))
    (sourceEntry targetEntry s t : State World) : Prop :=
  ∃ left right, Steps source sourceEntry left s ∧ Steps target targetEntry right t ∧
    eraseInternalEvents left = eraseInternalEvents right

theorem PairedReachable.reachable {source target : State World → TracedStep (State World)}
    {sourceEntry targetEntry s t : State World}
    (paired : PairedReachable source target sourceEntry targetEntry s t) :
    Reachable source sourceEntry s ∧ Reachable target targetEntry t := by
  obtain ⟨left, right, sourceRun, targetRun, _⟩ := paired
  exact ⟨⟨left, sourceRun⟩, ⟨right, targetRun⟩⟩

theorem PairedReachable.extend {source target : State World → TracedStep (State World)}
    {sourceEntry targetEntry s t s' t' : State World} {left right : Trace}
    (reached : PairedReachable source target sourceEntry targetEntry s t)
    (sourceStep : Steps source s left s') (targetStep : Steps target t right t')
    (same : eraseInternalEvents left = eraseInternalEvents right) :
    PairedReachable source target sourceEntry targetEntry s' t' := by
  obtain ⟨prefixLeft, prefixRight, runLeft, runRight, events⟩ := reached
  exact ⟨prefixLeft ++ left, prefixRight ++ right, runLeft.append sourceStep,
    runRight.append targetStep, by simp only [eraseInternalEvents_append, events, same]⟩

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
      eraseInternalEvents actual = eraseInternalEvents observed ∧ related next target
  | .done observed final => ∃ before last atEnd, Steps step source before atEnd ∧
      step atEnd = .done last final ∧
      eraseInternalEvents (before ++ last) = eraseInternalEvents observed
  | .blocked observed target => ∃ before last atWait suspended,
      Steps step source before atWait ∧ step atWait = .blocked last suspended ∧
      eraseInternalEvents (before ++ last) = eraseInternalEvents observed ∧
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

/-- Simulation obligations only arise at state pairs reached through
observationally matching prefixes. -/
theorem observable_trace_refines_paired (runtime : Runtime World) (source target : Program)
    (related : State World → State World → Prop) (startSource startTarget : State World)
    (entry : related startSource startTarget)
    (step : ∀ s t, PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
      startSource startTarget s t → related s t →
      MatchStep (FullSsa.step runtime source) related s (FullSsa.step runtime target t)) :
    ObservableTraceRefines (executionTraces runtime target startTarget)
      (executionTraces runtime source startSource) := by
  have matchRun (fuel : Nat) (s t : State World)
      (reached : PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
        startSource startTarget s t)
      (rel : related s t) :
      ∃ total, eraseInternalEvents (TracedStep.run (FullSsa.step runtime source) total s).1 =
        eraseInternalEvents (TracedStep.run (FullSsa.step runtime target) fuel t).1 := by
    induction fuel generalizing s t with
    | zero => exact ⟨0, rfl⟩
    | succ fuel ih =>
      have one := step s t reached rel
      cases outcome : FullSsa.step runtime target t with
      | stuck => exact ⟨0, by simp only [TracedStep.run, outcome]⟩
      | next observed targetNext =>
        rw [outcome] at one
        obtain ⟨actual, sourceNext, steps, events, next⟩ := one
        have targetSuffix : Steps (FullSsa.step runtime target) t observed targetNext := by
          simpa only [List.append_nil] using Steps.next outcome (.refl targetNext)
        obtain ⟨rest, restEvents⟩ :=
          ih sourceNext targetNext (reached.extend steps targetSuffix events) next
        obtain ⟨total, run⟩ := steps.run_before rest
        exact ⟨total, by simp only [TracedStep.run, outcome, run, eraseInternalEvents_append,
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
  obtain ⟨total, same⟩ := matchRun fuel startSource startTarget
    ⟨[], [], .refl _, .refl _, rfl⟩ entry
  exact ⟨_, ⟨total, rfl⟩, same.trans ((congrArg eraseInternalEvents run).trans projection)⟩

/-- Independent reachability suffices to establish the matched-prefix
simulation obligation. -/
theorem observable_trace_refines_reachable (runtime : Runtime World) (source target : Program)
    (related : State World → State World → Prop) (startSource startTarget : State World)
    (entry : related startSource startTarget)
    (step : ∀ s t, Reachable (FullSsa.step runtime source) startSource s →
      Reachable (FullSsa.step runtime target) startTarget t → related s t →
      MatchStep (FullSsa.step runtime source) related s (FullSsa.step runtime target t)) :
    ObservableTraceRefines (executionTraces runtime target startTarget)
      (executionTraces runtime source startSource) :=
  observable_trace_refines_paired runtime source target related startSource startTarget entry
    (fun s t paired => step s t paired.reachable.1 paired.reachable.2)

theorem observable_trace_refines (runtime : Runtime World) (source target : Program)
    (related : State World → State World → Prop) (startSource startTarget : State World)
    (entry : related startSource startTarget)
    (step : ∀ s t, related s t → MatchStep (FullSsa.step runtime source) related s
      (FullSsa.step runtime target t)) :
    ObservableTraceRefines (executionTraces runtime target startTarget)
      (executionTraces runtime source startSource) :=
  observable_trace_refines_reachable runtime source target related startSource startTarget entry
    (fun s t _ _ => step s t)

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

/-- Give each retained Rust value the slots chosen by the two actual bridge
layouts. A register with no retained source value has no correspondence. -/
noncomputable def valueSlots (sourceEntry targetEntry : List ssa.ValId) (retain : ssa.ValId → Prop)
    (sourceReg : Nat) : Option Nat := by
  classical
  exact if chosen : ∃ id, slot sourceEntry id = sourceReg ∧ retain id then
    some (slot targetEntry (Classical.choose chosen)) else none

theorem valueSlots_spec (sourceEntry targetEntry : List ssa.ValId) (retain : ssa.ValId → Prop)
    (sourceReg targetReg : Nat) :
    valueSlots sourceEntry targetEntry retain sourceReg = some targetReg ↔
      ∃ id, retain id ∧ slot sourceEntry id = sourceReg ∧ slot targetEntry id = targetReg := by
  classical
  unfold valueSlots
  split
  · rename_i chosen
    obtain ⟨sourceSlot, kept⟩ := Classical.choose_spec chosen
    constructor
    · exact fun landed => ⟨Classical.choose chosen, kept, sourceSlot, Option.some.inj landed⟩
    · rintro ⟨id, _, left, right⟩
      have same := slot_injective sourceEntry (sourceSlot.trans left.symm)
      exact congrArg some (by simpa only [same] using right)
  · rename_i missing
    constructor
    · intro impossible
      cases impossible
    · rintro ⟨id, kept, left, _⟩
      exact False.elim (missing ⟨id, left, kept⟩)

theorem valueSlots_injective (sourceEntry targetEntry : List ssa.ValId) (retain : ssa.ValId → Prop)
    {left right dest : Nat} (first : valueSlots sourceEntry targetEntry retain left = some dest)
    (second : valueSlots sourceEntry targetEntry retain right = some dest) : left = right := by
  obtain ⟨a, _, fromA, toA⟩ := (valueSlots_spec sourceEntry targetEntry retain left dest).mp first
  obtain ⟨b, _, fromB, toB⟩ := (valueSlots_spec sourceEntry targetEntry retain right dest).mp second
  have same := slot_injective targetEntry (toA.trans toB.symm)
  exact fromA.symm.trans ((congrArg (slot sourceEntry) same).trans fromB)

theorem operand_agreement_of_retained {sourceEntry targetEntry : List ssa.ValId}
    {retain : ssa.ValId → Prop} {id : ssa.ValId} (kept : retain id) :
    OperandAgreement (valueSlots sourceEntry targetEntry retain)
      (operand sourceEntry id) (operand targetEntry id) :=
  .register ((valueSlots_spec sourceEntry targetEntry retain _ _).mpr ⟨id, kept, rfl, rfl⟩)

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
  /-- Reference code saves no protected call's exception edge. -/
  plain : source.callHandler = none ∧ target.callHandler = none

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

private theorem charge_events (slice budget cost : Nat) :
    eraseInternalEvents (charge slice budget cost).1 = [] := by
  unfold charge
  split <;> simp [yieldTrace, eraseInternalEvents]

/-- The stack installed by a call. The caller resumes at the instruction
after the call with the original destination convention. -/
def callStack (s : State World) : CallMode → List Continuation
  | .tail => s.stack
  | .keep dst => ⟨s.advance.frame, dst, none, none⟩ :: s.stack
  | .keepMany dsts => ⟨s.advance.frame, 0, some dsts, none⟩ :: s.stack

private theorem charged_entry (runtime : Runtime World) {layout : Relocation} {s t : State World}
    {sourceStep : State World → TracedStep (State World)} {sp tp : Point} {args : List FullVal}
    {sm tm : CallMode} {events : Trace} (related : StateAgreement layout s t)
    (entry : FrameAgreement layout ⟨sp, fun i => args[i]?, [], none⟩
      ⟨tp, fun i => args[i]?, [], none⟩)
    (saved : List.Forall₂ (ContinuationAgreement layout) (callStack s sm) (callStack t tm))
    (left : sourceStep s = ((enterCall (s.charge runtime 1).2 sp args sm).prepend events).prepend
      (s.charge runtime 1).1) :
    MatchStep sourceStep (StateAgreement layout) s
      (((enterCall (t.charge runtime 1).2 tp args tm).prepend events).prepend (t.charge runtime 1).1) := by
  let sb := charge runtime.sliceReds s.process.reds 1
  let tb := charge runtime.sliceReds t.process.reds 1
  let sn : State World := ⟨⟨sp, fun i => args[i]?, [], none⟩, callStack s sm,
    { s.process with reds := sb.2 }⟩
  let tn : State World := ⟨⟨tp, fun i => args[i]?, [], none⟩, callStack t tm,
    { t.process with reds := tb.2 }⟩
  have sourceRun : sourceStep s = .next (sb.1 ++ (events ++ [])) sn := by
    cases sm <;> simpa only [enterCall, State.charge, State.advance, State.atPc,
      TracedStep.prepend, callStack, sn, sb] using left
  have targetRun : ((enterCall (t.charge runtime 1).2 tp args tm).prepend events).prepend
      (t.charge runtime 1).1 = .next (tb.1 ++ (events ++ [])) tn := by
    cases tm <;> rfl
  rw [targetRun]
  refine ⟨_, sn, by simpa only [List.append_nil] using Steps.next sourceRun (.refl sn),
    ?_, ⟨entry, saved, related.process⟩⟩
  simp only [List.append_nil, eraseInternalEvents_append, sb, tb, charge_events, List.nil_append]

private theorem prepend_nil (step : TracedStep α) : step.prepend [] = step := by
  cases step <;> rfl

/-- A local call stores a continuation at the relocated return PC. This also
applies to a worker once its argument representations have been checked. -/
theorem call_local {layout : Relocation} {s t : State World}
    {sourceStep : State World → TracedStep (State World)} (runtime : Runtime World)
    (related : StateAgreement layout s t) (sourcePc targetPc : Nat) (args : List FullVal)
    (sm tm : CallMode)
    (entry : FrameAgreement layout
      ⟨⟨s.currentModule, sourcePc⟩, fun index => args[index]?, [], none⟩
      ⟨⟨t.currentModule, targetPc⟩, fun index => args[index]?, [], none⟩)
    (saved : List.Forall₂ (ContinuationAgreement layout) (callStack s sm) (callStack t tm))
    (source : sourceStep s = callLocal runtime s sourcePc args sm) :
    MatchStep sourceStep (StateAgreement layout) s (callLocal runtime t targetPc args tm) := by
  have left : sourceStep s = ((enterCall (s.charge runtime 1).2
      ⟨s.currentModule, sourcePc⟩ args sm).prepend []).prepend (s.charge runtime 1).1 := by
    simpa only [callLocal, State.charge, State.currentModule, prepend_nil] using source
  have matched := charged_entry runtime related entry saved left
  simpa only [callLocal, State.charge, State.currentModule, prepend_nil] using matched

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

def localCallTerm (pc : Nat) (reps : Option (List CallRep)) (args : List Operand)
    (mode : CallMode) : Term :=
  match reps with
  | none => .callDirect pc args mode
  | some parameters => .callWorker pc parameters args mode

/-- Boxed direct calls and workers read the same arguments before saving the
relocated caller. The same worker signature accepts or rejects both reads. -/
theorem local_call_match (runtime : Runtime World) (source target : Program)
    {layout : Relocation} {s t : State World} (related : StateAgreement layout s t)
    {sourcePc targetPc : Nat} {reps : Option (List CallRep)} {before after : List Operand}
    {sm tm : CallMode}
    (operands : List.Forall₂ (OperandAgreement (layout.slots s.frame.point t.frame.point))
      before after)
    (sourceCode : codeAt source s = some (.control (localCallTerm sourcePc reps before sm)))
    (targetCode : codeAt target t = some (.control (localCallTerm targetPc reps after tm)))
    (entry : ∀ args : List FullVal, FrameAgreement layout
      ⟨⟨s.currentModule, sourcePc⟩, fun index => args[index]?, [], none⟩
      ⟨⟨t.currentModule, targetPc⟩, fun index => args[index]?, [], none⟩)
    (saved : List.Forall₂ (ContinuationAgreement layout) (callStack s sm) (callStack t tm)) :
    MatchStep (FullSsa.step runtime source) (StateAgreement layout) s
      (FullSsa.step runtime target t) := by
  have reads := read_operands operands related.frame.regs
  have left : FullSsa.step runtime source s =
      FullSsa.execTerm runtime source s (localCallTerm sourcePc reps before sm) := by
    change (match codeAt source s with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime source s block) = _
    simp only [sourceCode, FullSsa.exec]
  have right : FullSsa.step runtime target t =
      FullSsa.execTerm runtime target t (localCallTerm targetPc reps after tm) := by
    change (match codeAt target t with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime target t block) = _
    simp only [targetCode, FullSsa.exec]
  rw [right]
  cases reps with
  | none =>
    cases evaluated : after.mapM (Operand.read t.frame.regs) with
    | none => simp [localCallTerm, FullSsa.execTerm, evaluated, MatchStep]
    | some args =>
      simp only [localCallTerm, FullSsa.execTerm, evaluated]
      apply call_local runtime related _ _ args _ _ (entry args) saved
      simpa only [localCallTerm, FullSsa.execTerm, reads, evaluated] using left
  | some parameters =>
    cases evaluated : after.mapM (Operand.read t.frame.regs) with
    | none => simp [localCallTerm, FullSsa.execTerm, evaluated, MatchStep]
    | some args =>
      by_cases accepted : CallRep.acceptsAll parameters args = true
      · simp only [localCallTerm, FullSsa.execTerm, evaluated, accepted, ↓reduceIte]
        apply call_local runtime related _ _ args _ _ (entry args) saved
        simpa only [localCallTerm, FullSsa.execTerm, reads, evaluated, accepted, ↓reduceIte] using left
      · simp [localCallTerm, FullSsa.execTerm, evaluated, accepted, MatchStep]

/-- A first-class local function keeps its identity and captures even when
the entry PC resolved through the linked fun table changes. -/
theorem closure_call_match (runtime : Runtime World) (source target : Program)
    {layout : Relocation} {s t : State World} (related : StateAgreement layout s t)
    {sf tf : Operand} {sa ta : List Operand} {sm tm : CallMode}
    {modAtom index arity : Nat} {args captures : List FullVal} {sourceEntry targetEntry : LocalFunEntry}
    (sourceCode : codeAt source s = some (.control (.callClosure sf sa sm)))
    (targetCode : codeAt target t = some (.control (.callClosure tf ta tm)))
    (funCorresponds : OperandAgreement (layout.slots s.frame.point t.frame.point) sf tf)
    (operands : List.Forall₂ (OperandAgreement (layout.slots s.frame.point t.frame.point)) sa ta)
    (funRead : tf.read t.frame.regs = some (.fn (.local modAtom index arity) captures))
    (argRead : ta.mapM (Operand.read t.frame.regs) = some args)
    (correctArity : args.length = arity)
    (sourceFun : source.funs modAtom index = some sourceEntry)
    (targetFun : target.funs modAtom index = some targetEntry)
    (ss : sourceEntry.signature = ⟨arity, captures.length⟩)
    (ts : targetEntry.signature = ⟨arity, captures.length⟩)
    (entry : FrameAgreement layout
      ⟨⟨modAtom, sourceEntry.pc⟩, fun reg => (args ++ captures)[reg]?, [], none⟩
      ⟨⟨modAtom, targetEntry.pc⟩, fun reg => (args ++ captures)[reg]?, [], none⟩)
    (saved : List.Forall₂ (ContinuationAgreement layout) (callStack s sm) (callStack t tm)) :
    MatchStep (FullSsa.step runtime source) (StateAgreement layout) s
      (FullSsa.step runtime target t) := by
  have srcFun := (funCorresponds.read related.frame.regs).trans funRead
  have srcArgs := (read_operands operands related.frame.regs).trans argRead
  let events : Trace := [.evFunCall (.local modAtom index arity) args]
  have left : FullSsa.step runtime source s =
      TracedStep.prepend (s.charge runtime 1).1 (TracedStep.prepend events
        (enterCall (s.charge runtime 1).2 ⟨modAtom, sourceEntry.pc⟩ (args ++ captures) sm)) := by
    change (match codeAt source s with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime source s block) = _
    simp [sourceCode, FullSsa.exec, FullSsa.execTerm, srcFun, srcArgs, callFun, correctArity,
      sourceFun, ss, events]
  have right : FullSsa.step runtime target t =
      TracedStep.prepend (t.charge runtime 1).1 (TracedStep.prepend events
        (enterCall (t.charge runtime 1).2 ⟨modAtom, targetEntry.pc⟩ (args ++ captures) tm)) := by
    change (match codeAt target t with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime target t block) = _
    simp [targetCode, FullSsa.exec, FullSsa.execTerm, funRead, argRead, callFun, correctArity,
      targetFun, ts, events]
  rw [right]
  exact charged_entry runtime related entry saved left

/-- A direct call to a different linked module resolves the same export
identity and can enter a different module-local PC on each side. -/
theorem import_call_match (runtime : Runtime World) (source target : Program)
    {layout : Relocation} {s t : State World} (related : StateAgreement layout s t)
    {m n sp tp : Nat} {sa ta : List Operand} {sm tm : CallMode} {args : List FullVal}
    (sourceCode : codeAt source s = some (.control (.callImport m n sa sm)))
    (targetCode : codeAt target t = some (.control (.callImport m n ta tm)))
    (operands : List.Forall₂ (OperandAgreement (layout.slots s.frame.point t.frame.point)) sa ta)
    (argRead : ta.mapM (Operand.read t.frame.regs) = some args)
    (notApply : runtime.isApply m n args.length = false)
    (sourceExport : source.exports m n args.length = .function sp)
    (targetExport : target.exports m n args.length = .function tp)
    (entry : FrameAgreement layout ⟨⟨m, sp⟩, fun reg => args[reg]?, [], none⟩
      ⟨⟨m, tp⟩, fun reg => args[reg]?, [], none⟩)
    (saved : List.Forall₂ (ContinuationAgreement layout) (callStack s sm) (callStack t tm)) :
    MatchStep (FullSsa.step runtime source) (StateAgreement layout) s
      (FullSsa.step runtime target t) := by
  have srcArgs := (read_operands operands related.frame.regs).trans argRead
  have left : FullSsa.step runtime source s =
      TracedStep.prepend (s.charge runtime 1).1 (TracedStep.prepend []
        (enterCall (s.charge runtime 1).2 ⟨m, sp⟩ args sm)) := by
    change (match codeAt source s with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime source s block) = _
    cases sm <;> simp [sourceCode, FullSsa.exec, FullSsa.execTerm, srcArgs, callExt,
      invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, sourceExport, enterCall,
      State.charge, TracedStep.prepend]
  have right : FullSsa.step runtime target t =
      TracedStep.prepend (t.charge runtime 1).1 (TracedStep.prepend []
        (enterCall (t.charge runtime 1).2 ⟨m, tp⟩ args tm)) := by
    change (match codeAt target t with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime target t block) = _
    cases tm <;> simp [targetCode, FullSsa.exec, FullSsa.execTerm, argRead, callExt,
      invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, targetExport, enterCall,
      State.charge, TracedStep.prepend]
  rw [right]
  exact charged_entry runtime related entry saved left

private theorem write_many_eq_bind (regs : RegFile) (destinations : List Nat)
    (values : List FullVal) : regs.writeMany destinations values =
      bindResults regs destinations values := by
  induction destinations generalizing regs values with
  | nil => cases values <;> rfl
  | cons dest rest ih =>
    cases values with
    | nil => rfl
    | cons value remaining =>
      have same := ih (regs.write dest value) remaining
      simpa only [RegFile.writeMany, bindResults, List.length_cons, Nat.add_right_cancel_iff,
        List.zip_cons_cons, List.foldl_cons] using same

/-- A shared primitive advances past a potentially relocated instruction.
The runtime results witness the checked operation, and paired writes install
its definitions in the successor's live register slots. -/
theorem primitive_match (runtime : Runtime World) (source target : Program)
    {layout : Relocation} {s t : State World} (related : StateAgreement layout s t)
    {before after : PrimBlock} {args results : List FullVal} {first last : Trace}
    {sourceProcess targetProcess : Process World} {written : RegFile}
    (sourceCode : codeAt source s = some (.prim before))
    (targetCode : codeAt target t = some (.prim after))
    (operands : List.Forall₂ (OperandAgreement (layout.slots s.frame.point t.frame.point))
      before.args after.args)
    (operandsRead : after.args.mapM (Operand.read t.frame.regs) = some args)
    (sourceEval : before.op.eval runtime s.currentModule s.process args =
      .values results sourceProcess first)
    (targetEval : after.op.eval runtime t.currentModule t.process args =
      .values results targetProcess last)
    (observed : eraseInternalEvents first = eraseInternalEvents last)
    (sameProcess : SameProcess sourceProcess targetProcess)
    (advanced : layout.points s.advance.frame.point t.advance.frame.point)
    (preserved : Registers (layout.slots s.advance.frame.point t.advance.frame.point)
      s.frame.regs t.frame.regs)
    (destinations : List.Forall₂ (fun left right =>
      layout.slots s.advance.frame.point t.advance.frame.point left = some right)
      before.replacements after.replacements)
    (targetWrite : t.frame.regs.writeMany after.replacements results = some written) :
    MatchStep (FullSsa.step runtime source) (StateAgreement layout) s
      (FullSsa.step runtime target t) := by
  have sourceRead := (read_operands operands related.frame.regs).trans operandsRead
  obtain ⟨sourceRegs, installed, regs⟩ := preserved.writeMany
    (layout.injective _ _) destinations targetWrite
  rw [write_many_eq_bind] at targetWrite installed
  let sn := ({ s with process := sourceProcess }).advance.withRegs sourceRegs
  let tn := ({ t with process := targetProcess }).advance.withRegs written
  have left : FullSsa.step runtime source s = .next first sn := by
    change (match codeAt source s with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime source s block) = _
    simp only [sourceCode, FullSsa.exec, execPrim, sourceRead, sourceEval, installed, sn]
  have right : FullSsa.step runtime target t = .next last tn := by
    change (match codeAt target t with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime target t block) = _
    simp only [targetCode, FullSsa.exec, execPrim, operandsRead, targetEval, targetWrite, tn]
  rw [right]
  refine ⟨first, sn, by simpa only [List.append_nil] using Steps.next left (.refl sn), observed,
    ⟨⟨advanced, regs, related.frame.sourceHandlers, related.frame.targetHandlers,
      related.frame.sourceCaught, related.frame.targetCaught⟩, related.stack, sameProcess⟩⟩

private theorem unwind_no_handlers (process : Process World) (exc : Exception)
    (frame : Frame) (stack : List Continuation) (noneHere : frame.handlers = [])
    (noneSaved : ∀ c ∈ stack, c.frame.handlers = [] ∧ c.callHandler = none) :
    unwind process exc frame stack = .done [.evExit exc] (.exited exc) := by
  induction stack generalizing frame with
  | nil => rw [unwind, noneHere]
  | cons caller rest ih =>
    rw [unwind, noneHere]
    simp only [(noneSaved caller (List.mem_cons_self ..)).2]
    exact ih caller.frame (noneSaved caller (List.mem_cons_self ..)).1
      (fun c member => noneSaved c (List.mem_cons_of_mem caller member))

private theorem saved_handlers_empty {layout : Relocation} {left right : List Continuation}
    (saved : List.Forall₂ (ContinuationAgreement layout) left right) :
    (∀ c ∈ left, c.frame.handlers = [] ∧ c.callHandler = none) ∧
      (∀ c ∈ right, c.frame.handlers = [] ∧ c.callHandler = none) := by
  induction saved with
  | nil => simp
  | cons paired _ ih =>
    obtain ⟨lh, rh⟩ := ih
    exact ⟨fun c member => (List.mem_cons.mp member).elim
      (fun same => same ▸ ⟨paired.frame.sourceHandlers, paired.plain.1⟩) (lh c),
      fun c member => (List.mem_cons.mp member).elim
        (fun same => same ▸ ⟨paired.frame.targetHandlers, paired.plain.2⟩) (rh c)⟩

private def builtinProcess (runtime : Runtime World) (s : State World) (world : World) : Process World :=
  { (s.charge runtime 1).2.process with world }

private theorem builtin_step (runtime : Runtime World) (program : Program) (s : State World)
    {m n dst : Nat} {operands : List Operand} {args : List FullVal}
    (code : codeAt program s = some (.control (.callImport m n operands (.keep dst))))
    (read : operands.mapM (Operand.read s.frame.regs) = some args)
    (notApply : runtime.isApply m n args.length = false)
    (resolve : program.exports m n args.length = .builtin) :
    let result := runtime.bifStep s.process.world s.currentModule m n args
    let charged := { s with process := builtinProcess runtime s result.2.1 }
    FullSsa.step runtime program s = match result.1 with
      | .returned value => .next ((s.charge runtime 1).1 ++ result.2.2)
          (charged.advance.withRegs (s.frame.regs.write dst value))
      | .raised exc => ((charged.raise exc).prepend result.2.2).prepend (s.charge runtime 1).1 := by
  dsimp only
  change (match codeAt program s with
    | none => TracedStep.stuck
    | some block => FullSsa.exec runtime program s block) = _
  simp only [code, FullSsa.exec, FullSsa.execTerm, read, callExt,
    invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, resolve,
    Runtime.callBif_bifStep, State.charge, State.currentModule, builtinProcess]
  rcases runtime.bifStep s.process.world s.frame.point.modAtom m n args with ⟨o, w, e⟩
  cases o
  · simp [TracedStep.prepend, returnCall]
  · rfl

/-- Both executions ask the same BIF oracle with the same world, caller and
argument values. Results are written at the relocated caller's successor. -/
theorem builtin_match (runtime : Runtime World) (source target : Program)
    {layout : Relocation} {s t : State World} (related : StateAgreement layout s t)
    {m n sd td : Nat} {sa ta : List Operand} {args : List FullVal}
    (sourceCode : codeAt source s = some (.control (.callImport m n sa (.keep sd))))
    (targetCode : codeAt target t = some (.control (.callImport m n ta (.keep td))))
    (operands : List.Forall₂ (OperandAgreement (layout.slots s.frame.point t.frame.point)) sa ta)
    (argRead : ta.mapM (Operand.read t.frame.regs) = some args)
    (notApply : runtime.isApply m n args.length = false)
    (sourceExport : source.exports m n args.length = .builtin)
    (targetExport : target.exports m n args.length = .builtin)
    (caller : s.currentModule = t.currentModule)
    (advanced : layout.points s.advance.frame.point t.advance.frame.point)
    (preserved : Registers (layout.slots s.advance.frame.point t.advance.frame.point)
      s.frame.regs t.frame.regs)
    (destinations : layout.slots s.advance.frame.point t.advance.frame.point sd = some td) :
    MatchStep (FullSsa.step runtime source) (StateAgreement layout) s
      (FullSsa.step runtime target t) := by
  have sourceRead := (read_operands operands related.frame.regs).trans argRead
  have left := builtin_step runtime source s sourceCode sourceRead notApply sourceExport
  have right := builtin_step runtime target t targetCode argRead notApply targetExport
  have same : { s.process with reds := 0 } = { t.process with reds := 0 } := related.process
  have worlds := congrArg (fun p : Process World => p.world) same
  change s.process.world = t.process.world at worlds
  dsimp only at left right
  rw [worlds, caller] at left
  let world := (runtime.bifStep t.process.world t.currentModule m n args).2.1
  cases invoked : (runtime.bifStep t.process.world t.currentModule m n args).1 with
    | returned value =>
      rw [invoked] at left right
      let sourceNext := ({ s with process := builtinProcess runtime s world }).advance.withRegs
        (s.frame.regs.write sd value)
      let event := (runtime.bifStep t.process.world t.currentModule m n args).2.2
      rw [right]
      refine ⟨(s.charge runtime 1).1 ++ event, sourceNext, ?_, ?_, ⟨?_, related.stack, ?_⟩⟩
      · simpa only [List.append_nil] using Steps.next left (.refl sourceNext)
      · simp only [eraseInternalEvents_append, State.charge, charge_events, List.nil_append, event]
      · exact ⟨advanced, preserved.write (layout.injective _ _) destinations value,
          related.frame.sourceHandlers, related.frame.targetHandlers,
          related.frame.sourceCaught, related.frame.targetCaught⟩
      · exact congrArg (fun process : Process World => { process with world }) same
    | raised exc =>
      rw [invoked] at left right
      obtain ⟨sh, th⟩ := saved_handlers_empty related.stack
      have l := unwind_no_handlers (builtinProcess runtime s world) exc s.frame s.stack
        related.frame.sourceHandlers sh
      have r := unwind_no_handlers (builtinProcess runtime t world) exc t.frame t.stack
        related.frame.targetHandlers th
      dsimp only [world] at l r
      simp only [State.raise, l, TracedStep.prepend] at left
      simp only [State.raise, r, TracedStep.prepend] at right
      rw [right]
      refine ⟨[], _, s, .refl s, left, ?_⟩
      simp only [List.nil_append, eraseInternalEvents_append, State.charge, charge_events]

/-- A failure without a local failure edge unwinds all saved continuations.
In the translated fragment none of those frames installs exception handlers. -/
theorem primitive_raise_match (runtime : Runtime World) (source target : Program)
    {layout : Relocation} {s t : State World} (related : StateAgreement layout s t)
    {before after : PrimBlock} {args : List FullVal} {first last : Trace} {exc : Exception}
    {sp tp : Process World}
    (sourceCode : codeAt source s = some (.prim before))
    (targetCode : codeAt target t = some (.prim after))
    (operands : List.Forall₂ (OperandAgreement (layout.slots s.frame.point t.frame.point))
      before.args after.args)
    (operandsRead : after.args.mapM (Operand.read t.frame.regs) = some args)
    (sourceEval : before.op.eval runtime s.currentModule s.process args = .failed exc sp first)
    (targetEval : after.op.eval runtime t.currentModule t.process args = .failed exc tp last)
    (noSourceEdge : before.failBlock = none) (noTargetEdge : after.failBlock = none)
    (observed : eraseInternalEvents first = eraseInternalEvents last) :
    MatchStep (FullSsa.step runtime source) (StateAgreement layout) s
      (FullSsa.step runtime target t) := by
  have sourceRead := (read_operands operands related.frame.regs).trans operandsRead
  obtain ⟨sourceStack, targetStack⟩ := saved_handlers_empty related.stack
  have left : FullSsa.step runtime source s = .done (first ++ [.evExit exc]) (.exited exc) := by
    change (match codeAt source s with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime source s block) = _
    simp only [sourceCode, FullSsa.exec, execPrim, sourceRead, sourceEval, noSourceEdge,
      State.raise, unwind_no_handlers sp exc s.frame s.stack related.frame.sourceHandlers sourceStack,
      TracedStep.prepend]
  have right : FullSsa.step runtime target t = .done (last ++ [.evExit exc]) (.exited exc) := by
    change (match codeAt target t with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime target t block) = _
    simp only [targetCode, FullSsa.exec, execPrim, operandsRead, targetEval, noTargetEdge,
      State.raise, unwind_no_handlers tp exc t.frame t.stack related.frame.targetHandlers targetStack,
      TracedStep.prepend]
  rw [right]
  refine ⟨[], first ++ [.evExit exc], s, .refl s, left, ?_⟩
  simp only [List.nil_append, eraseInternalEvents_append, observed]

/-- Explicit reduction checks keep their scheduling behavior outside the
observable trace and advance the two relocated program points. -/
theorem check_reductions_match (runtime : Runtime World) (source target : Program)
    {layout : Relocation} {s t : State World} (related : StateAgreement layout s t)
    (sourceCost targetCost : Nat)
    (sourceCode : codeAt source s = some (.control (.checkReductions sourceCost)))
    (targetCode : codeAt target t = some (.control (.checkReductions targetCost)))
    (advanced : layout.points s.advance.frame.point t.advance.frame.point)
    (preserved : Registers (layout.slots s.advance.frame.point t.advance.frame.point)
      s.frame.regs t.frame.regs) :
    MatchStep (FullSsa.step runtime source) (StateAgreement layout) s
      (FullSsa.step runtime target t) := by
  let sb := charge runtime.sliceReds s.process.reds sourceCost
  let tb := charge runtime.sliceReds t.process.reds targetCost
  let sn := ({ s with process := { s.process with reds := sb.2 } }).advance
  let tn := ({ t with process := { t.process with reds := tb.2 } }).advance
  have left : FullSsa.step runtime source s = .next sb.1 sn := by
    change (match codeAt source s with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime source s block) = _
    simp only [sourceCode, FullSsa.exec, FullSsa.execTerm, State.charge, sn, sb]
  have right : FullSsa.step runtime target t = .next tb.1 tn := by
    change (match codeAt target t with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime target t block) = _
    simp only [targetCode, FullSsa.exec, FullSsa.execTerm, State.charge, tn, tb]
  rw [right]
  refine ⟨sb.1, sn, by simpa only [List.append_nil] using Steps.next left (.refl sn),
    (charge_events _ _ _).trans (charge_events _ _ _).symm,
    ⟨⟨advanced, preserved, related.frame.sourceHandlers, related.frame.targetHandlers,
      related.frame.sourceCaught, related.frame.targetCaught⟩, related.stack, related.process⟩⟩

private theorem readArguments_cons (regs : RegFile) (dst : Nat) (arg : Operand) (rest : List (Nat × Operand)) :
    readArguments regs ((dst, arg) :: rest) =
      (arg.read regs).bind (fun value => (readArguments regs rest).map ((dst, value) :: ·)) := by
  unfold readArguments
  simp only [List.mapM_cons, Option.bind_eq_bind]
  cases head : arg.read regs with
  | none => rfl
  | some value =>
    cases suffix : rest.mapM (fun (dst, arg) => (arg.read regs).map (dst, ·)) <;> rfl

private theorem edge_bindings {readMap writeMap : Nat → Option Nat}
    {source target : RegFile} {left right : List (Nat × Operand)}
    (bindings : List.Forall₂ (fun a b => writeMap a.1 = some b.1 ∧
      OperandAgreement readMap a.2 b.2) left right)
    (reads : Registers readMap source target) {ys : List (Nat × FullVal)}
    (evaluated : readArguments target right = some ys) :
    ∃ xs, readArguments source left = some xs ∧ List.Forall₂
      (fun a b => writeMap a.1 = some b.1 ∧ a.2 = b.2) xs ys := by
  induction bindings generalizing ys with
  | nil =>
    have eq := Option.some.inj evaluated
    subst ys
    exact ⟨[], rfl, .nil⟩
  | @cons a b left right paired rest ih =>
    rcases a with ⟨sd, sa⟩
    rcases b with ⟨td, ta⟩
    obtain ⟨slot, operand⟩ := paired
    have agree := operand.read reads
    cases valueAt : ta.read target with
    | none => simp [readArguments_cons, valueAt] at evaluated
    | some v =>
      cases tailAt : readArguments target right with
      | none => simp [readArguments_cons, valueAt, tailAt] at evaluated
      | some tail =>
        have targetRow : (td, v) :: tail = ys := by
          simpa [readArguments_cons, valueAt, tailAt] using evaluated
        subst ys
        obtain ⟨xs, sourceAt, updates⟩ := ih tailAt
        refine ⟨(sd, v) :: xs, ?_, .cons ⟨slot, rfl⟩ updates⟩
        simp [readArguments_cons, agree, valueAt, sourceAt]

private theorem edge_writes_agree {mapping : Nat → Option Nat}
    {source target : RegFile} {xs ys : List (Nat × FullVal)}
    (updates : List.Forall₂ (fun a b => mapping a.1 = some b.1 ∧ a.2 = b.2) xs ys)
    (initial : Registers mapping source target)
    (injective : ∀ left right mapped, mapping left = some mapped →
      mapping right = some mapped → left = right) :
    Registers mapping (writeArguments source xs) (writeArguments target ys) := by
  induction updates generalizing source target with
  | nil => exact initial
  | @cons a b xs ys same _ ih =>
    rcases a with ⟨sd, sv⟩
    rcases b with ⟨td, tv⟩
    obtain ⟨slot, rfl⟩ := same
    exact ih (initial.write injective slot sv)

private theorem jump_frame (runtime : Runtime World) (s : State World) (pc : Nat) :
    ∃ trace next, jump runtime s pc = .next trace next ∧ eraseInternalEvents trace = [] ∧
      next.frame = (s.atPc pc).frame ∧ next.stack = s.stack ∧ SameProcess next.process s.process := by
  unfold jump
  split
  · generalize chargeEq : charge runtime.sliceReds s.process.reds 1 = budget
    cases budget with
    | mk trace reds =>
      let next := ({ s with process := { s.process with reds := reds } }).atPc pc
      refine ⟨trace, next, ?_, ?_, rfl, rfl, ?_⟩
      · simp only [State.charge, chargeEq, next]
      · simpa only [chargeEq] using charge_events runtime.sliceReds s.process.reds 1
      · rfl
  · exact ⟨[], s.atPc pc, rfl, rfl, rfl, rfl, rfl⟩

/-- A checked primitive can reject its arguments at a relocated failure
block. Its definitions are absent on that edge. -/
theorem primitive_guard_match (runtime : Runtime World) (source target : Program)
    {layout : Relocation} {s t : State World} (related : StateAgreement layout s t)
    {before after : PrimBlock} {args : List FullVal} {first last : Trace} {exc : Exception}
    {sp tp : Process World} {sourcePc targetPc : Nat}
    (sourceCode : codeAt source s = some (.prim before)) (targetCode : codeAt target t = some (.prim after))
    (operands : List.Forall₂ (OperandAgreement (layout.slots s.frame.point t.frame.point))
      before.args after.args)
    (read : after.args.mapM (Operand.read t.frame.regs) = some args)
    (sourceEval : before.op.eval runtime s.currentModule s.process args = .failed exc sp first)
    (targetEval : after.op.eval runtime t.currentModule t.process args = .failed exc tp last)
    (sourceEdge : before.failBlock = some sourcePc) (targetEdge : after.failBlock = some targetPc)
    (events : eraseInternalEvents first = eraseInternalEvents last) (effects : SameProcess sp tp)
    (landed : layout.points (s.atPc sourcePc).frame.point (t.atPc targetPc).frame.point)
    (regs : Registers (layout.slots (s.atPc sourcePc).frame.point (t.atPc targetPc).frame.point)
      s.frame.regs t.frame.regs) :
    MatchStep (FullSsa.step runtime source) (StateAgreement layout) s
      (FullSsa.step runtime target t) := by
  have sourceRead := (read_operands operands related.frame.regs).trans read
  obtain ⟨st, sn, sourceJump, sourceEvents, sourceFrame, sourceStack, sourceProc⟩ :=
    jump_frame runtime { s with process := sp } sourcePc
  obtain ⟨tt, tn, targetJump, targetEvents, targetFrame, targetStack, targetProc⟩ :=
    jump_frame runtime { t with process := tp } targetPc
  have left : FullSsa.step runtime source s = .next (first ++ st) sn := by
    change (match codeAt source s with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime source s block) = _
    simp only [sourceCode, FullSsa.exec, execPrim, sourceRead, sourceEval, sourceEdge,
      sourceJump, TracedStep.prepend]
  have right : FullSsa.step runtime target t = .next (last ++ tt) tn := by
    change (match codeAt target t with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime target t block) = _
    simp only [targetCode, FullSsa.exec, execPrim, read, targetEval, targetEdge, targetJump,
      TracedStep.prepend]
  rw [right]
  refine ⟨first ++ st, sn, by simpa only [List.append_nil] using Steps.next left (.refl sn),
    ?_, ⟨?_, ?_, sourceProc.trans (effects.trans targetProc.symm)⟩⟩
  · simp only [eraseInternalEvents_append, sourceEvents, targetEvents, events]
  · rw [sourceFrame, targetFrame]
    exact ⟨landed, regs, related.frame.sourceHandlers, related.frame.targetHandlers,
      related.frame.sourceCaught, related.frame.targetCaught⟩
  · simpa only [sourceStack, targetStack] using related.stack

/-- Matching branch arms may install arguments at different slots and may
charge different reductions. Edge operands are read before either frame changes. -/
theorem conditional_jump_match (runtime : Runtime World) (source target : Program)
    {layout : Relocation} {s t : State World} (related : StateAgreement layout s t)
    {sourceCond targetCond : Operand} {sourceYes sourceNo targetYes targetNo : Edge}
    {choose : Bool} {targetArgs : List (Nat × FullVal)}
    (sourceCode : codeAt source s = some (.control (.condBr sourceCond sourceYes sourceNo)))
    (targetCode : codeAt target t = some (.control (.condBr targetCond targetYes targetNo)))
    (test : OperandAgreement (layout.slots s.frame.point t.frame.point) sourceCond targetCond)
    (selected : targetCond.read t.frame.regs = some (.bool choose)) :
    let left := if choose then sourceYes else sourceNo
    let right := if choose then targetYes else targetNo
    let srcPoint := (s.atPc left.target).frame.point
    let dstPoint := (t.atPc right.target).frame.point
    readArguments t.frame.regs right.arguments = some targetArgs →
    List.Forall₂ (fun a b => layout.slots srcPoint dstPoint a.1 = some b.1 ∧
      OperandAgreement (layout.slots s.frame.point t.frame.point) a.2 b.2)
      left.arguments right.arguments →
    layout.points srcPoint dstPoint →
    Registers (layout.slots srcPoint dstPoint) s.frame.regs t.frame.regs →
    MatchStep (FullSsa.step runtime source) (StateAgreement layout) s
      (FullSsa.step runtime target t) := by
  intro left right srcPoint dstPoint read paired landed preserved
  have sourceSelected := (test.read related.frame.regs).trans selected
  obtain ⟨xs, leftRead, values⟩ := edge_bindings paired related.frame.regs read
  have regs := edge_writes_agree values preserved (layout.injective srcPoint dstPoint)
  obtain ⟨st, sn, leftJump, leftObs, leftFrame, leftStack, leftProcess⟩ :=
    jump_frame runtime (s.withRegs (writeArguments s.frame.regs xs)) left.target
  obtain ⟨tt, tn, rightJump, rightObs, rightFrame, rightStack, rightProcess⟩ :=
    jump_frame runtime (t.withRegs (writeArguments t.frame.regs targetArgs)) right.target
  have sourceStep : FullSsa.step runtime source s = .next st sn := by
    change (match codeAt source s with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime source s block) = _
    simp only [sourceCode, FullSsa.exec, FullSsa.execTerm, sourceSelected]
    change (match readArguments s.frame.regs left.arguments with
      | none => TracedStep.stuck
      | some vals => jump runtime (s.withRegs (writeArguments s.frame.regs vals)) left.target) = _
    rw [leftRead]
    exact leftJump
  have targetStep : FullSsa.step runtime target t = .next tt tn := by
    change (match codeAt target t with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime target t block) = _
    simp only [targetCode, FullSsa.exec, FullSsa.execTerm, selected]
    change (match readArguments t.frame.regs right.arguments with
      | none => TracedStep.stuck
      | some vals => jump runtime (t.withRegs (writeArguments t.frame.regs vals)) right.target) = _
    rw [read]
    exact rightJump
  rw [targetStep]
  refine ⟨st, sn, by simpa only [List.append_nil] using Steps.next sourceStep (.refl sn),
    leftObs.trans rightObs.symm, ⟨?_, ?_, ?_⟩⟩
  · rw [leftFrame, rightFrame]
    exact ⟨landed, regs, related.frame.sourceHandlers, related.frame.targetHandlers,
      related.frame.sourceCaught, related.frame.targetCaught⟩
  · simpa only [leftStack, rightStack, State.withRegs] using related.stack
  · exact leftProcess.trans (related.process.trans rightProcess.symm)

/-- Local facts at unchanged operations in a relocated program. Coverage of
reachable points is a separate obligation for each production transform. -/
inductive Site (runtime : Runtime World) (source target : Program) (layout : Relocation)
    (s t : State World) : Prop where
  | missing : codeAt target t = none → Site runtime source target layout s t
  | returns {before after : List Operand} :
      codeAt source s = some (.control (.retMany before)) →
      codeAt target t = some (.control (.retMany after)) →
      List.Forall₂ (OperandAgreement (layout.slots s.frame.point t.frame.point)) before after →
      Site runtime source target layout s t
  | reductions {sourceCost targetCost : Nat} :
      codeAt source s = some (.control (.checkReductions sourceCost)) →
      codeAt target t = some (.control (.checkReductions targetCost)) →
      layout.points s.advance.frame.point t.advance.frame.point →
      Registers (layout.slots s.advance.frame.point t.advance.frame.point) s.frame.regs t.frame.regs →
      Site runtime source target layout s t
  | localCall {sp tp : Nat} {reps : Option (List CallRep)} {before after : List Operand}
      {sm tm : CallMode} :
      codeAt source s = some (.control (localCallTerm sp reps before sm)) →
      codeAt target t = some (.control (localCallTerm tp reps after tm)) →
      List.Forall₂ (OperandAgreement (layout.slots s.frame.point t.frame.point)) before after →
      (∀ args : List FullVal, FrameAgreement layout
        ⟨⟨s.currentModule, sp⟩, fun index => args[index]?, [], none⟩
        ⟨⟨t.currentModule, tp⟩, fun index => args[index]?, [], none⟩) →
      List.Forall₂ (ContinuationAgreement layout) (callStack s sm) (callStack t tm) →
      Site runtime source target layout s t
  | closureCall {sf tf : Operand} {sa ta : List Operand} {sm tm : CallMode}
      {m i a : Nat} {args captures : List FullVal} {se te : LocalFunEntry} :
      codeAt source s = some (.control (.callClosure sf sa sm)) →
      codeAt target t = some (.control (.callClosure tf ta tm)) →
      OperandAgreement (layout.slots s.frame.point t.frame.point) sf tf →
      List.Forall₂ (OperandAgreement (layout.slots s.frame.point t.frame.point)) sa ta →
      tf.read t.frame.regs = some (.fn (.local m i a) captures) →
      ta.mapM (Operand.read t.frame.regs) = some args → args.length = a →
      source.funs m i = some se → target.funs m i = some te →
      se.signature = ⟨a, captures.length⟩ → te.signature = ⟨a, captures.length⟩ →
      FrameAgreement layout ⟨⟨m, se.pc⟩, fun reg => (args ++ captures)[reg]?, [], none⟩
        ⟨⟨m, te.pc⟩, fun reg => (args ++ captures)[reg]?, [], none⟩ →
      List.Forall₂ (ContinuationAgreement layout) (callStack s sm) (callStack t tm) →
      Site runtime source target layout s t
  | importCall {m n sp tp : Nat} {sa ta : List Operand} {sm tm : CallMode} {args : List FullVal} :
      codeAt source s = some (.control (.callImport m n sa sm)) →
      codeAt target t = some (.control (.callImport m n ta tm)) →
      List.Forall₂ (OperandAgreement (layout.slots s.frame.point t.frame.point)) sa ta →
      ta.mapM (Operand.read t.frame.regs) = some args →
      runtime.isApply m n args.length = false →
      source.exports m n args.length = .function sp → target.exports m n args.length = .function tp →
      FrameAgreement layout ⟨⟨m, sp⟩, fun reg => args[reg]?, [], none⟩
        ⟨⟨m, tp⟩, fun reg => args[reg]?, [], none⟩ →
      List.Forall₂ (ContinuationAgreement layout) (callStack s sm) (callStack t tm) →
      Site runtime source target layout s t
  | builtin {m n sd td : Nat} {sa ta : List Operand} {args : List FullVal} :
      codeAt source s = some (.control (.callImport m n sa (.keep sd))) →
      codeAt target t = some (.control (.callImport m n ta (.keep td))) →
      List.Forall₂ (OperandAgreement (layout.slots s.frame.point t.frame.point)) sa ta →
      ta.mapM (Operand.read t.frame.regs) = some args →
      runtime.isApply m n args.length = false →
      source.exports m n args.length = .builtin → target.exports m n args.length = .builtin →
      s.currentModule = t.currentModule → layout.points s.advance.frame.point t.advance.frame.point →
      Registers (layout.slots s.advance.frame.point t.advance.frame.point) s.frame.regs t.frame.regs →
      layout.slots s.advance.frame.point t.advance.frame.point sd = some td →
      Site runtime source target layout s t
  | primitive {before after : PrimBlock} {args results : List FullVal} {first last : Trace}
      {sourceProcess targetProcess : Process World} {written : RegFile} :
      codeAt source s = some (.prim before) → codeAt target t = some (.prim after) →
      List.Forall₂ (OperandAgreement (layout.slots s.frame.point t.frame.point)) before.args after.args →
      after.args.mapM (Operand.read t.frame.regs) = some args →
      before.op.eval runtime s.currentModule s.process args = .values results sourceProcess first →
      after.op.eval runtime t.currentModule t.process args = .values results targetProcess last →
      eraseInternalEvents first = eraseInternalEvents last → SameProcess sourceProcess targetProcess →
      layout.points s.advance.frame.point t.advance.frame.point →
      Registers (layout.slots s.advance.frame.point t.advance.frame.point) s.frame.regs t.frame.regs →
      List.Forall₂ (fun l r => layout.slots s.advance.frame.point t.advance.frame.point l = some r)
        before.replacements after.replacements →
      t.frame.regs.writeMany after.replacements results = some written →
      Site runtime source target layout s t
  | raisePrimitive {before after : PrimBlock} {args : List FullVal} {first last : Trace} {exc : Exception}
      {sp tp : Process World} :
      codeAt source s = some (.prim before) → codeAt target t = some (.prim after) →
      List.Forall₂ (OperandAgreement (layout.slots s.frame.point t.frame.point)) before.args after.args →
      after.args.mapM (Operand.read t.frame.regs) = some args →
      before.op.eval runtime s.currentModule s.process args = .failed exc sp first →
      after.op.eval runtime t.currentModule t.process args = .failed exc tp last →
      before.failBlock = none → after.failBlock = none → eraseInternalEvents first = eraseInternalEvents last →
      Site runtime source target layout s t
  | guard {before after : PrimBlock} {args : List FullVal} {first last : Trace} {exc : Exception}
      {sp tp : Process World} {sourcePc targetPc : Nat} :
      codeAt source s = some (.prim before) → codeAt target t = some (.prim after) →
      List.Forall₂ (OperandAgreement (layout.slots s.frame.point t.frame.point)) before.args after.args →
      after.args.mapM (Operand.read t.frame.regs) = some args →
      before.op.eval runtime s.currentModule s.process args = .failed exc sp first →
      after.op.eval runtime t.currentModule t.process args = .failed exc tp last →
      before.failBlock = some sourcePc → after.failBlock = some targetPc →
      eraseInternalEvents first = eraseInternalEvents last → SameProcess sp tp →
      layout.points (s.atPc sourcePc).frame.point (t.atPc targetPc).frame.point →
      Registers (layout.slots (s.atPc sourcePc).frame.point (t.atPc targetPc).frame.point)
        s.frame.regs t.frame.regs →
      Site runtime source target layout s t
  | conditional {sourceCond targetCond : Operand} {sy sn ty tn : Edge} {choose : Bool}
      {read : List (Nat × FullVal)} :
      codeAt source s = some (.control (.condBr sourceCond sy sn)) →
      codeAt target t = some (.control (.condBr targetCond ty tn)) →
      OperandAgreement (layout.slots s.frame.point t.frame.point) sourceCond targetCond →
      targetCond.read t.frame.regs = some (.bool choose) →
      (let left := if choose then sy else sn
       let right := if choose then ty else tn
       let src := (s.atPc left.target).frame.point
       let dst := (t.atPc right.target).frame.point
       readArguments t.frame.regs right.arguments = some read ∧
       List.Forall₂ (fun a b => layout.slots src dst a.1 = some b.1 ∧
         OperandAgreement (layout.slots s.frame.point t.frame.point) a.2 b.2)
         left.arguments right.arguments ∧
       layout.points src dst ∧ Registers (layout.slots src dst) s.frame.regs t.frame.regs) →
      Site runtime source target layout s t

/-- A constant load needs only code placement and the relocated destination.
Its operand, result, process state and trace follow from the instruction. -/
theorem Site.constant_move {runtime : Runtime World} {source target : Program} {layout : Relocation}
    {s t : State World} {value : FullVal} {left right : Nat}
    (related : StateAgreement layout s t)
    (before : codeAt source s = some (.prim ⟨.move, [.constant value], [left], none⟩))
    (after : codeAt target t = some (.prim ⟨.move, [.constant value], [right], none⟩))
    (advanced : layout.points s.advance.frame.point t.advance.frame.point)
    (preserved : Registers (layout.slots s.advance.frame.point t.advance.frame.point)
      s.frame.regs t.frame.regs)
    (destination : layout.slots s.advance.frame.point t.advance.frame.point left = some right) :
    Site runtime source target layout s t :=
  .primitive (args := [value]) (results := [value]) (first := []) (last := [])
    before after (.cons (.constant value) .nil) rfl rfl rfl rfl related.process advanced preserved
    (.cons destination .nil) rfl

theorem Site.match_step {runtime : Runtime World} {source target : Program} {layout : Relocation}
    {s t : State World} (site : Site runtime source target layout s t)
    (related : StateAgreement layout s t) :
    MatchStep (FullSsa.step runtime source) (StateAgreement layout) s
      (FullSsa.step runtime target t) := by
  cases site with
  | missing absent =>
    change MatchStep _ _ s (match codeAt target t with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime target t block)
    simp only [absent, MatchStep]
  | returns before after operands => exact return_match runtime source target related operands before after
  | reductions before after advance regs =>
    exact check_reductions_match runtime source target related _ _ before after advance regs
  | localCall before after operands entry saved =>
    exact local_call_match runtime source target related operands before after entry saved
  | closureCall before after funCorresponds operands funRead argRead arity sf tf ss ts entry saved =>
    exact closure_call_match runtime source target related before after funCorresponds operands funRead argRead
      arity sf tf ss ts entry saved
  | importCall before after operands args notApply sourceExport targetExport entry saved =>
    exact import_call_match runtime source target related before after operands args notApply
      sourceExport targetExport entry saved
  | builtin before after operands args notApply sourceExport targetExport caller pc regs destinations =>
    exact builtin_match runtime source target related before after operands args notApply sourceExport
      targetExport caller pc regs destinations
  | primitive before after operands read evaluated projected events process pc regs defs written =>
    exact primitive_match runtime source target related before after operands read evaluated projected
      events process pc regs defs written
  | raisePrimitive before after operands read evaluated projected sourceEdge targetEdge events =>
    exact primitive_raise_match runtime source target related before after operands read evaluated projected
      sourceEdge targetEdge events
  | guard before after operands read evaluated projected sourceEdge targetEdge events effects landed regs =>
    exact primitive_guard_match runtime source target related before after operands read evaluated projected
      sourceEdge targetEdge events effects landed regs
  | conditional before after test selected edge =>
    obtain ⟨read, bindings, landed, regs⟩ := edge
    exact conditional_jump_match runtime source target related before after test selected read bindings landed regs

end BeamcProofs.Opt.Extracted.ProgramSimulation
