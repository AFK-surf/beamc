/-
L1 (stage 101, Route B): **where a reference program's steps land.**

Fix a set `Bad` of points. On every reachable state of a reference-shaped program no saved
caller resumes in `Bad`, and a step lands on the next row of its point or outside `Bad`. It
suffices that each way into a point avoids `Bad`: exports and closures enter outside `Bad`, a
direct call targets a point outside `Bad`, a local edge goes to the next row or outside `Bad`,
and a control row's next row (where a kept call resumes) is outside `Bad`. Reachable states
of the reference lowering have no handlers, so an exception never resumes a frame.

The template is `Gvn.EntryMachine` (`EntryFilled`), with the point set in place of one point.
-/
import BeamcProofs.Opt.FullPassSound.Gvn.EntryMachine

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.EntryMachine

open BeamcProofs.Spec BeamcProofs.Spec.FullMachine BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.FullPassSound BeamcProofs.Opt.FullPassSound.Gvn

variable {World : Type} (Bad : FullMachine.Point → Prop)

/-- No saved caller resumes in `Bad`. -/
def StackOk (s : State World) : Prop := ∀ saved ∈ s.stack, ¬ Bad saved.frame.point

/-- `after` is at `next` (the next row of the stepping state) or outside `Bad`. -/
def Moved (next : FullMachine.Point) (after : State World) : Prop :=
  after.frame.point = next ∨ ¬ Bad after.frame.point

def OkResult (next : FullMachine.Point) : TracedStep (State World) → Prop
  | .next _ s | .blocked _ s => StackOk Bad s ∧ Moved Bad next s
  | .done .. | .stuck => True

def ExportsOk (exports : Exports) : Prop :=
  ∀ m n count pc, exports m n count = .function pc → ¬ Bad ⟨m, pc⟩

def ClosuresOk (funs : FunEntries) : Prop :=
  ∀ m index entry, funs m index = some entry → ¬ Bad ⟨m, entry.pc⟩

/-- The code at one PC enters `Bad` only by falling through. -/
structure CodeOk (m pc : Nat) (block : Block) : Prop where
  edges : ∀ next writes, (next, writes) ∈ referenceSuccessors pc block → next = pc + 1 ∨ ¬ Bad ⟨m, next⟩
  resume : ∀ term, block = .control term → ¬ Bad ⟨m, pc + 1⟩
  direct : ∀ {target args mode}, (block = .control (.callDirect target args mode) ∨
      ∃ params, block = .control (.callWorker target params args mode)) → ¬ Bad ⟨m, target⟩

variable {Bad}

theorem OkResult.prepend {next : FullMachine.Point} {step : TracedStep (State World)}
    (ok : OkResult Bad next step) (trace : Trace) : OkResult Bad next (step.prepend trace) := by
  cases step <;> exact ok

private theorem ok_raise {next : FullMachine.Point} {state : State World} (empty : NoReferenceHandlers state)
    (exception : Exception) : OkResult Bad next (state.raise exception) := by
  unfold State.raise
  rw [unwind_empty_handlers _ _ empty.1 empty.2]
  trivial

private theorem ok_enter {next : FullMachine.Point} {state : State World} (saved : StackOk Bad state)
    {target : FullMachine.Point} {args : List FullVal} {mode : CallMode}
    (resumes : ¬ Bad state.advance.frame.point) (safe : ¬ Bad target) :
    OkResult Bad next (enterCall state target args mode) := by
  cases mode with
  | tail => exact ⟨saved, .inr safe⟩
  | keep dst =>
    refine ⟨fun c member => ?_, .inr safe⟩
    rcases List.mem_cons.mp member with rfl | later
    · exact resumes
    · exact saved c later
  | keepMany dsts =>
    refine ⟨fun c member => ?_, .inr safe⟩
    rcases List.mem_cons.mp member with rfl | later
    · exact resumes
    · exact saved c later

private theorem ok_return {next : FullMachine.Point} {state : State World} (saved : StackOk Bad state)
    (values : List FullVal) : OkResult Bad next (returnValues state values) := by
  unfold returnValues
  cases stack : state.stack with
  | nil => simp only; split <;> trivial
  | cons caller rest =>
    simp only
    split
    · have saved' : ∀ c ∈ caller :: rest, ¬ Bad c.frame.point := by rw [← stack]; exact saved
      exact ⟨fun c member => saved' c (List.mem_cons_of_mem _ member), .inr (saved' caller List.mem_cons_self)⟩
    · trivial

private abbrev returnCallImpl {World : Type} := @BeamcProofs.Spec.FullMachine.returnCall World

private theorem ok_returnCall {next : FullMachine.Point} {state : State World} (saved : StackOk Bad state)
    (adv : state.advance.frame.point = next) (mode : CallMode) (value : FullVal) :
    OkResult Bad next (returnCallImpl state mode value) := by
  cases mode with
  | tail => exact ok_return saved [value]
  | keep dst => exact ⟨saved, .inl adv⟩
  | keepMany dsts =>
    cases dsts with
    | nil => trivial
    | cons dst rest =>
      cases rest with
      | nil => exact ⟨saved, .inl adv⟩
      | cons _ _ => trivial

private theorem ok_resolved {next : FullMachine.Point} {runtime : Runtime World} {exports : Exports} {state : State World}
    (empty : NoReferenceHandlers state) (saved : StackOk Bad state)
    (resumes : ¬ Bad state.advance.frame.point) (adv : state.advance.frame.point = next)
    (exported : ExportsOk Bad exports) (m n : Nat) (args : List FullVal) (mode : CallMode) :
    OkResult Bad next (invokeResolved runtime exports state m n args mode) := by
  unfold invokeResolved
  split
  · rename_i pc found
    exact ok_enter saved resumes (exported _ _ _ _ found)
  · cases runtime.callBif state.process state.currentModule m n args with
    | mk outcome rest =>
      cases rest with
      | mk process event =>
        cases outcome
        · exact (ok_returnCall (state := { state with process }) saved adv _ _).prepend _
        · exact (ok_raise (state := { state with process }) empty _).prepend _
  · exact ok_raise empty _

private theorem ok_invoke {next : FullMachine.Point} {runtime : Runtime World} {exports : Exports}
    {funs : FunEntries} {state : State World}
    (empty : NoReferenceHandlers state) (saved : StackOk Bad state)
    (resumes : ¬ Bad state.advance.frame.point) (adv : state.advance.frame.point = next)
    (exported : ExportsOk Bad exports) (closures : ClosuresOk Bad funs) (m n : Nat) (args : List FullVal)
    (mode : CallMode) :
    OkResult Bad next (invokeExport runtime exports funs state m n args mode) := by
  unfold invokeExport
  split
  · split
    · rename_i cost _
      dsimp only
      exact ((ok_resolved (state := (state.charge runtime cost).2) empty saved resumes adv exported
        _ _ _ _).prepend _).prepend _
    · rename_i funVal m' index arity captures xs evs cost _
      dsimp only
      apply OkResult.prepend
      apply OkResult.prepend
      unfold enterLocalFun
      split
      · exact ok_raise (state := (state.charge runtime cost).2) empty _
      · split
        · rename_i entry found
          split
          · exact ok_enter (state := (state.charge runtime cost).2) saved resumes (closures _ _ _ found)
          · exact ok_raise (state := (state.charge runtime cost).2) empty _
        · exact ok_raise (state := (state.charge runtime cost).2) empty _
    · rename_i exc evs cost _
      dsimp only
      exact ((ok_raise (state := (state.charge runtime cost).2) empty _).prepend _).prepend _
  · exact ok_resolved empty saved resumes adv exported _ _ _ _

private theorem ok_callFun {next : FullMachine.Point} {runtime : Runtime World} {exports : Exports} {funs : FunEntries}
    {state : State World} (empty : NoReferenceHandlers state) (saved : StackOk Bad state)
    (resumes : ¬ Bad state.advance.frame.point) (adv : state.advance.frame.point = next)
    (exported : ExportsOk Bad exports) (closures : ClosuresOk Bad funs)
    (closure : FullVal) (args : List FullVal) (mode : CallMode) :
    OkResult Bad next (callFun runtime exports funs state closure args mode) := by
  unfold callFun
  apply OkResult.prepend
  split
  · rename_i target captures
    apply OkResult.prepend
    split
    · rename_i m index count
      split
      · exact ok_raise (state := (state.charge runtime 1).2) empty _
      · split
        · rename_i entry found
          split
          · exact ok_enter (state := (state.charge runtime 1).2) saved resumes (closures _ _ _ found)
          · exact ok_raise (state := (state.charge runtime 1).2) empty _
        · exact ok_raise (state := (state.charge runtime 1).2) empty _
    · split
      · exact ok_invoke (state := (state.charge runtime 1).2) empty saved resumes adv exported closures _ _ _ _
      · exact ok_raise (state := (state.charge runtime 1).2) empty _
    · exact ok_raise (state := (state.charge runtime 1).2) empty _
  · exact ok_raise (state := (state.charge runtime 1).2) empty _

private theorem ok_apply {next : FullMachine.Point} {runtime : Runtime World} {exports : Exports}
    {funs : FunEntries} {state : State World}
    (empty : NoReferenceHandlers state) (saved : StackOk Bad state)
    (resumes : ¬ Bad state.advance.frame.point) (adv : state.advance.frame.point = next)
    (exported : ExportsOk Bad exports) (closures : ClosuresOk Bad funs) (m n : FullVal) (args : List FullVal)
    (mode : CallMode) :
    OkResult Bad next (FullMachine.apply runtime exports funs state m n args mode) := by
  unfold FullMachine.apply
  apply OkResult.prepend
  split
  · exact (ok_invoke (state := (state.charge runtime 1).2) empty saved resumes adv exported closures _ _ _ _).prepend _
  · exact ok_raise (state := (state.charge runtime 1).2) empty _

private theorem ok_local {runtime : Runtime World} {program : FullSsa.Program} {before after : State World}
    {block : Block} {trace : Trace}
    (found : (program.blocks before.currentModule)[before.frame.point.pc]? = some block)
    (shape : ReferenceBlock block)
    (isLocal : ssaLocalBlock block = true)
    (facts : CodeOk Bad before.currentModule before.frame.point.pc block)
    (saved : StackOk Bad before) (empty : NoReferenceHandlers before)
    (takes : FullSsa.step runtime program before = .next trace after)
    (same : before.stack = after.stack ∧ before.currentModule = after.currentModule) :
    StackOk Bad after ∧ Moved Bad before.advance.frame.point after := by
  have localStep : ssaLocalStep runtime program before = .next trace after :=
    scopedStep_next.mpr ⟨takes, by simpa only [ssaLocalPoint, found, Option.any_some] using isLocal, same⟩
  obtain ⟨writes, edge, _⟩ := FunctionCfg.ofProgram_step runtime program before.currentModule 0 0 []
    rfl (fun message flag peek => by rw [found] at peek; cases peek; exact shape)
    (fun handler member => by rw [empty.1] at member; cases member) localStep
  have member : (after.frame.point.pc, writes) ∈ referenceSuccessors before.frame.point.pc block := by
    change (_, _) ∈ (match (program.blocks before.currentModule)[before.frame.point.pc]? with
      | none => []
      | some (.prim body) => primitiveSuccessors before.frame.point.pc [] body
      | some (.control term) => controlSuccessors before.frame.point.pc [] term
      | some (.ext body) => extSuccessors before.frame.point.pc [] body) at edge
    rw [found] at edge
    cases block <;> exact edge
  refine ⟨fun c member => saved c (by rw [same.1]; exact member), ?_⟩
  have atPoint : after.frame.point = ⟨before.currentModule, after.frame.point.pc⟩ := by
    rw [same.2]; rfl
  rcases facts.edges _ _ member with fall | outside
  · left
    rw [atPoint, fall]
    rfl
  · right
    rw [atPoint]
    exact outside

/-- One machine step keeps saved callers outside `Bad` and lands on the next row or outside `Bad`. -/
theorem ok_step {runtime : Runtime World} {program : FullSsa.Program}
    (exported : ExportsOk Bad program.exports) (closures : ClosuresOk Bad program.funs)
    (code : ∀ (m pc : Nat) block, (program.blocks m)[pc]? = some block → CodeOk Bad m pc block)
    (shapes : ∀ (m pc : Nat) block, (program.blocks m)[pc]? = some block → ReferenceBlock block)
    {before : State World} (saved : StackOk Bad before) (empty : NoReferenceHandlers before) :
    OkResult Bad before.advance.frame.point (FullSsa.step runtime program before) := by
  have local_result (block : Block) (found : (program.blocks before.currentModule)[before.frame.point.pc]? =
      some block) (isLocal : ssaLocalBlock block = true)
      (result : LocalResult before (exec runtime program before block)) :
      OkResult Bad before.advance.frame.point (exec runtime program before block) := by
    cases taken : exec runtime program before block with
    | next trace after =>
      rw [taken] at result
      exact ok_local found (shapes _ _ _ found) isLocal (code _ _ _ found) saved empty
        (by rw [FullSsa.step, found]; exact taken) result
    | blocked => rw [taken] at result; exact result.elim
    | done | stuck => trivial
  unfold FullSsa.step
  split
  · trivial
  · rename_i block found
    have facts := code _ _ _ found
    have shape := shapes _ _ _ found
    have resumes {term : Term} (at_ : block = .control term) : ¬ Bad before.advance.frame.point :=
      facts.resume term at_
    cases block with
    | ext _ => exact False.elim shape
    | prim body => exact local_result _ found rfl (local_primitive runtime before empty body)
    | control term =>
      cases term
      case condBr condition yes no =>
        exact local_result _ found rfl (local_conditional runtime program before condition yes no)
      case checkReductions cost =>
        exact ⟨saved, .inl rfl⟩
      case callDirect target operands mode =>
        simp only [exec, execTerm]
        split
        · unfold callLocal
          apply OkResult.prepend
          exact ok_enter (state := (before.charge runtime 1).2) saved (resumes rfl)
            (facts.direct (.inl rfl))
        · trivial
      case callWorker target params operands mode =>
        simp only [exec, execTerm]
        split
        · split
          · unfold callLocal
            apply OkResult.prepend
            exact ok_enter (state := (before.charge runtime 1).2) saved (resumes rfl)
              (facts.direct (.inr ⟨params, rfl⟩))
          · trivial
        · trivial
      case callImport m n operands mode =>
        simp only [exec, execTerm]
        split
        · unfold callExt
          exact (ok_invoke (state := (before.charge runtime 1).2) empty saved (resumes rfl) rfl
            exported closures _ _ _ _).prepend _
        · trivial
      case callClosure target operands mode =>
        simp only [exec, execTerm]
        split
        · exact ok_callFun empty saved (resumes rfl) rfl exported closures _ _ _
        · trivial
      case callApply m n operands mode =>
        simp only [exec, execTerm]
        split
        · exact ok_apply empty saved (resumes rfl) rfl exported closures _ _ _ _
        · trivial
      case ret operand =>
        simp only [exec, execTerm]
        split
        · exact ok_return saved _
        · trivial
      case retMany operands =>
        simp only [exec, execTerm]
        split
        · exact ok_return saved _
        · trivial
      all_goals exact shape.elim

/-- **No saved caller resumes in `Bad`** on any reachable state. -/
theorem stack_ok {runtime : Runtime World} {program : FullSsa.Program}
    (exported : ExportsOk Bad program.exports) (closures : ClosuresOk Bad program.funs)
    (code : ∀ (m pc : Nat) block, (program.blocks m)[pc]? = some block → CodeOk Bad m pc block)
    (shapes : ∀ (m pc : Nat) block, (program.blocks m)[pc]? = some block → ReferenceBlock block)
    (handlers : ∀ state, ProgramReachable runtime program state → NoReferenceHandlers state)
    {state : State World} (reachable : ProgramReachable runtime program state) :
    StackOk Bad state := by
  induction reachable with
  | entry call process start valid found => simp [StackOk, State.initial]
  | next before taken ih =>
    have result := ok_step (runtime := runtime) exported closures code shapes ih (handlers _ before)
    rw [taken] at result
    exact result.1
  | blocked before taken ih =>
    have result := ok_step (runtime := runtime) exported closures code shapes ih (handlers _ before)
    rw [taken] at result
    exact result.1

/-- **A reachable step lands on the next row or outside `Bad`.** -/
theorem moved {runtime : Runtime World} {program : FullSsa.Program}
    (exported : ExportsOk Bad program.exports) (closures : ClosuresOk Bad program.funs)
    (code : ∀ (m pc : Nat) block, (program.blocks m)[pc]? = some block → CodeOk Bad m pc block)
    (shapes : ∀ (m pc : Nat) block, (program.blocks m)[pc]? = some block → ReferenceBlock block)
    (handlers : ∀ state, ProgramReachable runtime program state → NoReferenceHandlers state)
    {before after : State World} {trace : Trace} (reachable : ProgramReachable runtime program before)
    (taken : FullSsa.step runtime program before = .next trace after ∨
      FullSsa.step runtime program before = .blocked trace after) :
    Moved Bad before.advance.frame.point after := by
  have result := ok_step (runtime := runtime) exported closures code shapes
    (stack_ok exported closures code shapes handlers reachable) (handlers _ reachable)
  rcases taken with taken | taken <;> rw [taken] at result <;> exact result.2

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.EntryMachine
