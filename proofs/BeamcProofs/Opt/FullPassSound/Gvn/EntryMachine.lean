import BeamcProofs.Opt.FullPassSound.Gvn.WholeExecution
/-
  Every activation at one point receives its arguments.

  Fix a point and a count. On every reachable state, a frame at the point
  has its registers below the count defined, and no saved caller resumes
  there. It suffices that each way into the point supplies them: an export
  or a closure that enters it takes at least that many arguments, a direct
  call to it passes that many, every local edge into it writes those
  registers, and no instruction continues into it. Reachable states of the
  reference lowering have no handlers, so an exception never resumes a
  frame.
-/

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Spec FullMachine FullSsa

variable {World : Type} (point : Point) (arity : Nat)

/-- A frame at the point has its registers below the arity defined, and no
saved caller resumes at the point. -/
def EntryFilled (state : State World) : Prop :=
  (state.frame.point = point → ∀ k < arity, (state.frame.regs k).isSome) ∧
    ∀ saved ∈ state.stack, saved.frame.point ≠ point

def EntryFilledResult : TracedStep (State World) → Prop
  | .next _ state | .blocked _ state => EntryFilled point arity state
  | .done .. | .stuck => True

/-- Every export that enters the point takes at least the arity. -/
def ExportsFill (exports : Exports) : Prop :=
  ∀ m n count pc, exports m n count = .function pc → (⟨m, pc⟩ : Point) = point → arity ≤ count

/-- Every closure entry at the point takes at least the arity, counting
its captures. -/
def ClosuresFill (funs : FunEntries) : Prop :=
  ∀ m index entry, funs m index = some entry → (⟨m, entry.pc⟩ : Point) = point →
    arity ≤ entry.signature.arity + entry.signature.captures

/-- The code at one PC enters the point only with the registers below the
arity: its local edges into the point write them, its direct calls to the
point pass enough arguments, and it does not continue into the point. -/
structure CodeFills (m pc : Nat) (block : Block) : Prop where
  edges : ∀ next writes, (next, writes) ∈ referenceSuccessors pc block →
    (⟨m, next⟩ : Point) = point → ∀ k < arity, k ∈ writes
  resume : ∀ writes, (pc + 1, writes) ∈ referenceSuccessors pc block → (⟨m, pc + 1⟩ : Point) ≠ point
  direct : ∀ {target args mode}, (block = .control (.callDirect target args mode) ∨
      ∃ params, block = .control (.callWorker target params args mode)) →
    (⟨m, target⟩ : Point) = point → arity ≤ args.length

variable {point arity}

theorem EntryFilledResult.prepend {step : TracedStep (State World)}
    (filled : EntryFilledResult point arity step) (trace : Trace) :
    EntryFilledResult point arity (step.prepend trace) := by
  cases step <;> exact filled

private theorem fills_raise {state : State World} (empty : NoReferenceHandlers state) (exception : Exception) :
    EntryFilledResult point arity (state.raise exception) := by
  unfold State.raise
  rw [unwind_empty_handlers _ _ empty.1 empty.2]
  trivial

private theorem fills_enter {state : State World} (saved : ∀ c ∈ state.stack, c.frame.point ≠ point)
    {target : Point} {args : List FullVal} {mode : CallMode}
    (resumes : mode ≠ .tail → state.advance.frame.point ≠ point)
    (enough : target = point → arity ≤ args.length) :
    EntryFilledResult point arity (enterCall state target args mode) := by
  have entered : target = point → ∀ k < arity, ((fun reg => args[reg]?) k).isSome := by
    intro at_ k below
    have := enough at_
    simp only [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le below this), Option.isSome_some]
  cases mode with
  | tail => exact ⟨entered, saved⟩
  | keep dst =>
    refine ⟨entered, fun c member => ?_⟩
    rcases List.mem_cons.mp member with rfl | later
    · exact resumes (by simp)
    · exact saved c later
  | keepMany dsts =>
    refine ⟨entered, fun c member => ?_⟩
    rcases List.mem_cons.mp member with rfl | later
    · exact resumes (by simp)
    · exact saved c later

private theorem fills_return {state : State World} (saved : ∀ c ∈ state.stack, c.frame.point ≠ point)
    (values : List FullVal) : EntryFilledResult point arity (returnValues state values) := by
  unfold returnValues
  cases stack : state.stack with
  | nil => simp only; split <;> trivial
  | cons caller rest =>
    simp only
    split
    · rw [stack] at saved
      exact ⟨fun at_ => (saved caller List.mem_cons_self at_).elim,
        fun c member => saved c (List.mem_cons_of_mem _ member)⟩
    · trivial

local elab "machineHelper%" helper:ident : term => do
  let moduleName := `BeamcProofs.Spec.FullMachine
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))

private abbrev returnCallImpl {World : Type} := @BeamcProofs.Spec.FullMachine.returnCall World

private theorem fills_returnCall {state : State World} (saved : ∀ c ∈ state.stack, c.frame.point ≠ point)
    {mode : CallMode} (resumes : mode ≠ .tail → state.advance.frame.point ≠ point) (value : FullVal) :
    EntryFilledResult point arity (returnCallImpl state mode value) := by
  cases mode with
  | tail => exact fills_return saved [value]
  | keep dst => exact ⟨fun at_ => (resumes (by simp) at_).elim, saved⟩
  | keepMany dsts =>
    cases dsts with
    | nil => trivial
    | cons dst rest =>
      cases rest with
      | nil => exact ⟨fun at_ => (resumes (by simp) at_).elim, saved⟩
      | cons _ _ => trivial

private theorem fills_invokeResolved {runtime : Runtime World} {exports : Exports} {state : State World}
    (empty : NoReferenceHandlers state) (saved : ∀ c ∈ state.stack, c.frame.point ≠ point)
    {mode : CallMode} (resumes : mode ≠ .tail → state.advance.frame.point ≠ point)
    (exported : ExportsFill point arity exports) (m n : Nat) (args : List FullVal) :
    EntryFilledResult point arity (invokeResolved runtime exports state m n args mode) := by
  unfold invokeResolved
  split
  · rename_i pc found
    exact fills_enter saved resumes (exported _ _ _ _ found)
  · cases runtime.callBif state.process state.currentModule m n args with
    | mk outcome rest =>
      cases rest with
      | mk process event =>
        cases outcome
        · exact (fills_returnCall (state := { state with process }) saved resumes _).prepend _
        · exact (fills_raise (state := { state with process }) empty _).prepend _
  · exact fills_raise empty _

private theorem fills_enterLocalFun {runtime : Runtime World} {funs : FunEntries} {state : State World}
    (empty : NoReferenceHandlers state) (saved : ∀ c ∈ state.stack, c.frame.point ≠ point)
    {mode : CallMode} (resumes : mode ≠ .tail → state.advance.frame.point ≠ point)
    (closures : ClosuresFill point arity funs) (funVal : FullVal) (m index count : Nat)
    (captures args : List FullVal) :
    EntryFilledResult point arity (enterLocalFun runtime funs state funVal m index count captures args mode) := by
  unfold enterLocalFun
  split
  · exact fills_raise empty _
  · rename_i counted
    split
    · rename_i entry found
      split
      · rename_i signature
        refine fills_enter saved resumes fun at_ => ?_
        have bound := closures _ _ _ found at_
        rw [signature] at bound
        simp only [List.length_append] at bound ⊢
        have : args.length = count := not_not.mp counted
        omega
      · exact fills_raise empty _
    · exact fills_raise empty _

private theorem fills_invoke {runtime : Runtime World} {exports : Exports} {funs : FunEntries}
    {state : State World}
    (empty : NoReferenceHandlers state) (saved : ∀ c ∈ state.stack, c.frame.point ≠ point)
    {mode : CallMode} (resumes : mode ≠ .tail → state.advance.frame.point ≠ point)
    (exported : ExportsFill point arity exports) (closures : ClosuresFill point arity funs)
    (m n : Nat) (args : List FullVal) :
    EntryFilledResult point arity (invokeExport runtime exports funs state m n args mode) := by
  unfold invokeExport
  split
  · cases unwrapApply runtime m n args with
    | call m' f' xs evs cost =>
      exact ((fills_invokeResolved (state := (state.charge runtime cost).2) empty saved resumes
        exported _ _ _).prepend _).prepend _
    | localFun funVal m' i a captures xs evs cost =>
      exact ((fills_enterLocalFun (state := (state.charge runtime cost).2) empty saved resumes
        closures _ _ _ _ _ _).prepend _).prepend _
    | raise exc evs cost =>
      exact ((fills_raise (state := (state.charge runtime cost).2) empty _).prepend _).prepend _
  · exact fills_invokeResolved empty saved resumes exported _ _ _

private theorem fills_callFun {runtime : Runtime World} {exports : Exports} {funs : FunEntries}
    {state : State World} (empty : NoReferenceHandlers state)
    (saved : ∀ c ∈ state.stack, c.frame.point ≠ point)
    {mode : CallMode} (resumes : mode ≠ .tail → state.advance.frame.point ≠ point)
    (exported : ExportsFill point arity exports) (closures : ClosuresFill point arity funs)
    (closure : FullVal) (args : List FullVal) :
    EntryFilledResult point arity (callFun runtime exports funs state closure args mode) := by
  unfold callFun
  apply EntryFilledResult.prepend
  split
  · rename_i target captures
    apply EntryFilledResult.prepend
    split
    · rename_i m index count
      split
      · exact fills_raise (state := (state.charge runtime 1).2) empty _
      · rename_i counted
        split
        · rename_i entry found
          split
          · rename_i signature
            refine fills_enter (state := (state.charge runtime 1).2) saved resumes fun at_ => ?_
            have bound := closures _ _ _ found at_
            rw [signature] at bound
            simp only [List.length_append] at bound ⊢
            have : args.length = count := not_not.mp counted
            omega
          · exact fills_raise (state := (state.charge runtime 1).2) empty _
        · exact fills_raise (state := (state.charge runtime 1).2) empty _
    · split
      · exact fills_invoke (state := (state.charge runtime 1).2) empty saved resumes exported closures _ _ _
      · exact fills_raise (state := (state.charge runtime 1).2) empty _
    · exact fills_raise (state := (state.charge runtime 1).2) empty _
  · exact fills_raise (state := (state.charge runtime 1).2) empty _

private theorem fills_apply {runtime : Runtime World} {exports : Exports} {funs : FunEntries}
    {state : State World}
    (empty : NoReferenceHandlers state) (saved : ∀ c ∈ state.stack, c.frame.point ≠ point)
    {mode : CallMode} (resumes : mode ≠ .tail → state.advance.frame.point ≠ point)
    (exported : ExportsFill point arity exports) (closures : ClosuresFill point arity funs)
    (m n : FullVal) (args : List FullVal) :
    EntryFilledResult point arity (FullMachine.apply runtime exports funs state m n args mode) := by
  unfold FullMachine.apply
  apply EntryFilledResult.prepend
  split
  · exact (fills_invoke (state := (state.charge runtime 1).2) empty saved resumes exported closures _ _ _).prepend _
  · exact fills_raise (state := (state.charge runtime 1).2) empty _

theorem operands_read_count {regs : RegFile} {operands : List Operand} {values : List FullVal}
    (reads : operands.mapM (Operand.read regs) = some values) : values.length = operands.length := by
  induction operands generalizing values with
  | nil => simp at reads; subst reads; rfl
  | cons operand rest ih =>
    cases head : operand.read regs with
    | none => simp [List.mapM_cons, head] at reads
    | some value =>
      cases tail : rest.mapM (Operand.read regs) with
      | none => simp [List.mapM_cons, head, tail] at reads
      | some more =>
        simp [List.mapM_cons, head, tail] at reads
        subst values
        simp [ih tail]

/-- A call that keeps its caller continues at the next PC. -/
theorem call_continues (pc : Nat) {mode : CallMode} (kept : mode ≠ .tail) {term : Term}
    (call : ∀ writes, (pc + 1, writes) ∈ controlSuccessors pc [] term ↔
      (pc + 1, writes) ∈ controlSuccessors pc [] (.callDirect 0 [] mode)) :
    ∃ writes, (pc + 1, writes) ∈ referenceSuccessors pc (.control term) := by
  cases mode with
  | tail => exact (kept rfl).elim
  | keep dst => exact ⟨[dst], (call _).mpr List.mem_cons_self⟩
  | keepMany dsts => exact ⟨dsts, (call _).mpr List.mem_cons_self⟩

private theorem local_filled {runtime : Runtime World} {program : Program} {before after : State World}
    {block : Block} {trace : Trace}
    (found : (program.blocks before.currentModule)[before.frame.point.pc]? = some block)
    (shape : ReferenceBlock block)
    (isLocal : ssaLocalBlock block = true)
    (facts : CodeFills point arity before.currentModule before.frame.point.pc block)
    (filled : EntryFilled point arity before) (empty : NoReferenceHandlers before)
    (takes : FullSsa.step runtime program before = .next trace after)
    (same : before.stack = after.stack ∧ before.currentModule = after.currentModule) :
    EntryFilled point arity after := by
  have localStep : ssaLocalStep runtime program before = .next trace after :=
    scopedStep_next.mpr ⟨takes, by simpa only [ssaLocalPoint, found, Option.any_some] using isLocal, same⟩
  obtain ⟨writes, edge, effect⟩ := FunctionCfg.ofProgram_step runtime program before.currentModule 0 0 []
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
  refine ⟨fun at_ k below => ?_, same.1 ▸ filled.2⟩
  have atPoint : (⟨before.currentModule, after.frame.point.pc⟩ : Point) = point := by
    rw [same.2]; exact at_
  obtain ⟨value, defined⟩ := effect.defined k (facts.edges _ _ member atPoint k below)
  simp [defined]

/-- One machine step keeps every entry at the point filled. -/
theorem EntryFilled.step {runtime : Runtime World} {program : Program}
    (exported : ExportsFill point arity program.exports) (closures : ClosuresFill point arity program.funs)
    (code : ∀ (m pc : Nat) block, (program.blocks m)[pc]? = some block → CodeFills point arity m pc block)
    (shapes : ∀ (m pc : Nat) block, (program.blocks m)[pc]? = some block → ReferenceBlock block)
    {before : State World} (filled : EntryFilled point arity before) (empty : NoReferenceHandlers before) :
    EntryFilledResult point arity (FullSsa.step runtime program before) := by
  have local_result (block : Block) (found : (program.blocks before.currentModule)[before.frame.point.pc]? =
      some block) (isLocal : ssaLocalBlock block = true)
      (result : LocalResult before (exec runtime program before block)) :
      EntryFilledResult point arity (exec runtime program before block) := by
    cases taken : exec runtime program before block with
    | next trace after =>
      rw [taken] at result
      exact local_filled found (shapes _ _ _ found) isLocal (code _ _ _ found) filled empty
        (by rw [FullSsa.step, found]; exact taken) result
    | blocked => rw [taken] at result; exact result.elim
    | done | stuck => trivial
  unfold FullSsa.step
  split
  · trivial
  · rename_i block found
    have facts := code _ _ _ found
    have shape := shapes _ _ _ found
    have saved := filled.2
    have resumes {mode : CallMode} {term : Term}
        (call : ∀ writes, (before.frame.point.pc + 1, writes) ∈ controlSuccessors before.frame.point.pc [] term ↔
          (before.frame.point.pc + 1, writes) ∈ controlSuccessors before.frame.point.pc [] (.callDirect 0 [] mode))
        (at_ : block = .control term) : mode ≠ .tail → before.advance.frame.point ≠ point := by
      intro kept
      obtain ⟨writes, member⟩ := call_continues before.frame.point.pc kept call
      rw [← at_] at member
      exact facts.resume writes member
    cases block with
    | ext _ => exact False.elim shape
    | prim body => exact local_result _ found rfl (local_primitive runtime before empty body)
    | control term =>
      cases term
      case condBr condition yes no =>
        exact local_result _ found rfl (local_conditional runtime program before condition yes no)
      case checkReductions cost =>
        refine ⟨fun at_ => (facts.resume [] ?_ at_).elim, saved⟩
        exact List.mem_cons_self
      case callDirect target operands mode =>
        simp only [exec, execTerm]
        split
        · rename_i values reads
          unfold callLocal
          apply EntryFilledResult.prepend
          refine fills_enter (state := (before.charge runtime 1).2) saved
            (resumes (term := .callDirect target operands mode) (fun _ => Iff.rfl) rfl) fun at_ => ?_
          rw [operands_read_count reads]
          exact facts.direct (.inl rfl) at_
        · trivial
      case callWorker target params operands mode =>
        simp only [exec, execTerm]
        split
        · rename_i values reads
          split
          · unfold callLocal
            apply EntryFilledResult.prepend
            refine fills_enter (state := (before.charge runtime 1).2) saved
              (resumes (term := .callWorker target params operands mode) (fun _ => Iff.rfl) rfl) fun at_ => ?_
            rw [operands_read_count reads]
            exact facts.direct (.inr ⟨params, rfl⟩) at_
          · trivial
        · trivial
      case callImport m n operands mode =>
        simp only [exec, execTerm]
        split
        · unfold callExt
          exact (fills_invoke (state := (before.charge runtime 1).2) empty saved
            (resumes (term := .callImport m n operands mode) (fun _ => Iff.rfl) rfl) exported closures _ _ _).prepend _
        · trivial
      case callClosure target operands mode =>
        simp only [exec, execTerm]
        split
        · exact fills_callFun empty saved (resumes (term := .callClosure target operands mode) (fun _ => Iff.rfl) rfl) exported closures _ _
        · trivial
      case callApply m n operands mode =>
        simp only [exec, execTerm]
        split
        · exact fills_apply empty saved (resumes (term := .callApply m n operands mode) (fun _ => Iff.rfl) rfl) exported closures _ _ _
        · trivial
      case ret operand =>
        simp only [exec, execTerm]
        split
        · exact fills_return saved _
        · trivial
      case retMany operands =>
        simp only [exec, execTerm]
        split
        · exact fills_return saved _
        · trivial
      all_goals exact shape.elim

/-- **Entries at the point are filled.** On every reachable state of a
program whose code and tables enter the point only with the arity, a frame
at the point has its registers below the arity defined. -/
theorem entry_filled {runtime : Runtime World} {program : Program}
    (exported : ExportsFill point arity program.exports) (closures : ClosuresFill point arity program.funs)
    (code : ∀ (m pc : Nat) block, (program.blocks m)[pc]? = some block → CodeFills point arity m pc block)
    (shapes : ∀ (m pc : Nat) block, (program.blocks m)[pc]? = some block → ReferenceBlock block)
    (handlers : ∀ state, ProgramReachable runtime program state → NoReferenceHandlers state)
    {state : State World} (reachable : ProgramReachable runtime program state) :
    EntryFilled point arity state := by
  induction reachable with
  | entry call process start valid found =>
    refine ⟨fun at_ k below => ?_, by simp [State.initial]⟩
    unfold ExportedCall.entry at found
    split at found
    · split at found
      · rename_i pc resolved
        cases Option.some.inj found
        have := exported _ _ _ _ resolved at_
        simp only [State.initial, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le below this), Option.isSome_some]
      · cases found
    · cases found
  | next before taken ih =>
    have result := EntryFilled.step (runtime := runtime) exported closures code shapes ih (handlers _ before)
    rw [taken] at result
    exact result
  | blocked before taken ih =>
    have result := EntryFilled.step (runtime := runtime) exported closures code shapes ih (handlers _ before)
    rw [taken] at result
    exact result

end BeamcProofs.Opt.FullPassSound.Gvn
