import BeamcProofs.Opt.FullPassSound.Licm.Budget
/-
  Lockstep execution of sunk code under a register mask.

  Two states are related when their frames sit at related points, agree on
  the registers live at the second point, and carry no exception handler,
  and their processes are equal up to the reduction budget. One FullSsa step
  of the same code, whose control targets land at related points, takes such
  states to such states with the same observable trace, or ends both runs the
  same way. Registers that are not live may differ: the second run has not
  yet computed a moved box's result.
-/

namespace BeamcProofs.Opt.Extracted.SinkLock

open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open BeamcProofs.Opt.Extracted.ProgramSimulation (SameProcess)

open Lean Elab Tactic in
/-- Unfold the machine's private return of a call result. -/
local elab "unfold_return_call" : tactic => do
  let moduleName := `BeamcProofs.Spec.FullMachine
  let decl := mkIdent `BeamcProofs.Spec.FullMachine.returnCall
  evalTactic (← `(tactic| simp only [$decl:ident]))

section Lock

variable {World : Type} (rel : Point → Point → Prop) (live : Point → Nat → Prop)

/-- Frames at related points that agree on the registers live at the second. -/
structure FrameRel (sf tf : Frame) : Prop where
  point : rel sf.point tf.point
  module : tf.point.modAtom = sf.point.modAtom
  regs : ∀ x, live tf.point x → tf.regs x = sf.regs x
  handlers : tf.handlers = sf.handlers
  caught : tf.caught = sf.caught

def ContRel (c c' : Continuation) : Prop :=
  FrameRel rel live c.frame c'.frame ∧ c'.dst = c.dst ∧ c'.workerDsts = c.workerDsts ∧
    c'.callHandler = c.callHandler

/-- Related states: related frames and saved callers, the same process up to
its budget, and no exception handler. -/
structure Related (s t : State World) : Prop where
  frame : FrameRel rel live s.frame t.frame
  stack : List.Forall₂ (ContRel rel live) s.stack t.stack
  process : SameProcess s.process t.process
  handlers : s.frame.handlers = []
  /-- Saved callers carry neither handlers nor a protected call's exception edge. -/
  saved : ∀ c ∈ s.stack, c.frame.handlers = [] ∧ c.callHandler = none

/-- One step of each run: the same observable trace and related states, the
same end, or a stuck second run. -/
def LockStep : TracedStep (State World) → TracedStep (State World) → Prop
  | .next a s', .next b t' => eraseInternalEvents a = eraseInternalEvents b ∧ Related rel live s' t'
  | .done a f, .done b g => eraseInternalEvents a = eraseInternalEvents b ∧ f = g
  | .blocked a s', .blocked b t' => eraseInternalEvents a = eraseInternalEvents b ∧ Related rel live s' t'
  | _, .stuck => True
  | _, _ => False

variable {rel live}

theorem LockStep.prepend {x y : TracedStep (State World)} (lock : LockStep rel live x y) {a b : Trace}
    (same : eraseInternalEvents a = eraseInternalEvents b) :
    LockStep rel live (x.prepend a) (y.prepend b) := by
  cases x <;> cases y <;> simp only [LockStep, TracedStep.prepend] at lock ⊢
  all_goals exact ⟨by rw [eraseInternalEvents_append, eraseInternalEvents_append, same, lock.1], lock.2⟩

theorem LockStep.stuck (x : TracedStep (State World)) : LockStep rel live x .stuck := by
  cases x <;> simp [LockStep]

theorem charge_erased (runtime : Runtime World) (s : State World) (cost : Nat) :
    eraseInternalEvents (s.charge runtime cost).1 = [] := by
  have erased : eraseInternalEvents (charge runtime.sliceReds s.process.reds cost).1 = [] := by
    unfold charge
    split <;> simp [yieldTrace, eraseInternalEvents]
  simpa only [State.charge] using erased

theorem Related.module {s t : State World} (related : Related rel live s t) :
    t.currentModule = s.currentModule := related.frame.module

theorem Related.targetHandlers {s t : State World} (related : Related rel live s t) :
    t.frame.handlers = [] := related.frame.handlers.trans related.handlers

theorem Related.withProcess {s t : State World} (related : Related rel live s t) {p q : Process World}
    (same : SameProcess p q) : Related rel live { s with process := p } { t with process := q } :=
  ⟨related.frame, related.stack, same, related.handlers, related.saved⟩

theorem Related.charge {runtime : Runtime World} {s t : State World} (related : Related rel live s t)
    (cost : Nat) : Related rel live (s.charge runtime cost).2 (t.charge runtime cost).2 :=
  ⟨related.frame, related.stack, by
    have same := related.process
    unfold SameProcess at same ⊢
    simp only [State.charge] at same ⊢
    rw [← same], related.handlers, related.saved⟩

theorem Related.chargeSource {runtime : Runtime World} {s t : State World} (related : Related rel live s t)
    (cost : Nat) : Related rel live (s.charge runtime cost).2 t :=
  ⟨related.frame, related.stack, by
    have same := related.process
    unfold SameProcess at same ⊢
    simp only [State.charge] at same ⊢
    rw [same], related.handlers, related.saved⟩

theorem Related.chargeTarget {runtime : Runtime World} {s t : State World} (related : Related rel live s t)
    (cost : Nat) : Related rel live s (t.charge runtime cost).2 :=
  ⟨related.frame, related.stack, by
    have same := related.process
    unfold SameProcess at same ⊢
    simp only [State.charge] at same ⊢
    rw [same], related.handlers, related.saved⟩

/-- Move both frames to related PCs with new registers that agree on the
registers live at the new point. -/
theorem Related.goto {s t : State World} (related : Related rel live s t) {pc pc' : Nat} {rs rt : RegFile}
    (landed : rel ⟨s.currentModule, pc⟩ ⟨s.currentModule, pc'⟩)
    (agree : ∀ x, live ⟨s.currentModule, pc'⟩ x → rt x = rs x) :
    Related rel live ((s.withRegs rs).atPc pc) ((t.withRegs rt).atPc pc') := by
  have sameModule : t.frame.point.modAtom = s.frame.point.modAtom := related.frame.module
  refine ⟨⟨?_, ?_, ?_, related.frame.handlers, related.frame.caught⟩, related.stack, related.process,
    related.handlers, related.saved⟩
  · simp only [State.atPc, State.withRegs, sameModule]
    exact landed
  · simpa [State.atPc, State.withRegs] using sameModule
  · intro x isLive
    simp only [State.atPc, State.withRegs, sameModule] at isLive ⊢
    exact agree x isLive

theorem atPc_withRegs (s : State World) (pc : Nat) (regs : RegFile) :
    (s.atPc pc).withRegs regs = (s.withRegs regs).atPc pc := rfl

theorem advance_eq (s : State World) : s.advance = (s.withRegs s.frame.regs).atPc (s.frame.point.pc + 1) := rfl

theorem jump_eq (runtime : Runtime World) (s : State World) (pc : Nat) :
    FullMachine.jump runtime s pc = if pc ≤ s.frame.point.pc then
      .next (s.charge runtime 1).1 ((s.charge runtime 1).2.atPc pc) else .next [] (s.atPc pc) := by
  unfold FullMachine.jump
  split <;> rfl

theorem Related.jump (runtime : Runtime World) {s t : State World} (related : Related rel live s t)
    {pc pc' : Nat} (landed : rel ⟨s.currentModule, pc⟩ ⟨s.currentModule, pc'⟩)
    (agree : ∀ x, live ⟨s.currentModule, pc'⟩ x → t.frame.regs x = s.frame.regs x) :
    LockStep rel live (FullMachine.jump runtime s pc) (FullMachine.jump runtime t pc') := by
  have goto (u v : State World) (r : Related rel live u v) (module : u.currentModule = s.currentModule)
      (regsU : u.frame.regs = s.frame.regs) (regsV : v.frame.regs = t.frame.regs) :
      Related rel live (u.atPc pc) (v.atPc pc') := by
    have moved := r.goto (pc := pc) (pc' := pc') (rs := u.frame.regs) (rt := v.frame.regs)
      (by rw [module]; exact landed) (by rw [module, regsU, regsV]; exact agree)
    simpa [State.withRegs] using moved
  rw [jump_eq, jump_eq]
  split <;> split <;> simp only [LockStep, charge_erased]
  · exact ⟨trivial, goto _ _ ((related.chargeSource 1).chargeTarget 1) rfl rfl rfl⟩
  · exact ⟨by simp [eraseInternalEvents], goto _ _ (related.chargeSource 1) rfl rfl rfl⟩
  · exact ⟨by simp [eraseInternalEvents], goto _ _ (related.chargeTarget 1) rfl rfl rfl⟩
  · exact ⟨trivial, goto _ _ related rfl rfl rfl⟩

theorem unwind_handlerless (process : Process World) (exc : Exception) (frame : Frame)
    (stack : List Continuation) (here : frame.handlers = [])
    (saved : ∀ c ∈ stack, c.frame.handlers = [] ∧ c.callHandler = none) :
    unwind process exc frame stack = .done [.evExit exc] (.exited exc) := by
  induction stack generalizing frame with
  | nil => rw [unwind, here]
  | cons caller rest ih =>
    simp only [unwind, here, (saved caller List.mem_cons_self).2]
    exact ih caller.frame (saved caller List.mem_cons_self).1
      (fun c member => saved c (List.mem_cons_of_mem _ member))

theorem Related.targetSaved {s t : State World} (related : Related rel live s t) :
    ∀ c ∈ t.stack, c.frame.handlers = [] ∧ c.callHandler = none := by
  have paired := related.stack
  have saved := related.saved
  generalize s.stack = left at paired saved
  generalize t.stack = right at paired
  induction paired with
  | nil => simp
  | cons head _ ih =>
    intro c member
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨head.1.handlers.trans (saved _ List.mem_cons_self).1,
        head.2.2.2.trans (saved _ List.mem_cons_self).2⟩
    · exact ih (fun c inside => saved c (List.mem_cons_of_mem _ inside)) c later

theorem Related.raise {s t : State World} (related : Related rel live s t) (exc : Exception) :
    LockStep rel live (s.raise exc) (t.raise exc) := by
  simp only [State.raise, unwind_handlerless _ _ _ _ related.handlers related.saved,
    unwind_handlerless _ _ _ _ related.targetHandlers related.targetSaved, LockStep, and_self]

/-- The frames a caller resumes in are related. -/
def AdvanceRel (rel : Point → Point → Prop) (live : Point → Nat → Prop) (s t : State World) : Prop :=
  FrameRel rel live s.advance.frame t.advance.frame

theorem Related.enterCall {s t : State World} (related : Related rel live s t) {m pc : Nat}
    (entry : rel ⟨m, pc⟩ ⟨m, pc⟩) (args : List FullVal) (mode : CallMode)
    (advanced : mode ≠ .tail → AdvanceRel rel live s t) :
    LockStep rel live (enterCall s ⟨m, pc⟩ args mode) (enterCall t ⟨m, pc⟩ args mode) := by
  have frame : FrameRel rel live ⟨⟨m, pc⟩, fun reg => args[reg]?, [], none⟩ ⟨⟨m, pc⟩, fun reg => args[reg]?, [], none⟩ :=
    ⟨entry, rfl, fun _ _ => rfl, rfl, rfl⟩
  have resumed : s.advance.frame.handlers = [] := related.handlers
  cases mode with
  | tail => exact ⟨rfl, frame, related.stack, related.process, rfl, related.saved⟩
  | keep dst =>
    refine ⟨rfl, frame, .cons ⟨advanced (by simp), rfl, rfl, rfl⟩ related.stack, related.process, rfl, ?_⟩
    intro caller member
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨resumed, rfl⟩
    · exact related.saved caller later
  | keepMany dsts =>
    refine ⟨rfl, frame, .cons ⟨advanced (by simp), rfl, rfl, rfl⟩ related.stack, related.process, rfl, ?_⟩
    intro caller member
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨resumed, rfl⟩
    · exact related.saved caller later

theorem writeMany_agree {S : Nat → Prop} {rs rt : RegFile} (agree : ∀ x, S x → rt x = rs x)
    {destinations : List Nat} {values : List FullVal} {rs' : RegFile}
    (written : rs.writeMany destinations values = some rs') :
    ∃ rt', rt.writeMany destinations values = some rt' ∧ ∀ x, S x → rt' x = rs' x := by
  induction destinations generalizing rs rt values with
  | nil =>
    cases values with
    | nil =>
      simp only [RegFile.writeMany, Option.some.injEq] at written
      exact ⟨rt, rfl, by rw [← written]; exact agree⟩
    | cons => simp [RegFile.writeMany] at written
  | cons d rest ih =>
    cases values with
    | nil => simp [RegFile.writeMany] at written
    | cons v vs =>
      simp only [RegFile.writeMany] at written ⊢
      exact ih (rs := rs.write d v) (rt := rt.write d v) (fun x member => by
        simp only [RegFile.write]
        split
        · rfl
        · exact agree x member) written

theorem writeMany_none {rs : RegFile} (rt : RegFile) {destinations : List Nat} {values : List FullVal}
    (failed : rs.writeMany destinations values = none) : rt.writeMany destinations values = none := by
  induction destinations generalizing rs rt values with
  | nil => cases values <;> simp_all [RegFile.writeMany]
  | cons d rest ih =>
    cases values with
    | nil => rfl
    | cons v vs =>
      simp only [RegFile.writeMany] at failed ⊢
      exact ih _ failed

theorem Related.returnValues {s t : State World} (related : Related rel live s t) (values : List FullVal) :
    LockStep rel live (returnValues s values) (returnValues t values) := by
  obtain ⟨_, paired, process, _, saved⟩ := related
  obtain ⟨sf, ss, sp⟩ := s
  obtain ⟨tf, ts, tp⟩ := t
  unfold FullMachine.returnValues
  simp only at paired saved process ⊢
  cases paired with
  | nil => rcases values with _ | ⟨v, _ | ⟨w, rest⟩⟩ <;> simp [LockStep]
  | @cons caller caller' rest rest' head tail =>
    obtain ⟨frame, dst, workers, _⟩ := head
    dsimp only
    rw [workers, dst]
    cases written : caller.frame.regs.writeMany (caller.workerDsts.getD [caller.dst]) values with
    | some regs =>
      obtain ⟨regs', written', agree⟩ := writeMany_agree frame.regs written
      rw [written']
      exact ⟨rfl, ⟨frame.point, frame.module, agree, frame.handlers, frame.caught⟩, tail, process,
        (saved caller List.mem_cons_self).1, fun c member => saved c (List.mem_cons_of_mem _ member)⟩
    | none =>
      rw [writeMany_none _ written]
      exact True.intro

/-- Resume at the next PC with a value written to the same register. -/
theorem Related.resume {s t : State World} (related : Related rel live s t) (advanced : AdvanceRel rel live s t)
    {p q : Process World} (same : SameProcess p q) (dst : Nat) (value : FullVal) :
    Related rel live ({ s with process := p }.advance.withRegs (s.frame.regs.write dst value))
      ({ t with process := q }.advance.withRegs (t.frame.regs.write dst value)) := by
  refine ⟨⟨advanced.point, advanced.module, fun x isLive => ?_, advanced.handlers, advanced.caught⟩,
    related.stack, same, related.handlers, related.saved⟩
  have agree := advanced.regs x isLive
  simp only [State.advance, State.atPc, State.withRegs, RegFile.write] at agree ⊢
  split
  · rfl
  · exact agree

theorem callBif_same (runtime : Runtime World) {p q : Process World} (worlds : p.world = q.world)
    (heaps : p.heap = q.heap)
    {cm cm' : Nat} (callers : cm = cm') (m n : Nat) (args : List FullVal) :
    (runtime.callBif p cm m n args).1 = (runtime.callBif q cm' m n args).1 ∧
      (runtime.callBif p cm m n args).2.2 = (runtime.callBif q cm' m n args).2.2 ∧
      (runtime.callBif p cm m n args).2.1.world = (runtime.callBif q cm' m n args).2.1.world ∧
      (runtime.callBif p cm m n args).2.1 = { p with world := (runtime.callBif p cm m n args).2.1.world } ∧
      (runtime.callBif q cm' m n args).2.1 = { q with world := (runtime.callBif q cm' m n args).2.1.world } := by
  subst callers
  rw [Runtime.callBif_bifStep, Runtime.callBif_bifStep, Runtime.bifCall_congr worlds heaps]
  rcases runtime.bifCall q cm m n args with ⟨o, w, t⟩
  simp

theorem Related.invokeResolved (runtime : Runtime World) (exports : Exports) {s t : State World}
    (related : Related rel live s t) {m n : Nat} {args : List FullVal} {mode : CallMode}
    (fixed : ∀ pc, exports m n args.length = .function pc → rel ⟨m, pc⟩ ⟨m, pc⟩)
    (advanced : mode ≠ .tail → AdvanceRel rel live s t) :
    LockStep rel live (invokeResolved runtime exports s m n args mode)
      (invokeResolved runtime exports t m n args mode) := by
  unfold FullMachine.invokeResolved
  split
  · rename_i pc found
    exact related.enterCall (fixed pc found) args mode advanced
  · have same := related.process
    unfold SameProcess at same
    have worlds : s.process.world = t.process.world := by
      simpa using congrArg Process.world same
    have heaps : s.process.heap = t.process.heap := by
      simpa using congrArg Process.heap same
    have called := callBif_same runtime worlds heaps related.module.symm m n args
    generalize runtime.callBif s.process s.currentModule m n args = left at called ⊢
    generalize runtime.callBif t.process t.currentModule m n args = right at called ⊢
    obtain ⟨outcome, sp, event⟩ := left
    obtain ⟨outcome', tp, event'⟩ := right
    obtain ⟨rfl, rfl, sameWorld, sourceOnly, targetOnly⟩ := called
    have sameNext : SameProcess sp tp := by
      unfold SameProcess
      simp only at sameWorld sourceOnly targetOnly
      obtain ⟨_, _, _, _, _⟩ := sp
      obtain ⟨_, _, _, _, _⟩ := tp
      simp only [Process.mk.injEq] at sourceOnly targetOnly sameWorld same ⊢
      simp_all
    have next : Related rel live { s with process := sp } { t with process := tp } := related.withProcess sameNext
    simp only
    apply LockStep.prepend _ rfl
    cases outcome with
    | returned value =>
      unfold_return_call
      cases mode with
      | tail => exact next.returnValues [value]
      | keep dst => exact ⟨rfl, related.resume (advanced (by simp)) sameNext dst value⟩
      | keepMany dsts =>
        match dsts with
        | [dst] => exact ⟨rfl, related.resume (advanced (by simp)) sameNext dst value⟩
        | [] => exact LockStep.stuck _
        | _ :: _ :: _ => exact LockStep.stuck _
    | raised exc => exact next.raise exc
  · exact related.raise _

theorem Related.enterLocalFun {runtime : Runtime World} (funs : FunEntries) {s t : State World}
    (related : Related rel live s t) {funVal : FullVal} {m i a : Nat} {captures args : List FullVal}
    {mode : CallMode}
    (fixedFuns : ∀ m i entry, funs m i = some entry → rel ⟨m, entry.pc⟩ ⟨m, entry.pc⟩)
    (advanced : mode ≠ .tail → AdvanceRel rel live s t) :
    LockStep rel live (enterLocalFun runtime funs s funVal m i a captures args mode)
      (enterLocalFun runtime funs t funVal m i a captures args mode) := by
  unfold FullMachine.enterLocalFun
  split
  · exact related.raise _
  · split
    · rename_i entry found
      split
      · exact related.enterCall (fixedFuns _ _ entry found) _ mode advanced
      · exact related.raise _
    · exact related.raise _

/-- An external call, `erlang:apply/2,3` unwrapping included: both sides unwrap alike, so the
fixed-entry facts are needed for every export and closure entry. -/
theorem Related.invokeExport (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    {s t : State World} (related : Related rel live s t) {m n : Nat} {args : List FullVal}
    {mode : CallMode}
    (fixedExports : ∀ m n k pc, exports m n k = .function pc → rel ⟨m, pc⟩ ⟨m, pc⟩)
    (fixedFuns : ∀ m i entry, funs m i = some entry → rel ⟨m, entry.pc⟩ ⟨m, entry.pc⟩)
    (advanced : mode ≠ .tail → AdvanceRel rel live s t) :
    LockStep rel live (invokeExport runtime exports funs s m n args mode)
      (invokeExport runtime exports funs t m n args mode) := by
  unfold FullMachine.invokeExport
  split
  · cases unwrapApply runtime m n args with
    | call m' f' xs evs cost =>
      exact (((related.charge (runtime := runtime) cost).invokeResolved runtime exports
        (fixedExports _ _ _) advanced).prepend rfl).prepend
        ((charge_erased runtime s cost).trans (charge_erased runtime t cost).symm)
    | localFun funVal m' i a captures xs evs cost =>
      exact (((related.charge (runtime := runtime) cost).enterLocalFun funs fixedFuns
        advanced).prepend rfl).prepend
        ((charge_erased runtime s cost).trans (charge_erased runtime t cost).symm)
    | raise exc evs cost =>
      exact (((related.charge (runtime := runtime) cost).raise exc).prepend rfl).prepend
        ((charge_erased runtime s cost).trans (charge_erased runtime t cost).symm)
  · exact related.invokeResolved runtime exports (fixedExports _ _ _) advanced

theorem Related.callExt (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    {s t : State World} (related : Related rel live s t) {m n : Nat} {args : List FullVal}
    {mode : CallMode}
    (fixedExports : ∀ m n k pc, exports m n k = .function pc → rel ⟨m, pc⟩ ⟨m, pc⟩)
    (fixedFuns : ∀ m i entry, funs m i = some entry → rel ⟨m, entry.pc⟩ ⟨m, entry.pc⟩)
    (advanced : mode ≠ .tail → AdvanceRel rel live s t) :
    LockStep rel live (callExt runtime exports funs s m n args mode)
      (callExt runtime exports funs t m n args mode) :=
  ((related.charge (runtime := runtime) 1).invokeExport runtime exports funs fixedExports fixedFuns
    advanced).prepend ((charge_erased runtime s 1).trans (charge_erased runtime t 1).symm)

theorem Related.callLocal (runtime : Runtime World) {s t : State World} (related : Related rel live s t)
    {pc : Nat} (entry : rel ⟨s.currentModule, pc⟩ ⟨s.currentModule, pc⟩) (args : List FullVal) (mode : CallMode)
    (advanced : mode ≠ .tail → AdvanceRel rel live s t) :
    LockStep rel live (callLocal runtime s pc args mode) (callLocal runtime t pc args mode) := by
  have entered := (related.charge (runtime := runtime) 1).enterCall (m := s.currentModule) entry args mode advanced
  have sameModule : (t.charge runtime 1).2.currentModule = s.currentModule := related.module
  show LockStep rel live ((FullMachine.enterCall (s.charge runtime 1).2 ⟨(s.charge runtime 1).2.currentModule, pc⟩
      args mode).prepend (s.charge runtime 1).1)
    ((FullMachine.enterCall (t.charge runtime 1).2 ⟨(t.charge runtime 1).2.currentModule, pc⟩
      args mode).prepend (t.charge runtime 1).1)
  rw [sameModule]
  exact entered.prepend ((charge_erased runtime s 1).trans (charge_erased runtime t 1).symm)

theorem Related.apply (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    {s t : State World} (related : Related rel live s t) (modVal funVal : FullVal) {args : List FullVal}
    {mode : CallMode}
    (fixedExports : ∀ m n k pc, exports m n k = .function pc → rel ⟨m, pc⟩ ⟨m, pc⟩)
    (fixedFuns : ∀ m i entry, funs m i = some entry → rel ⟨m, entry.pc⟩ ⟨m, entry.pc⟩)
    (advanced : mode ≠ .tail → AdvanceRel rel live s t) :
    LockStep rel live (apply runtime exports funs s modVal funVal args mode)
      (apply runtime exports funs t modVal funVal args mode) := by
  have charged := related.charge (runtime := runtime) 1
  show LockStep rel live (TracedStep.prepend (s.charge runtime 1).1 _) (TracedStep.prepend (t.charge runtime 1).1 _)
  apply LockStep.prepend _ ((charge_erased runtime s 1).trans (charge_erased runtime t 1).symm)
  split
  · exact (charged.invokeExport runtime exports funs fixedExports fixedFuns advanced).prepend rfl
  · exact charged.raise _

theorem Related.callFun (runtime : Runtime World) (exports : Exports) (funs : FunEntries) {s t : State World}
    (related : Related rel live s t) (funVal : FullVal) {args : List FullVal} {mode : CallMode}
    (fixedExports : ∀ m n k pc, exports m n k = .function pc → rel ⟨m, pc⟩ ⟨m, pc⟩)
    (fixedFuns : ∀ m i entry, funs m i = some entry → rel ⟨m, entry.pc⟩ ⟨m, entry.pc⟩)
    (advanced : mode ≠ .tail → AdvanceRel rel live s t) :
    LockStep rel live (callFun runtime exports funs s funVal args mode)
      (callFun runtime exports funs t funVal args mode) := by
  have charged := related.charge (runtime := runtime) 1
  show LockStep rel live (TracedStep.prepend (s.charge runtime 1).1 _) (TracedStep.prepend (t.charge runtime 1).1 _)
  apply LockStep.prepend _ ((charge_erased runtime s 1).trans (charge_erased runtime t 1).symm)
  split
  · apply LockStep.prepend _ rfl
    split
    · split
      · exact charged.raise _
      · split
        · rename_i entry found
          split
          · exact charged.enterCall (fixedFuns _ _ entry found) _ mode advanced
          · exact charged.raise _
        · exact charged.raise _
    · split
      · exact charged.invokeExport runtime exports funs fixedExports fixedFuns advanced
      · exact charged.raise _
    · exact charged.raise _
  · exact charged.raise _

end Lock

end BeamcProofs.Opt.Extracted.SinkLock
