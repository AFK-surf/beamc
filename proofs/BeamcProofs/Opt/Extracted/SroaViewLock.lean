import BeamcProofs.Opt.Extracted.SroaLockTerm
/-
  Lockstep execution under a register view, with extra callers in the
  first run.

  This generalizes the lockstep of `SroaLock` in two ways that a call edit
  needs:
  - **A register view** (`view`): the registers of related frames need not
    agree. At each source point a relation of register files says what the
    second frame's registers tell about the first's. Each step states the
    view it lands in.
  - **Extra callers in the first run** (`Stack.edited`): below a frame of
    the second run whose caller was edited, the first run has the wrapper's
    continuation and the caller's own, the second run only the edited
    caller's.

  Saved callers carry their view across a return (`Returnable`), so the
  stack does not depend on how a frame's registers relate. A frame with an
  edited caller sits where `flagged` holds, which steps keep; a tail call
  leaves no flagged frame (`tailFree`).
-/

namespace BeamcProofs.Opt.Extracted.ViewLock

open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open BeamcProofs.Opt.Extracted.ProgramSimulation (SameProcess)
open BeamcProofs.Opt.Extracted.SinkLock (charge_erased unwind_handlerless jump_eq same_process_reds callBif_same)

open Lean Elab Tactic in
/-- Unfold the machine's private return of a call result. -/
local elab "unfold_return_call" : tactic => do
  let moduleName := `BeamcProofs.Spec.FullMachine
  let decl := mkIdent `BeamcProofs.Spec.FullMachine.returnCall
  evalTactic (← `(tactic| simp only [$decl:ident]))

/-- The registers a call writes when it returns. -/
def modeDsts : CallMode → List Nat
  | .keep dst => [dst]
  | .keepMany dsts => dsts
  | .tail => []

section Lock

variable {World : Type} (rel : Point → Point → Prop) (view : Point → RegFile → RegFile → Prop)
  (wrapC : Continuation → Prop) (editC : Continuation → Continuation → Prop) (flagged : Point → Prop)

/-- Frames at related points whose registers are in the view. -/
structure FrameRel (sf tf : Frame) : Prop where
  point : rel sf.point tf.point
  module : tf.point.modAtom = sf.point.modAtom
  regs : view sf.point tf.regs sf.regs
  handlers : sf.handlers = []
  targetHandlers : tf.handlers = []

/-- Writing the same values to the registers two saved callers expect keeps
their view, and the first can take them whenever the second can. -/
def Returnable (c c' : Continuation) : Prop :=
  ∀ values tr, c'.frame.regs.writeMany (c'.workerDsts.getD [c'.dst]) values = some tr →
    ∃ sr, c.frame.regs.writeMany (c.workerDsts.getD [c.dst]) values = some sr ∧ view c.frame.point tr sr

/-- Related saved callers. -/
def ContRel (c c' : Continuation) : Prop :=
  FrameRel rel view c.frame c'.frame ∧ Returnable view c c'

/-- Saved callers pair up, except that below a frame whose caller was
edited the first run has the wrapper's continuation and the caller's, the
second run the edited caller's. The flag says which. -/
inductive Stack : Bool → List Continuation → List Continuation → Prop
  | nil : Stack false [] []
  | cons {b : Bool} {c c' : Continuation} {s t : List Continuation} :
      ContRel rel view c c' → Stack b s t → (b = true → flagged c.frame.point) → Stack false (c :: s) (c' :: t)
  | edited {b : Bool} {cw c c' : Continuation} {s t : List Continuation} :
      wrapC cw → editC c c' → Stack b s t → (b = true → flagged c.frame.point) →
        Stack true (cw :: c :: s) (c' :: t)

/-- Related states: related frames, related stacks, the same process up to
its budget, and no exception handler. -/
structure Related (s t : State World) : Prop where
  frame : FrameRel rel view s.frame t.frame
  stack : ∃ b, Stack rel view wrapC editC flagged b s.stack t.stack ∧ (b = true → flagged s.frame.point)
  process : SameProcess s.process t.process
  saved : ∀ c ∈ s.stack, c.frame.handlers = [] ∧ c.callHandler = none
  savedTarget : ∀ c ∈ t.stack, c.frame.handlers = [] ∧ c.callHandler = none

/-- One step of each run: the same observable trace and related states, the
same end, or a stuck second run. -/
def LockStep : TracedStep (State World) → TracedStep (State World) → Prop
  | .next a s', .next b t' =>
    eraseInternalEvents a = eraseInternalEvents b ∧ Related rel view wrapC editC flagged s' t'
  | .done a f, .done b g => eraseInternalEvents a = eraseInternalEvents b ∧ f = g
  | .blocked a s', .blocked b t' =>
    eraseInternalEvents a = eraseInternalEvents b ∧ Related rel view wrapC editC flagged s' t'
  | _, .stuck => True
  | _, _ => False

/-- The frames a caller resumes in are related, and writing the registers
the call returns to keeps the view. -/
structure Resumes (s t : State World) (dsts : List Nat) : Prop where
  frame : FrameRel rel view s.advance.frame t.advance.frame
  writes : ∀ values tr, t.frame.regs.writeMany dsts values = some tr →
    ∃ sr, s.frame.regs.writeMany dsts values = some sr ∧ view s.advance.frame.point tr sr
  stay : flagged s.frame.point → flagged s.advance.frame.point

variable {rel view wrapC editC flagged}

theorem LockStep.prepend {x y : TracedStep (State World)} (lock : LockStep rel view wrapC editC flagged x y) {a b : Trace}
    (same : eraseInternalEvents a = eraseInternalEvents b) :
    LockStep rel view wrapC editC flagged (x.prepend a) (y.prepend b) := by
  cases x <;> cases y <;> simp only [LockStep, TracedStep.prepend] at lock ⊢
  all_goals exact ⟨by rw [eraseInternalEvents_append, eraseInternalEvents_append, same, lock.1], lock.2⟩

theorem LockStep.stuck (x : TracedStep (State World)) : LockStep rel view wrapC editC flagged x .stuck := by
  cases x <;> simp [LockStep]

theorem Related.module {s t : State World} (related : Related rel view wrapC editC flagged s t) :
    t.currentModule = s.currentModule := related.frame.module

theorem Related.withProcess {s t : State World} (related : Related rel view wrapC editC flagged s t) {p q : Process World}
    (same : SameProcess p q) : Related rel view wrapC editC flagged { s with process := p } { t with process := q } :=
  ⟨related.frame, related.stack, same, related.saved, related.savedTarget⟩

theorem Related.charge {runtime : Runtime World} {s t : State World} (related : Related rel view wrapC editC flagged s t)
    (cost : Nat) : Related rel view wrapC editC flagged (s.charge runtime cost).2 (t.charge runtime cost).2 :=
  ⟨related.frame, related.stack, by
    have same := related.process
    unfold SameProcess at same ⊢
    simp only [State.charge] at same ⊢
    rw [← same], related.saved, related.savedTarget⟩

theorem Related.chargeSource {runtime : Runtime World} {s t : State World}
    (related : Related rel view wrapC editC flagged s t) (cost : Nat) :
    Related rel view wrapC editC flagged (s.charge runtime cost).2 t :=
  ⟨related.frame, related.stack, by
    have same := related.process
    unfold SameProcess at same ⊢
    simp only [State.charge] at same ⊢
    rw [same], related.saved, related.savedTarget⟩

theorem Related.chargeTarget {runtime : Runtime World} {s t : State World}
    (related : Related rel view wrapC editC flagged s t) (cost : Nat) :
    Related rel view wrapC editC flagged s (t.charge runtime cost).2 :=
  ⟨related.frame, related.stack, by
    have same := related.process
    unfold SameProcess at same ⊢
    simp only [State.charge] at same ⊢
    rw [same], related.saved, related.savedTarget⟩

/-- Move both frames to related PCs with new registers in the view there. -/
theorem Related.goto {s t : State World} (related : Related rel view wrapC editC flagged s t) {pc pc' : Nat}
    {rs rt : RegFile} (landed : rel ⟨s.currentModule, pc⟩ ⟨s.currentModule, pc'⟩)
    (regs : view ⟨s.currentModule, pc⟩ rt rs) (stay : flagged s.frame.point → flagged ⟨s.currentModule, pc⟩) :
    Related rel view wrapC editC flagged ((s.withRegs rs).atPc pc) ((t.withRegs rt).atPc pc') := by
  have sameModule : t.frame.point.modAtom = s.frame.point.modAtom := related.frame.module
  obtain ⟨b, stack, flag⟩ := related.stack
  refine ⟨⟨?_, ?_, regs, related.frame.handlers, related.frame.targetHandlers⟩, ⟨b, stack, fun isB => stay (flag isB)⟩,
    related.process, related.saved, related.savedTarget⟩
  · simp only [State.atPc, State.withRegs, sameModule]
    exact landed
  · simpa [State.atPc, State.withRegs] using sameModule

theorem Related.jump (runtime : Runtime World) {s t : State World} (related : Related rel view wrapC editC flagged s t)
    {pc pc' : Nat} {rs rt : RegFile} (landed : rel ⟨s.currentModule, pc⟩ ⟨s.currentModule, pc'⟩)
    (regs : view ⟨s.currentModule, pc⟩ rt rs) (stay : flagged s.frame.point → flagged ⟨s.currentModule, pc⟩)
    (backward : pc' ≤ t.frame.point.pc ↔ pc ≤ s.frame.point.pc) :
    LockStep rel view wrapC editC flagged (FullMachine.jump runtime (s.withRegs rs) pc)
      (FullMachine.jump runtime (t.withRegs rt) pc') := by
  rw [jump_eq, jump_eq]
  simp only [State.withRegs] at backward ⊢
  by_cases back : pc ≤ s.frame.point.pc
  · have back' := backward.mpr back
    simp only [back, back', ↓reduceIte]
    refine ⟨by rw [charge_erased, charge_erased], ?_⟩
    have moved := ((related.chargeSource (runtime := runtime) 1).chargeTarget (runtime := runtime) 1).goto
      (pc := pc) (pc' := pc') (rs := rs) (rt := rt) landed regs stay
    simpa [State.withRegs, State.charge, State.atPc] using moved
  · have forward : ¬ pc' ≤ t.frame.point.pc := fun h => back (backward.mp h)
    simp only [back, forward, ↓reduceIte]
    exact ⟨rfl, by simpa [State.withRegs] using related.goto landed regs stay⟩

theorem Related.raise {s t : State World} (related : Related rel view wrapC editC flagged s t) (exc : Exception) :
    LockStep rel view wrapC editC flagged (s.raise exc) (t.raise exc) := by
  simp only [State.raise, unwind_handlerless _ _ _ _ related.frame.handlers related.saved,
    unwind_handlerless _ _ _ _ related.frame.targetHandlers related.savedTarget, LockStep, and_self]

theorem Related.withRegs {s t : State World} (related : Related rel view wrapC editC flagged s t) {rs rt : RegFile}
    (regs : view s.frame.point rt rs) : Related rel view wrapC editC flagged (s.withRegs rs) (t.withRegs rt) :=
  ⟨⟨related.frame.point, related.frame.module, regs, related.frame.handlers, related.frame.targetHandlers⟩,
    related.stack, related.process, related.saved, related.savedTarget⟩

theorem Resumes.charge {s t : State World} {dsts : List Nat} (resumes : Resumes rel view flagged s t dsts)
    (runtime : Runtime World) (cost : Nat) :
    Resumes rel view flagged (s.charge runtime cost).2 (t.charge runtime cost).2 dsts :=
  ⟨resumes.frame, resumes.writes, resumes.stay⟩

theorem Related.enterCall {s t : State World} (related : Related rel view wrapC editC flagged s t) {m pc pc' : Nat}
    (entry : rel ⟨m, pc⟩ ⟨m, pc'⟩) (args : List FullVal)
    (entryView : view ⟨m, pc⟩ (fun reg => args[reg]?) (fun reg => args[reg]?)) (mode : CallMode)
    (resumes : mode ≠ .tail → Resumes rel view flagged s t (modeDsts mode))
    (tailFree : mode = .tail → ¬ flagged s.frame.point) :
    LockStep rel view wrapC editC flagged (enterCall s ⟨m, pc⟩ args mode) (enterCall t ⟨m, pc'⟩ args mode) := by
  have frame : FrameRel rel view ⟨⟨m, pc⟩, fun reg => args[reg]?, [], none⟩
      ⟨⟨m, pc'⟩, fun reg => args[reg]?, [], none⟩ := ⟨entry, rfl, entryView, rfl, rfl⟩
  obtain ⟨b, stack, flag⟩ := related.stack
  have pushed (dst : Nat) (workers : Option (List Nat)) (notTail : mode ≠ .tail)
      (dsts : workers.getD [dst] = modeDsts mode) :
      Stack rel view wrapC editC flagged false (⟨s.advance.frame, dst, workers, none⟩ :: s.stack)
        (⟨t.advance.frame, dst, workers, none⟩ :: t.stack) := by
    obtain ⟨advanced, writes, stay⟩ := resumes notTail
    refine .cons ⟨advanced, fun values tr written => ?_⟩ stack (fun isB => stay (flag isB))
    simp only [dsts] at written ⊢
    exact writes values tr written
  have savedS (c : Continuation) (handlers : c.frame.handlers = [] ∧ c.callHandler = none) :
      ∀ x ∈ c :: s.stack, x.frame.handlers = [] ∧ x.callHandler = none := by
    intro x member
    rcases List.mem_cons.mp member with rfl | later
    · exact handlers
    · exact related.saved x later
  have savedT (c : Continuation) (handlers : c.frame.handlers = [] ∧ c.callHandler = none) :
      ∀ x ∈ c :: t.stack, x.frame.handlers = [] ∧ x.callHandler = none := by
    intro x member
    rcases List.mem_cons.mp member with rfl | later
    · exact handlers
    · exact related.savedTarget x later
  cases mode with
  | tail =>
    exact ⟨rfl, frame, ⟨b, stack, fun isB => absurd (flag isB) (tailFree rfl)⟩, related.process, related.saved,
      related.savedTarget⟩
  | keep dst =>
    exact ⟨rfl, frame, ⟨false, pushed dst none (by simp) rfl, fun no => by cases no⟩, related.process,
      savedS _ ⟨related.frame.handlers, rfl⟩, savedT _ ⟨related.frame.targetHandlers, rfl⟩⟩
  | keepMany dsts =>
    exact ⟨rfl, frame, ⟨false, pushed 0 (some dsts) (by simp) rfl, fun no => by cases no⟩, related.process,
      savedS _ ⟨related.frame.handlers, rfl⟩, savedT _ ⟨related.frame.targetHandlers, rfl⟩⟩

/-- **Returning into a plain saved caller.** -/
theorem Related.returnValues {s t : State World} (related : Related rel view wrapC editC flagged s t)
    (plain : Stack rel view wrapC editC flagged false s.stack t.stack) (values : List FullVal) :
    LockStep rel view wrapC editC flagged (returnValues s values) (returnValues t values) := by
  have saved := related.saved
  have savedTarget := related.savedTarget
  have process := related.process
  obtain ⟨sf, ss, sp⟩ := s
  obtain ⟨tf, ts, tp⟩ := t
  unfold FullMachine.returnValues
  simp only at plain saved savedTarget process ⊢
  cases plain with
  | nil => rcases values with _ | ⟨v, _ | ⟨w, rest⟩⟩ <;> simp [LockStep]
  | @cons b caller caller' rest rest' head tail flag =>
    obtain ⟨frame, returnable⟩ := head
    dsimp only
    cases written : caller'.frame.regs.writeMany (caller'.workerDsts.getD [caller'.dst]) values with
    | none => exact LockStep.stuck _
    | some regs =>
      obtain ⟨regs', written', regView⟩ := returnable values regs written
      rw [written']
      exact ⟨rfl, ⟨⟨frame.point, frame.module, regView, frame.handlers, frame.targetHandlers⟩, ⟨b, tail, flag⟩,
        process, fun c member => saved c (List.mem_cons_of_mem _ member),
        fun c member => savedTarget c (List.mem_cons_of_mem _ member)⟩⟩

/-- Resume at the next PC with a value written to the register the call
returns to. -/
theorem Related.resume {s t : State World} (related : Related rel view wrapC editC flagged s t) {dst : Nat}
    (resumes : Resumes rel view flagged s t [dst]) {p q : Process World} (same : SameProcess p q) (value : FullVal) :
    Related rel view wrapC editC flagged ({ s with process := p }.advance.withRegs (s.frame.regs.write dst value))
      ({ t with process := q }.advance.withRegs (t.frame.regs.write dst value)) := by
  obtain ⟨sr, written, regView⟩ := resumes.writes [value] (t.frame.regs.write dst value) rfl
  simp only [RegFile.writeMany, Option.some.injEq] at written
  subst written
  obtain ⟨b, stack, flag⟩ := related.stack
  exact ⟨⟨resumes.frame.point, resumes.frame.module, regView, resumes.frame.handlers,
    resumes.frame.targetHandlers⟩, ⟨b, stack, fun isB => resumes.stay (flag isB)⟩, same, related.saved,
    related.savedTarget⟩

/-- Exports of the second program enter related points of the first's,
where the arguments are in the view. -/
def ExportsRel (rel : Point → Point → Prop) (view : Point → RegFile → RegFile → Prop)
    (exports exports' : Exports) : Prop :=
  ∀ m n a, (∀ pc', exports' m n a = .function pc' →
      ∃ pc, exports m n a = .function pc ∧ rel ⟨m, pc⟩ ⟨m, pc'⟩ ∧
        ∀ args : List FullVal, view ⟨m, pc⟩ (fun reg => args[reg]?) (fun reg => args[reg]?)) ∧
    (exports' m n a = .builtin → exports m n a = .builtin) ∧
    (exports' m n a = .undefined → exports m n a = .undefined)

theorem Related.invokeResolved (runtime : Runtime World) {exports exports' : Exports}
    (tables : ExportsRel rel view exports exports') {s t : State World}
    (related : Related rel view wrapC editC flagged s t) {m n : Nat} {args : List FullVal} {mode : CallMode}
    (resumes : mode ≠ .tail → Resumes rel view flagged s t (modeDsts mode))
    (tail : mode = .tail → Stack rel view wrapC editC flagged false s.stack t.stack)
    (tailFree : mode = .tail → ¬ flagged s.frame.point) :
    LockStep rel view wrapC editC flagged (invokeResolved runtime exports s m n args mode)
      (invokeResolved runtime exports' t m n args mode) := by
  obtain ⟨functions, builtins, undefineds⟩ := tables m n args.length
  unfold FullMachine.invokeResolved
  cases target : exports' m n args.length with
  | function pc' =>
    obtain ⟨pc, source, entry, entryView⟩ := functions pc' target
    rw [source]
    exact related.enterCall entry args (entryView args) mode resumes tailFree
  | undefined =>
    rw [undefineds target]
    exact related.raise _
  | builtin =>
    rw [builtins target]
    have same := related.process
    unfold SameProcess at same
    have worlds : s.process.world = t.process.world := by
      simpa using congrArg Process.world same
    have heaps : s.process.heap = t.process.heap := by
      simpa using congrArg Process.heap same
    have called := callBif_same runtime worlds heaps related.module.symm m n args
    simp only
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
    have next : Related rel view wrapC editC flagged { s with process := sp } { t with process := tp } :=
      related.withProcess sameNext
    apply LockStep.prepend _ rfl
    cases outcome with
    | returned value =>
      unfold_return_call
      cases mode with
      | tail => exact next.returnValues (tail rfl) [value]
      | keep dst => exact ⟨rfl, related.resume (resumes (by simp)) sameNext value⟩
      | keepMany dsts =>
        match dsts, resumes with
        | [dst], resumes => exact ⟨rfl, related.resume (resumes (by simp)) sameNext value⟩
        | [], _ => exact LockStep.stuck _
        | _ :: _ :: _, _ => exact LockStep.stuck _
    | raised exc => exact next.raise exc

theorem Related.callLocal (runtime : Runtime World) {s t : State World} (related : Related rel view wrapC editC flagged s t)
    {pc pc' : Nat} (entry : rel ⟨s.currentModule, pc⟩ ⟨s.currentModule, pc'⟩) (args : List FullVal)
    (entryView : view ⟨s.currentModule, pc⟩ (fun reg => args[reg]?) (fun reg => args[reg]?)) (mode : CallMode)
    (resumes : mode ≠ .tail → Resumes rel view flagged s t (modeDsts mode))
    (tailFree : mode = .tail → ¬ flagged s.frame.point) :
    LockStep rel view wrapC editC flagged (callLocal runtime s pc args mode) (callLocal runtime t pc' args mode) := by
  have entered' := (related.charge (runtime := runtime) 1).enterCall (m := s.currentModule) entry args entryView
    mode (fun h => (resumes h).charge runtime 1) tailFree
  have sameModule : (t.charge runtime 1).2.currentModule = s.currentModule := related.module
  show LockStep rel view wrapC editC flagged ((FullMachine.enterCall (s.charge runtime 1).2
      ⟨(s.charge runtime 1).2.currentModule, pc⟩ args mode).prepend (s.charge runtime 1).1)
    ((FullMachine.enterCall (t.charge runtime 1).2 ⟨(t.charge runtime 1).2.currentModule, pc'⟩
      args mode).prepend (t.charge runtime 1).1)
  rw [sameModule]
  exact entered'.prepend ((charge_erased runtime s 1).trans (charge_erased runtime t 1).symm)

/-- Local closures of the second program enter related points of the
first's, with the same signature, where the arguments are in the view. -/
def FunsRel (rel : Point → Point → Prop) (view : Point → RegFile → RegFile → Prop)
    (funs funs' : FunEntries) : Prop :=
  (∀ m i entry', funs' m i = some entry' →
    ∃ entry, funs m i = some entry ∧ entry'.signature = entry.signature ∧ rel ⟨m, entry.pc⟩ ⟨m, entry'.pc⟩ ∧
      ∀ args : List FullVal, view ⟨m, entry.pc⟩ (fun reg => args[reg]?) (fun reg => args[reg]?)) ∧
  -- the converse, by signature: a first-program closure is a second-program one of the same
  -- signature, so a call the second cannot resolve (which raises) raises in the first too
  funSignatures funs' = funSignatures funs

theorem Related.enterLocalFun {funs funs' : FunEntries} (closures : FunsRel rel view funs funs')
    {s t : State World} (related : Related rel view wrapC editC flagged s t) {funVal : FullVal} {m i a : Nat}
    {captures args : List FullVal} {mode : CallMode}
    (resumes : mode ≠ .tail → Resumes rel view flagged s t (modeDsts mode))
    (tailFree : mode = .tail → ¬ flagged s.frame.point) :
    LockStep rel view wrapC editC flagged (enterLocalFun runtime funs s funVal m i a captures args mode)
      (enterLocalFun runtime funs' t funVal m i a captures args mode) := by
  unfold FullMachine.enterLocalFun
  split
  · exact related.raise _
  · cases found' : funs' m i with
    | none =>
      have none : funs m i = none := by
        have same := congrFun (congrFun closures.2 m) i
        simp only [funSignatures, found', Option.map_none] at same
        exact Option.map_eq_none_iff.mp same.symm
      rw [none]
      exact related.raise _
    | some entry' =>
      obtain ⟨entry, found, signature, landed, entryView⟩ := closures.1 m i entry' found'
      rw [found]
      simp only [signature]
      split
      · exact related.enterCall landed _ (entryView _) mode resumes tailFree
      · exact related.raise _

/-- An external call, `erlang:apply/2,3` unwrapping included: both sides unwrap alike. -/
theorem Related.invokeExport (runtime : Runtime World) {exports exports' : Exports} {funs funs' : FunEntries}
    (tables : ExportsRel rel view exports exports') (closures : FunsRel rel view funs funs')
    {s t : State World}
    (related : Related rel view wrapC editC flagged s t) {m n : Nat} {args : List FullVal} {mode : CallMode}
    (resumes : mode ≠ .tail → Resumes rel view flagged s t (modeDsts mode))
    (tail : mode = .tail → Stack rel view wrapC editC flagged false s.stack t.stack)
    (tailFree : mode = .tail → ¬ flagged s.frame.point) :
    LockStep rel view wrapC editC flagged (invokeExport runtime exports funs s m n args mode)
      (invokeExport runtime exports' funs' t m n args mode) := by
  unfold FullMachine.invokeExport
  split
  · cases unwrapApply runtime m n args with
    | call m' f' xs evs cost =>
      exact (((related.charge (runtime := runtime) cost).invokeResolved runtime tables
        (fun h => (resumes h).charge runtime cost) tail tailFree).prepend rfl).prepend
        ((charge_erased runtime s cost).trans (charge_erased runtime t cost).symm)
    | localFun funVal m' i a captures xs evs cost =>
      exact (((related.charge (runtime := runtime) cost).enterLocalFun closures
        (fun h => (resumes h).charge runtime cost) tailFree).prepend rfl).prepend
        ((charge_erased runtime s cost).trans (charge_erased runtime t cost).symm)
    | raise exc evs cost =>
      exact (((related.charge (runtime := runtime) cost).raise exc).prepend rfl).prepend
        ((charge_erased runtime s cost).trans (charge_erased runtime t cost).symm)
  · exact related.invokeResolved runtime tables resumes tail tailFree

theorem Related.callExt (runtime : Runtime World) {exports exports' : Exports} {funs funs' : FunEntries}
    (tables : ExportsRel rel view exports exports') (closures : FunsRel rel view funs funs') {s t : State World}
    (related : Related rel view wrapC editC flagged s t) {m n : Nat} {args : List FullVal} {mode : CallMode}
    (resumes : mode ≠ .tail → Resumes rel view flagged s t (modeDsts mode))
    (tail : mode = .tail → Stack rel view wrapC editC flagged false s.stack t.stack)
    (tailFree : mode = .tail → ¬ flagged s.frame.point) :
    LockStep rel view wrapC editC flagged (callExt runtime exports funs s m n args mode)
      (callExt runtime exports' funs' t m n args mode) :=
  ((related.charge (runtime := runtime) 1).invokeExport runtime tables closures (fun h => (resumes h).charge runtime 1)
    tail tailFree).prepend ((charge_erased runtime s 1).trans (charge_erased runtime t 1).symm)

theorem Related.apply (runtime : Runtime World) {exports exports' : Exports} {funs funs' : FunEntries}
    (tables : ExportsRel rel view exports exports') (closures : FunsRel rel view funs funs') {s t : State World}
    (related : Related rel view wrapC editC flagged s t) (modVal funVal : FullVal) {args : List FullVal} {mode : CallMode}
    (resumes : mode ≠ .tail → Resumes rel view flagged s t (modeDsts mode))
    (tail : mode = .tail → Stack rel view wrapC editC flagged false s.stack t.stack)
    (tailFree : mode = .tail → ¬ flagged s.frame.point) :
    LockStep rel view wrapC editC flagged (apply runtime exports funs s modVal funVal args mode)
      (apply runtime exports' funs' t modVal funVal args mode) := by
  have charged := related.charge (runtime := runtime) 1
  show LockStep rel view wrapC editC flagged (TracedStep.prepend (s.charge runtime 1).1 _)
    (TracedStep.prepend (t.charge runtime 1).1 _)
  apply LockStep.prepend _ ((charge_erased runtime s 1).trans (charge_erased runtime t 1).symm)
  split
  · exact (charged.invokeExport runtime tables closures (fun h => (resumes h).charge runtime 1) tail tailFree).prepend rfl
  · exact charged.raise _

theorem Related.callFun (runtime : Runtime World) {exports exports' : Exports} {funs funs' : FunEntries}
    (tables : ExportsRel rel view exports exports') (closures : FunsRel rel view funs funs') {s t : State World}
    (related : Related rel view wrapC editC flagged s t) (funVal : FullVal) {args : List FullVal} {mode : CallMode}
    (resumes : mode ≠ .tail → Resumes rel view flagged s t (modeDsts mode))
    (tail : mode = .tail → Stack rel view wrapC editC flagged false s.stack t.stack)
    (tailFree : mode = .tail → ¬ flagged s.frame.point) :
    LockStep rel view wrapC editC flagged (callFun runtime exports funs s funVal args mode)
      (callFun runtime exports' funs' t funVal args mode) := by
  have charged := related.charge (runtime := runtime) 1
  show LockStep rel view wrapC editC flagged (TracedStep.prepend (s.charge runtime 1).1 _)
    (TracedStep.prepend (t.charge runtime 1).1 _)
  apply LockStep.prepend _ ((charge_erased runtime s 1).trans (charge_erased runtime t 1).symm)
  cases funVal with
  | fn target captures =>
    apply LockStep.prepend _ rfl
    cases target with
    | «local» m i a =>
      simp only
      split
      · exact charged.raise _
      · cases found' : funs' m i with
        | none =>
          have none : funs m i = none := by
            have same := congrFun (congrFun closures.2 m) i
            simp only [funSignatures, found', Option.map_none] at same
            exact Option.map_eq_none_iff.mp same.symm
          rw [none]
          exact charged.raise _
        | some entry' =>
          obtain ⟨entry, found, signature, landed, entryView⟩ := closures.1 m i entry' found'
          rw [found]
          simp only [signature]
          split
          · exact charged.enterCall landed _ (entryView _) mode (fun h => (resumes h).charge runtime 1) tailFree
          · exact charged.raise _
    | exported m n a =>
      simp only
      split
      · exact charged.invokeExport runtime tables closures (fun h => (resumes h).charge runtime 1) tail tailFree
      · exact charged.raise _
    | legacy _ => exact charged.raise _
  | _ => exact charged.raise _

end Lock

end BeamcProofs.Opt.Extracted.ViewLock
