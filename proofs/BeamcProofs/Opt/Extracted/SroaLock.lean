import BeamcProofs.Opt.Extracted.SinkLockCode
/-
  Lockstep execution of relocated code with fewer registers.

  Two states are related when their frames sit at related points, every
  register the second frame holds has the same value in the first
  (`RegLe`), their saved callers are related by a stack relation that may
  depend on the second frame's point, and their processes are equal up to
  the budget. Executing an instruction in the first program and its
  relocation in the second, whose control targets land at related points,
  takes such states to such states with the same observable trace, or ends
  both runs the same way, or the second run is stuck. A register the
  second frame lacks makes the second run stuck when it is read, so the
  first run may hold more registers: arguments the second program never
  passed.
-/

namespace BeamcProofs.Opt.Extracted.SroaLock

open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open BeamcProofs.Opt.Extracted.ProgramSimulation (SameProcess)
open BeamcProofs.Opt.Extracted.SinkLock (charge_erased unwind_handlerless jump_eq foldl_write_agree
  edge_pairs_fst same_process_reds zip_fst callBif_same)

open Lean Elab Tactic in
/-- Unfold the machine's private return of a call result. -/
local elab "unfold_return_call" : tactic => do
  let moduleName := `BeamcProofs.Spec.FullMachine
  let decl := mkIdent `BeamcProofs.Spec.FullMachine.returnCall
  evalTactic (← `(tactic| simp only [$decl:ident]))

/-- Every register of the second file holds the same value in the first. -/
def RegLe (t s : RegFile) : Prop := ∀ x v, t x = some v → s x = some v

theorem RegLe.refl (regs : RegFile) : RegLe regs regs := fun _ _ found => found

theorem RegLe.write {t s : RegFile} (le : RegLe t s) (dst : Nat) (value : FullVal) :
    RegLe (t.write dst value) (s.write dst value) := by
  intro x v found
  simp only [RegFile.write] at found ⊢
  split at found
  · rename_i same
    simp only [same, ↓reduceIte]
    exact found
  · rename_i other
    simp only [other, ↓reduceIte]
    exact le x v found

theorem RegLe.read {t s : RegFile} (le : RegLe t s) {operand : Operand} {v : FullVal}
    (found : operand.read t = some v) : operand.read s = some v := by
  cases operand with
  | constant => exact found
  | param index =>
    cases index with
    | zero => cases found
    | succ index => exact le index v found

theorem RegLe.reads {t s : RegFile} (le : RegLe t s) {operands : List Operand} {values : List FullVal}
    (found : operands.mapM (Operand.read t) = some values) : operands.mapM (Operand.read s) = some values := by
  induction operands generalizing values with
  | nil => exact found
  | cons operand rest ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at found ⊢
    obtain ⟨first, firstRead, others, othersRead, rfl⟩ := found
    exact ⟨first, le.read firstRead, others, ih othersRead, rfl⟩

theorem RegLe.writeMany {t s : RegFile} (le : RegLe t s) {destinations : List Nat} {values : List FullVal}
    {t' : RegFile} (written : t.writeMany destinations values = some t') :
    ∃ s', s.writeMany destinations values = some s' ∧ RegLe t' s' := by
  induction destinations generalizing t s values with
  | nil =>
    cases values with
    | nil =>
      simp only [RegFile.writeMany, Option.some.injEq] at written
      exact ⟨s, rfl, written ▸ le⟩
    | cons => simp [RegFile.writeMany] at written
  | cons d rest ih =>
    cases values with
    | nil => simp [RegFile.writeMany] at written
    | cons v vs =>
      simp only [RegFile.writeMany] at written ⊢
      exact ih (le.write d v) written

theorem RegLe.foldWrites {t s : RegFile} (le : RegLe t s) (pairs : List (Nat × FullVal)) :
    RegLe (pairs.foldl (fun regs (dst, value) => regs.write dst value) t)
      (pairs.foldl (fun regs (dst, value) => regs.write dst value) s) := by
  induction pairs generalizing t s with
  | nil => exact le
  | cons pair rest ih => exact ih (le.write pair.1 pair.2)

section Lock

variable {World : Type} (rel : Point → Point → Prop) (inWrap : Point → Point → Bool) (wrap : Continuation → Prop)

/-- Frames at related points, the second holding fewer registers. -/
structure FrameRel (sf tf : Frame) : Prop where
  point : rel sf.point tf.point
  module : tf.point.modAtom = sf.point.modAtom
  regs : RegLe tf.regs sf.regs
  handlers : sf.handlers = []
  targetHandlers : tf.handlers = []

/-- Saved callers at related points with the same destinations. -/
def ContRel (c c' : Continuation) : Prop :=
  FrameRel rel c.frame c'.frame ∧ c'.dst = c.dst ∧ c'.workerDsts = c.workerDsts

/-- Saved callers pair up, except that a frame whose point is wrapped has
an extra caller of the second run right below it. -/
inductive Stack : Bool → List Continuation → List Continuation → Prop
  | nil : Stack false [] []
  | wrap {c : Continuation} {s t : List Continuation} : wrap c → Stack false s t → Stack true s (c :: t)
  | cons {c c' : Continuation} {s t : List Continuation} :
      ContRel rel c c' → Stack (inWrap c.frame.point c'.frame.point) s t → Stack false (c :: s) (c' :: t)

/-- Related states: related frames, stacks related below the second frame,
the same process up to its budget, and no exception handler. -/
structure Related (s t : State World) : Prop where
  frame : FrameRel rel s.frame t.frame
  stack : Stack rel inWrap wrap (inWrap s.frame.point t.frame.point) s.stack t.stack
  process : SameProcess s.process t.process
  saved : ∀ c ∈ s.stack, c.frame.handlers = [] ∧ c.callHandler = none
  savedTarget : ∀ c ∈ t.stack, c.frame.handlers = [] ∧ c.callHandler = none

/-- One step of each run: the same observable trace and related states, the
same end, or a stuck second run. -/
def LockStep : TracedStep (State World) → TracedStep (State World) → Prop
  | .next a s', .next b t' => eraseInternalEvents a = eraseInternalEvents b ∧ Related rel inWrap wrap s' t'
  | .done a f, .done b g => eraseInternalEvents a = eraseInternalEvents b ∧ f = g
  | .blocked a s', .blocked b t' => eraseInternalEvents a = eraseInternalEvents b ∧ Related rel inWrap wrap s' t'
  | _, .stuck => True
  | _, _ => False

variable {rel inWrap wrap}

theorem LockStep.prepend {x y : TracedStep (State World)} (lock : LockStep rel inWrap wrap x y) {a b : Trace}
    (same : eraseInternalEvents a = eraseInternalEvents b) :
    LockStep rel inWrap wrap (x.prepend a) (y.prepend b) := by
  cases x <;> cases y <;> simp only [LockStep, TracedStep.prepend] at lock ⊢
  all_goals exact ⟨by rw [eraseInternalEvents_append, eraseInternalEvents_append, same, lock.1], lock.2⟩

theorem LockStep.stuck (x : TracedStep (State World)) : LockStep rel inWrap wrap x .stuck := by
  cases x <;> simp [LockStep]

theorem Related.module {s t : State World} (related : Related rel inWrap wrap s t) :
    t.currentModule = s.currentModule := related.frame.module

theorem Related.withProcess {s t : State World} (related : Related rel inWrap wrap s t) {p q : Process World}
    (same : SameProcess p q) : Related rel inWrap wrap { s with process := p } { t with process := q } :=
  ⟨related.frame, related.stack, same, related.saved, related.savedTarget⟩

theorem Related.charge {runtime : Runtime World} {s t : State World} (related : Related rel inWrap wrap s t)
    (cost : Nat) : Related rel inWrap wrap (s.charge runtime cost).2 (t.charge runtime cost).2 :=
  ⟨related.frame, related.stack, by
    have same := related.process
    unfold SameProcess at same ⊢
    simp only [State.charge] at same ⊢
    rw [← same], related.saved, related.savedTarget⟩

theorem Related.chargeSource {runtime : Runtime World} {s t : State World} (related : Related rel inWrap wrap s t)
    (cost : Nat) : Related rel inWrap wrap (s.charge runtime cost).2 t :=
  ⟨related.frame, related.stack, by
    have same := related.process
    unfold SameProcess at same ⊢
    simp only [State.charge] at same ⊢
    rw [same], related.saved, related.savedTarget⟩

theorem Related.chargeTarget {runtime : Runtime World} {s t : State World} (related : Related rel inWrap wrap s t)
    (cost : Nat) : Related rel inWrap wrap s (t.charge runtime cost).2 :=
  ⟨related.frame, related.stack, by
    have same := related.process
    unfold SameProcess at same ⊢
    simp only [State.charge] at same ⊢
    rw [same], related.saved, related.savedTarget⟩

/-- Move both frames to related PCs with new registers. -/
theorem Related.goto {s t : State World} (related : Related rel inWrap wrap s t) {pc pc' : Nat} {rs rt : RegFile}
    (landed : rel ⟨s.currentModule, pc⟩ ⟨s.currentModule, pc'⟩)
    (flat : inWrap ⟨s.currentModule, pc⟩ ⟨s.currentModule, pc'⟩ = inWrap s.frame.point t.frame.point)
    (le : RegLe rt rs) :
    Related rel inWrap wrap ((s.withRegs rs).atPc pc) ((t.withRegs rt).atPc pc') := by
  have sameModule : t.frame.point.modAtom = s.frame.point.modAtom := related.frame.module
  refine ⟨⟨?_, ?_, le, related.frame.handlers, related.frame.targetHandlers⟩, ?_,
    related.process, related.saved, related.savedTarget⟩
  · simp only [State.atPc, State.withRegs, sameModule]
    exact landed
  · simpa [State.atPc, State.withRegs] using sameModule
  · simp only [State.atPc, State.withRegs, sameModule]
    exact flat ▸ related.stack

theorem Related.jump (runtime : Runtime World) {s t : State World} (related : Related rel inWrap wrap s t)
    {pc pc' : Nat} (landed : rel ⟨s.currentModule, pc⟩ ⟨s.currentModule, pc'⟩)
    (flat : inWrap ⟨s.currentModule, pc⟩ ⟨s.currentModule, pc'⟩ = inWrap s.frame.point t.frame.point)
    (backward : pc' ≤ t.frame.point.pc ↔ pc ≤ s.frame.point.pc) :
    LockStep rel inWrap wrap (FullMachine.jump runtime s pc) (FullMachine.jump runtime t pc') := by
  have goto (u v : State World) (r : Related rel inWrap wrap u v) (module : u.currentModule = s.currentModule)
      (pointU : u.frame.point = s.frame.point) (pointV : v.frame.point = t.frame.point)
      (regsU : u.frame.regs = s.frame.regs) (regsV : v.frame.regs = t.frame.regs) :
      Related rel inWrap wrap (u.atPc pc) (v.atPc pc') := by
    have moved := r.goto (pc := pc) (pc' := pc') (rs := u.frame.regs) (rt := v.frame.regs)
      (by rw [module]; exact landed) (by rw [module, pointU, pointV]; exact flat)
      (by rw [regsU, regsV]; exact related.frame.regs)
    simpa [State.withRegs] using moved
  rw [jump_eq, jump_eq]
  split <;> split
  · exact ⟨by rw [charge_erased, charge_erased],
      goto _ _ ((related.chargeSource 1).chargeTarget 1) rfl rfl rfl rfl rfl⟩
  · rename_i back forward
    exact absurd (backward.mpr back) forward
  · rename_i back forward
    exact absurd (backward.mp forward) back
  · exact ⟨rfl, goto _ _ related rfl rfl rfl rfl rfl⟩

theorem Related.raise {s t : State World} (related : Related rel inWrap wrap s t) (exc : Exception) :
    LockStep rel inWrap wrap (s.raise exc) (t.raise exc) := by
  simp only [State.raise, unwind_handlerless _ _ _ _ related.frame.handlers related.saved,
    unwind_handlerless _ _ _ _ related.frame.targetHandlers related.savedTarget, LockStep, and_self]

theorem Related.withRegs {s t : State World} (related : Related rel inWrap wrap s t) {rs rt : RegFile}
    (le : RegLe rt rs) : Related rel inWrap wrap (s.withRegs rs) (t.withRegs rt) :=
  ⟨⟨related.frame.point, related.frame.module, le, related.frame.handlers, related.frame.targetHandlers⟩,
    related.stack, related.process, related.saved, related.savedTarget⟩

/-- The frames a caller resumes in are related, and as wrapped as now. -/
structure Resumes (rel : Point → Point → Prop) (inWrap : Point → Point → Bool) (s t : State World) : Prop where
  frame : FrameRel rel s.advance.frame t.advance.frame
  flat : inWrap s.advance.frame.point t.advance.frame.point = inWrap s.frame.point t.frame.point

theorem Resumes.charge {s t : State World} (resumes : Resumes rel inWrap s t) (runtime : Runtime World) (cost : Nat) :
    Resumes rel inWrap (s.charge runtime cost).2 (t.charge runtime cost).2 :=
  ⟨resumes.frame, resumes.flat⟩

theorem Related.enterCall {s t : State World} (related : Related rel inWrap wrap s t) {m pc pc' : Nat}
    (entry : rel ⟨m, pc⟩ ⟨m, pc'⟩) (entered : inWrap ⟨m, pc⟩ ⟨m, pc'⟩ = false) (args : List FullVal) (mode : CallMode)
    (resumes : mode ≠ .tail → Resumes rel inWrap s t) (tail : mode = .tail → inWrap s.frame.point t.frame.point = false) :
    LockStep rel inWrap wrap (enterCall s ⟨m, pc⟩ args mode) (enterCall t ⟨m, pc'⟩ args mode) := by
  have frame : FrameRel rel ⟨⟨m, pc⟩, fun reg => args[reg]?, [], none⟩ ⟨⟨m, pc'⟩, fun reg => args[reg]?, [], none⟩ :=
    ⟨entry, rfl, RegLe.refl _, rfl, rfl⟩
  have pushed (dst : Nat) (workers : Option (List Nat)) (notTail : mode ≠ .tail) :
      Stack rel inWrap wrap false (⟨s.advance.frame, dst, workers, none⟩ :: s.stack)
        (⟨t.advance.frame, dst, workers, none⟩ :: t.stack) := by
    obtain ⟨advanced, flat⟩ := resumes notTail
    exact .cons ⟨advanced, rfl, rfl⟩ (by simp only; rw [flat]; exact related.stack)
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
    refine ⟨rfl, frame, ?_, related.process, related.saved, related.savedTarget⟩
    simp only
    rw [entered, ← tail rfl]
    exact related.stack
  | keep dst =>
    refine ⟨rfl, frame, ?_, related.process, savedS _ ⟨related.frame.handlers, rfl⟩,
      savedT _ ⟨related.frame.targetHandlers, rfl⟩⟩
    simp only
    rw [entered]
    exact pushed dst none (by simp)
  | keepMany dsts =>
    refine ⟨rfl, frame, ?_, related.process, savedS _ ⟨related.frame.handlers, rfl⟩,
      savedT _ ⟨related.frame.targetHandlers, rfl⟩⟩
    simp only
    rw [entered]
    exact pushed 0 (some dsts) (by simp)

theorem Related.returnValues {s t : State World} (related : Related rel inWrap wrap s t)
    (flat : inWrap s.frame.point t.frame.point = false) (values : List FullVal) :
    LockStep rel inWrap wrap (returnValues s values) (returnValues t values) := by
  have paired := related.stack
  rw [flat] at paired
  have saved := related.saved
  have savedTarget := related.savedTarget
  obtain ⟨sf, ss, sp⟩ := s
  obtain ⟨tf, ts, tp⟩ := t
  unfold FullMachine.returnValues
  simp only at paired saved savedTarget ⊢
  cases paired with
  | nil => rcases values with _ | ⟨v, _ | ⟨w, rest⟩⟩ <;> simp [LockStep]
  | @cons caller caller' rest rest' head tail =>
    obtain ⟨frame, dst, workers⟩ := head
    dsimp only
    rw [workers, dst]
    cases written : caller'.frame.regs.writeMany (caller.workerDsts.getD [caller.dst]) values with
    | none => exact LockStep.stuck _
    | some regs =>
      obtain ⟨regs', written', le⟩ := frame.regs.writeMany written
      rw [written']
      exact ⟨rfl, ⟨⟨frame.point, frame.module, le, frame.handlers, frame.targetHandlers⟩, tail,
        related.process, fun c member => saved c (List.mem_cons_of_mem _ member),
        fun c member => savedTarget c (List.mem_cons_of_mem _ member)⟩⟩

/-- Resume at the next PC with a value written to the same register. -/
theorem Related.resume {s t : State World} (related : Related rel inWrap wrap s t) (resumes : Resumes rel inWrap s t)
    {p q : Process World} (same : SameProcess p q) (dst : Nat) (value : FullVal) :
    Related rel inWrap wrap ({ s with process := p }.advance.withRegs (s.frame.regs.write dst value))
      ({ t with process := q }.advance.withRegs (t.frame.regs.write dst value)) := by
  refine ⟨⟨resumes.frame.point, resumes.frame.module, ?_, resumes.frame.handlers, resumes.frame.targetHandlers⟩, ?_,
    same, related.saved, related.savedTarget⟩
  · exact related.frame.regs.write dst value
  · change Stack rel inWrap wrap (inWrap s.advance.frame.point t.advance.frame.point) s.stack t.stack
    rw [resumes.flat]
    exact related.stack

/-- Exports of the second program enter related points of the first's. -/
def ExportsRel (rel : Point → Point → Prop) (inWrap : Point → Point → Bool) (exports exports' : Exports) : Prop :=
  ∀ m n a, (∀ pc', exports' m n a = .function pc' →
      ∃ pc, exports m n a = .function pc ∧ rel ⟨m, pc⟩ ⟨m, pc'⟩ ∧ inWrap ⟨m, pc⟩ ⟨m, pc'⟩ = false) ∧
    (exports' m n a = .builtin → exports m n a = .builtin) ∧
    (exports' m n a = .undefined → exports m n a = .undefined)

theorem Related.invokeResolved (runtime : Runtime World) {exports exports' : Exports}
    (tables : ExportsRel rel inWrap exports exports') {s t : State World}
    (related : Related rel inWrap wrap s t) {m n : Nat} {args : List FullVal} {mode : CallMode}
    (resumes : mode ≠ .tail → Resumes rel inWrap s t) (tail : mode = .tail → inWrap s.frame.point t.frame.point = false) :
    LockStep rel inWrap wrap (invokeResolved runtime exports s m n args mode)
      (invokeResolved runtime exports' t m n args mode) := by
  obtain ⟨functions, builtins, undefineds⟩ := tables m n args.length
  unfold FullMachine.invokeResolved
  cases target : exports' m n args.length with
  | function pc' =>
    obtain ⟨pc, source, entry, entered⟩ := functions pc' target
    rw [source]
    exact related.enterCall entry entered args mode resumes tail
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
    have next : Related rel inWrap wrap { s with process := sp } { t with process := tp } := related.withProcess sameNext
    apply LockStep.prepend _ rfl
    cases outcome with
    | returned value =>
      unfold_return_call
      cases mode with
      | tail => exact next.returnValues (tail rfl) [value]
      | keep dst => exact ⟨rfl, related.resume (resumes (by simp)) sameNext dst value⟩
      | keepMany dsts =>
        match dsts with
        | [dst] => exact ⟨rfl, related.resume (resumes (by simp)) sameNext dst value⟩
        | [] => exact LockStep.stuck _
        | _ :: _ :: _ => exact LockStep.stuck _
    | raised exc => exact next.raise exc

/-- **A primitive and its relocation step in lockstep**, given related
continuations and failure exits. -/
theorem Related.primitive (runtime : Runtime World) {s t : State World} (related : Related rel inWrap wrap s t)
    (body : PrimBlock) (side : Nat → Nat)
    (next : rel ⟨s.currentModule, s.frame.point.pc + 1⟩ ⟨s.currentModule, t.frame.point.pc + 1⟩ ∧
      inWrap ⟨s.currentModule, s.frame.point.pc + 1⟩ ⟨s.currentModule, t.frame.point.pc + 1⟩ =
        inWrap s.frame.point t.frame.point)
    (exit : ∀ fb, body.failBlock = some fb → rel ⟨s.currentModule, fb⟩ ⟨s.currentModule, side fb⟩ ∧
      inWrap ⟨s.currentModule, fb⟩ ⟨s.currentModule, side fb⟩ = inWrap s.frame.point t.frame.point ∧
      (side fb ≤ t.frame.point.pc ↔ fb ≤ s.frame.point.pc)) :
    LockStep rel inWrap wrap (execPrim runtime s body)
      (execPrim runtime t { body with failBlock := body.failBlock.map side }) := by
  have budget := BeamcProofs.Opt.FullPassSound.Licm.primitive_budget runtime s.currentModule t.process
    s.process.reds body.op
  rw [← same_process_reds related.process] at budget
  have sameModule := related.module
  simp only [execPrim, sameModule]
  cases readArgs : body.args.mapM (Operand.read t.frame.regs) with
  | none => exact LockStep.stuck _
  | some args =>
    rw [related.frame.regs.reads readArgs]
    simp only [budget args]
    cases evaluated : body.op.eval runtime s.currentModule t.process args with
    | malformed => exact LockStep.stuck _
    | values defs process trace =>
      simp only [BeamcProofs.Opt.FullPassSound.Licm.outcomeBudget, bindResults]
      by_cases lengths : body.replacements.length = defs.length
      · simp only [lengths, ite_true]
        refine ⟨rfl, ?_⟩
        have moved := (related.withProcess (p := { process with reds := s.process.reds }) (q := process)
          (by simp [SameProcess])).goto (pc := s.frame.point.pc + 1) (pc' := t.frame.point.pc + 1)
          (rs := (body.replacements.zip defs).foldl (fun vector (slot, value) => vector.write slot value) s.frame.regs)
          (rt := (body.replacements.zip defs).foldl (fun vector (slot, value) => vector.write slot value) t.frame.regs)
          next.1 next.2 (related.frame.regs.foldWrites _)
        exact moved
      · simp only [lengths, ite_false]
        exact True.intro
    | failed exc process trace =>
      simp only [BeamcProofs.Opt.FullPassSound.Licm.outcomeBudget]
      have nextRel : Related rel inWrap wrap { s with process := { process with reds := s.process.reds } }
          { t with process } := related.withProcess (by simp [SameProcess])
      apply LockStep.prepend _ rfl
      cases failure : body.failBlock with
      | none => exact nextRel.raise exc
      | some fb =>
        obtain ⟨landed, flat, backward⟩ := exit fb failure
        simp only [Option.map_some]
        exact nextRel.jump runtime landed flat backward

/-- An edge and its relocation carry the same arguments to related targets. -/
theorem Related.edge (runtime : Runtime World) {s t : State World} (related : Related rel inWrap wrap s t)
    (e : Edge) (target' : Nat) (landed : rel ⟨s.currentModule, e.target⟩ ⟨s.currentModule, target'⟩)
    (flat : inWrap ⟨s.currentModule, e.target⟩ ⟨s.currentModule, target'⟩ = inWrap s.frame.point t.frame.point)
    (backward : target' ≤ t.frame.point.pc ↔ e.target ≤ s.frame.point.pc) :
    LockStep rel inWrap wrap (execEdge runtime s e) (execEdge runtime t ⟨target', e.arguments⟩) := by
  simp only [execEdge]
  cases readT : e.arguments.mapM (fun (dst, operand) => (operand.read t.frame.regs).map (dst, ·)) with
  | none => exact LockStep.stuck _
  | some pairs =>
    have readS : e.arguments.mapM (fun (dst, operand) => (operand.read s.frame.regs).map (dst, ·)) = some pairs := by
      have general : ∀ (args : List (Nat × Operand)) (pairs : List (Nat × FullVal)),
          args.mapM (fun (dst, operand) => (operand.read t.frame.regs).map (dst, ·)) = some pairs →
          args.mapM (fun (dst, operand) => (operand.read s.frame.regs).map (dst, ·)) = some pairs := by
        intro args
        induction args with
        | nil => intro pairs found; exact found
        | cons arg rest ih =>
          intro pairs found
          simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at found ⊢
          obtain ⟨first, firstRead, others, othersRead, rfl⟩ := found
          obtain ⟨value, valueRead, rfl⟩ := Option.map_eq_some_iff.mp firstRead
          exact ⟨_, by rw [related.frame.regs.read valueRead]; rfl, others, ih others othersRead, rfl⟩
      exact general _ _ readT
    rw [readS]
    simp only
    exact (related.withRegs (related.frame.regs.foldWrites pairs)).jump runtime landed flat backward

theorem Related.callLocal (runtime : Runtime World) {s t : State World} (related : Related rel inWrap wrap s t)
    {pc pc' : Nat} (entry : rel ⟨s.currentModule, pc⟩ ⟨s.currentModule, pc'⟩)
    (entered : inWrap ⟨s.currentModule, pc⟩ ⟨s.currentModule, pc'⟩ = false) (args : List FullVal) (mode : CallMode)
    (resumes : mode ≠ .tail → Resumes rel inWrap s t) (tail : mode = .tail → inWrap s.frame.point t.frame.point = false) :
    LockStep rel inWrap wrap (callLocal runtime s pc args mode) (callLocal runtime t pc' args mode) := by
  have entered' := (related.charge (runtime := runtime) 1).enterCall (m := s.currentModule) entry entered args mode
    (fun h => (resumes h).charge runtime 1) tail
  have sameModule : (t.charge runtime 1).2.currentModule = s.currentModule := related.module
  show LockStep rel inWrap wrap ((FullMachine.enterCall (s.charge runtime 1).2
      ⟨(s.charge runtime 1).2.currentModule, pc⟩ args mode).prepend (s.charge runtime 1).1)
    ((FullMachine.enterCall (t.charge runtime 1).2 ⟨(t.charge runtime 1).2.currentModule, pc'⟩
      args mode).prepend (t.charge runtime 1).1)
  rw [sameModule]
  exact entered'.prepend ((charge_erased runtime s 1).trans (charge_erased runtime t 1).symm)

/-- Local closures of the second program enter related points of the
first's, with the same signature. -/
def FunsRel (rel : Point → Point → Prop) (inWrap : Point → Point → Bool) (funs funs' : FunEntries) : Prop :=
  (∀ m i entry', funs' m i = some entry' →
    ∃ entry, funs m i = some entry ∧ entry'.signature = entry.signature ∧ rel ⟨m, entry.pc⟩ ⟨m, entry'.pc⟩ ∧
      inWrap ⟨m, entry.pc⟩ ⟨m, entry'.pc⟩ = false) ∧
  -- the converse, by signature: a first-program closure is a second-program one of the same
  -- signature, so a call the second cannot resolve (which raises) raises in the first too
  funSignatures funs' = funSignatures funs

theorem Related.enterLocalFun {funs funs' : FunEntries} (closures : FunsRel rel inWrap funs funs')
    {s t : State World} (related : Related rel inWrap wrap s t) {funVal : FullVal} {m i a : Nat}
    {captures args : List FullVal} {mode : CallMode}
    (resumes : mode ≠ .tail → Resumes rel inWrap s t) (tail : mode = .tail → inWrap s.frame.point t.frame.point = false) :
    LockStep rel inWrap wrap (enterLocalFun runtime funs s funVal m i a captures args mode)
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
      obtain ⟨entry, found, signature, landed, entered⟩ := closures.1 m i entry' found'
      rw [found]
      simp only [signature]
      split
      · exact related.enterCall landed entered _ mode resumes tail
      · exact related.raise _

/-- An external call, `erlang:apply/2,3` unwrapping included: both sides unwrap alike. -/
theorem Related.invokeExport (runtime : Runtime World) {exports exports' : Exports} {funs funs' : FunEntries}
    (tables : ExportsRel rel inWrap exports exports') (closures : FunsRel rel inWrap funs funs')
    {s t : State World}
    (related : Related rel inWrap wrap s t) {m n : Nat} {args : List FullVal} {mode : CallMode}
    (resumes : mode ≠ .tail → Resumes rel inWrap s t) (tail : mode = .tail → inWrap s.frame.point t.frame.point = false) :
    LockStep rel inWrap wrap (invokeExport runtime exports funs s m n args mode)
      (invokeExport runtime exports' funs' t m n args mode) := by
  unfold FullMachine.invokeExport
  split
  · cases unwrapApply runtime m n args with
    | call m' f' xs evs cost =>
      exact (((related.charge (runtime := runtime) cost).invokeResolved runtime tables
        (fun h => (resumes h).charge runtime cost) tail).prepend rfl).prepend
        ((charge_erased runtime s cost).trans (charge_erased runtime t cost).symm)
    | localFun funVal m' i a captures xs evs cost =>
      exact (((related.charge (runtime := runtime) cost).enterLocalFun closures
        (fun h => (resumes h).charge runtime cost) tail).prepend rfl).prepend
        ((charge_erased runtime s cost).trans (charge_erased runtime t cost).symm)
    | raise exc evs cost =>
      exact (((related.charge (runtime := runtime) cost).raise exc).prepend rfl).prepend
        ((charge_erased runtime s cost).trans (charge_erased runtime t cost).symm)
  · exact related.invokeResolved runtime tables resumes tail

theorem Related.callExt (runtime : Runtime World) {exports exports' : Exports} {funs funs' : FunEntries}
    (tables : ExportsRel rel inWrap exports exports') (closures : FunsRel rel inWrap funs funs') {s t : State World}
    (related : Related rel inWrap wrap s t) {m n : Nat} {args : List FullVal} {mode : CallMode}
    (resumes : mode ≠ .tail → Resumes rel inWrap s t) (tail : mode = .tail → inWrap s.frame.point t.frame.point = false) :
    LockStep rel inWrap wrap (callExt runtime exports funs s m n args mode)
      (callExt runtime exports' funs' t m n args mode) :=
  ((related.charge (runtime := runtime) 1).invokeExport runtime tables closures
    (fun h => (resumes h).charge runtime 1) tail).prepend
    ((charge_erased runtime s 1).trans (charge_erased runtime t 1).symm)

theorem Related.apply (runtime : Runtime World) {exports exports' : Exports} {funs funs' : FunEntries}
    (tables : ExportsRel rel inWrap exports exports') (closures : FunsRel rel inWrap funs funs') {s t : State World}
    (related : Related rel inWrap wrap s t) (modVal funVal : FullVal) {args : List FullVal} {mode : CallMode}
    (resumes : mode ≠ .tail → Resumes rel inWrap s t) (tail : mode = .tail → inWrap s.frame.point t.frame.point = false) :
    LockStep rel inWrap wrap (apply runtime exports funs s modVal funVal args mode)
      (apply runtime exports' funs' t modVal funVal args mode) := by
  have charged := related.charge (runtime := runtime) 1
  show LockStep rel inWrap wrap (TracedStep.prepend (s.charge runtime 1).1 _) (TracedStep.prepend (t.charge runtime 1).1 _)
  apply LockStep.prepend _ ((charge_erased runtime s 1).trans (charge_erased runtime t 1).symm)
  split
  · exact (charged.invokeExport runtime tables closures (fun h => (resumes h).charge runtime 1) tail).prepend rfl
  · exact charged.raise _

theorem Related.callFun (runtime : Runtime World) {exports exports' : Exports} {funs funs' : FunEntries}
    (tables : ExportsRel rel inWrap exports exports') (closures : FunsRel rel inWrap funs funs') {s t : State World}
    (related : Related rel inWrap wrap s t) (funVal : FullVal) {args : List FullVal} {mode : CallMode}
    (resumes : mode ≠ .tail → Resumes rel inWrap s t) (tail : mode = .tail → inWrap s.frame.point t.frame.point = false) :
    LockStep rel inWrap wrap (callFun runtime exports funs s funVal args mode)
      (callFun runtime exports' funs' t funVal args mode) := by
  have charged := related.charge (runtime := runtime) 1
  show LockStep rel inWrap wrap (TracedStep.prepend (s.charge runtime 1).1 _) (TracedStep.prepend (t.charge runtime 1).1 _)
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
          obtain ⟨entry, found, signature, landed, entered⟩ := closures.1 m i entry' found'
          rw [found]
          simp only [signature]
          split
          · exact charged.enterCall landed entered _ mode (fun h => (resumes h).charge runtime 1) tail
          · exact charged.raise _
    | exported m n a =>
      simp only
      split
      · exact charged.invokeExport runtime tables closures (fun h => (resumes h).charge runtime 1) tail
      · exact charged.raise _
    | legacy _ => exact charged.raise _
  | _ => exact charged.raise _


end Lock

end BeamcProofs.Opt.Extracted.SroaLock
