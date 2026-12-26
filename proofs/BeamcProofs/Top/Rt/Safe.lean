import BeamcProofs.Top.F0SafeWitness

/-!
# The lift hop's witness: the source program never gets stuck

`RtShape` states the source rows of `rt.beam` that a run from an export reaches, and its exports. `rt_safeFrom` proves
`SafeFrom` from every booted export of a source with that shape, on every runtime: whatever the clock, the mailbox, the
messages that arrive and `erlang:get_module_info` do, no reachable state is stuck. Unlike the runs of `f0.beam`
(`Top/F0SafeWitness.lean`), these can go on for ever: the `receive` waits, is woken and looks again. So the proof is an
invariant of the resumed step (`Inv`), not a list of steps.
-/

namespace BeamcProofs.Top.Rt.Safe

open BeamcProofs.Spec FullMachine FullBeam
open BeamcProofs.Opt.FullPassSound (StepFn Segment)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftGuard (SourceProgram sourceStep)
open BeamcProofs.Top.F0Safe (step_reference callExt_tail_ends callExt_tail_ends_atom2)

set_option maxHeartbeats 1000000

/-- The source of `rt.beam` on every row a run from an export reaches. Module 31 is `rt`, atom 34 is `a`, atoms 25 and
36 are `erlang` and `get_module_info`. -/
structure RtShape (src : SourceProgram) : Prop where
  entry : ∀ m n a pc, src.tables.exports m n a = .function pc →
    m = 31 ∧ ((a = 1 ∧ pc = 3) ∨ (a = 0 ∧ pc = 34) ∨ (a = 1 ∧ pc = 40))
  builtin : ∀ k pc, src.tables.exports 25 36 k ≠ .function pc
  r3 : src.fetch ⟨31, 3⟩ = some (.reference (.jump 4))
  r4 : src.fetch ⟨31, 4⟩ = some (.reference (.jump 5))
  r5 : src.fetch ⟨31, 5⟩ = some (.reference (.tryEnter 1024 11))
  r6 : src.fetch ⟨31, 6⟩ = some (.reference (.jump 7))
  r7 : src.fetch ⟨31, 7⟩ = some (.reference (.callLocal 27 [.reg 0] (.keep 0)))
  r8 : src.fetch ⟨31, 8⟩ = some (.reference (.tryEnd 1024))
  r9 : src.fetch ⟨31, 9⟩ = some (.reference (.jump 10))
  r10 : src.fetch ⟨31, 10⟩ = some (.reference (.ret (.reg 0)))
  r11 : src.fetch ⟨31, 11⟩ = some (.reference (.jump 12))
  r12 : src.fetch ⟨31, 12⟩ = some (.reference (.tryCase 1024))
  r13 : src.fetch ⟨31, 13⟩ = some (.reference (.jump 14))
  r14 : src.fetch ⟨31, 14⟩ = some (.reference (.exec .loopRec [] [0] (some 18)))
  r15 : src.fetch ⟨31, 15⟩ = some (.reference (.exec .removeMessage [] []))
  r16 : src.fetch ⟨31, 16⟩ = some (.reference (.jump 17))
  r17 : src.fetch ⟨31, 17⟩ = some (.reference (.ret (.reg 0)))
  r18 : src.fetch ⟨31, 18⟩ = some (.reference (.jump 19))
  r19 : src.fetch ⟨31, 19⟩ = some (.reference (.waitTimeout 13 (.lit (.int 10))))
  r20 : src.fetch ⟨31, 20⟩ = some (.reference (.exec .recvTimeout [] []))
  r21 : src.fetch ⟨31, 21⟩ = some (.reference (.exec .move [.lit (.atom 2)] [0]))
  r22 : src.fetch ⟨31, 22⟩ = some (.reference (.jump 23))
  r23 : src.fetch ⟨31, 23⟩ = some (.reference (.ret (.reg 0)))
  r24 : src.fetch ⟨31, 24⟩ = some (.reference (.jump 25))
  r25 : src.fetch ⟨31, 25⟩ = some (.reference (.jump 26))
  r26 : src.fetch ⟨31, 26⟩ = some (.reference (.raise .error (.lit (.atom atomFunctionClause)) (.lit .nil)))
  r27 : src.fetch ⟨31, 27⟩ = some (.reference (.jump 28))
  r28 : src.fetch ⟨31, 28⟩ = some (.reference (.exec .requireExact [.reg 0, .lit (.atom 34)] [] (some 24)))
  r29 : src.fetch ⟨31, 29⟩ = some (.reference (.exec .move [.lit (.atom 2)] [0]))
  r30 : src.fetch ⟨31, 30⟩ = some (.reference (.ret (.reg 0)))
  r34 : src.fetch ⟨31, 34⟩ = some (.reference (.jump 35))
  r35 : src.fetch ⟨31, 35⟩ = some (.reference (.exec .move [.lit (.atom 31)] [0]))
  r36 : src.fetch ⟨31, 36⟩ = some (.reference (.callExt 25 36 [.reg 0] .tail))
  r40 : src.fetch ⟨31, 40⟩ = some (.reference (.jump 41))
  r41 : src.fetch ⟨31, 41⟩ = some (.reference (.exec .move [.reg 0] [1]))
  r42 : src.fetch ⟨31, 42⟩ = some (.reference (.exec .move [.lit (.atom 31)] [0]))
  r43 : src.fetch ⟨31, 43⟩ = some (.reference (.callExt 25 36 [.reg 0, .reg 1] .tail))

variable {World : Type}

/-! ## Steps of single instructions -/

section Steps

variable (runtime : Runtime World) (p : Program) {s : State World}

theorem jump_forward {target : Nat} (h : s.frame.point.pc < target) :
    jump runtime s target = .next [] (s.atPc target) := by
  unfold jump
  rw [ite_eq_right (Nat.not_le.mpr h)]

theorem jump_backward {target : Nat} (h : target ≤ s.frame.point.pc) :
    jump runtime s target = .next (s.charge runtime 1).1 ((s.charge runtime 1).2.atPc target) := by
  unfold jump
  rw [ite_eq_left h]

theorem exec_values {op : Prim} {args : List Src} {dsts : List Nat} {fail : Option Nat} {values results : List FullVal}
    {process : Process World} {tr : Trace} {regs : RegFile} (read : args.mapM (Src.read s.frame.regs) = some values)
    (run : op.eval runtime s.currentModule s.process values = .values results process tr)
    (write : s.frame.regs.writeMany dsts results = some regs) :
    exec runtime p s (.exec op args dsts fail) = .next tr { s.advance.withRegs regs with process } := by
  simp only [exec, read, run, write]

theorem exec_failed {op : Prim} {args : List Src} {dsts : List Nat} {target : Nat} {values : List FullVal}
    {exc : Exception} {process : Process World} {tr : Trace} (read : args.mapM (Src.read s.frame.regs) = some values)
    (run : op.eval runtime s.currentModule s.process values = .failed exc process tr) :
    exec runtime p s (.exec op args dsts (some target)) =
      TracedStep.prepend tr (jump runtime { s with process } target) := by
  simp only [exec, read, run]

end Steps

/-! ## The invariant -/

/-- The handler of the `try`. -/
def handler : Handler := ⟨1024, 11, .tryHandler⟩

/-- A state of module 31. -/
abbrev st (pc : Nat) (regs : RegFile) (handlers : List Handler) (caught : Option (Handler × Exception))
    (stack : List Continuation) (process : Process World) : State World :=
  ⟨⟨⟨31, pc⟩, regs, handlers, caught⟩, stack, process⟩

/-- The states a run from an export of `rt.beam` can be in. -/
inductive Inv : State World → Prop where
  /-- Outside the `try`, with a value in `x0`. -/
  | value {pc : Nat} {regs : RegFile} {process : Process World} {v : FullVal} :
      pc ∈ [3, 4, 5, 9, 10, 16, 17, 22, 23, 40, 41] → regs 0 = some v → Inv (st pc regs [] none [] process)
  /-- Outside the `try`, where no register is read. -/
  | free {pc : Nat} {regs : RegFile} {process : Process World} :
      pc ∈ [13, 14, 18, 19, 20, 21, 34, 35] → Inv (st pc regs [] none [] process)
  /-- Under the handler. -/
  | guarded {pc : Nat} {regs : RegFile} {process : Process World} {v : FullVal} :
      pc ∈ [6, 7, 8] → regs 0 = some v → Inv (st pc regs [handler] none [] process)
  /-- At the landing, with the exception caught. -/
  | landed {pc : Nat} {regs : RegFile} {process : Process World} {exc : Exception} :
      pc ∈ [11, 12] → Inv (st pc regs [] (some (handler, exc)) [] process)
  /-- A message is in `x0` and still in the mailbox. -/
  | peeked {regs : RegFile} {process : Process World} {v : FullVal} {msg : Message} :
      regs 0 = some v → process.mailbox.peeked = some msg → Inv (st 15 regs [] none [] process)
  /-- In `g/1`, called under the handler. -/
  | callee {pc : Nat} {regs saved : RegFile} {process : Process World} {v : FullVal} :
      pc ∈ [24, 25, 26, 27, 28, 29, 30] → regs 0 = some v →
      Inv (st pc regs [] none [⟨⟨⟨31, 8⟩, saved, [handler], none⟩, 0, none, none⟩] process)
  /-- Before the remote call of `module_info/0`. -/
  | info0 {regs : RegFile} {process : Process World} :
      regs 0 = some (.atom 31) → Inv (st 36 regs [] none [] process)
  /-- In `module_info/1`, with the argument moved. -/
  | info1 {regs : RegFile} {process : Process World} {v : FullVal} :
      regs 1 = some v → Inv (st 42 regs [] none [] process)
  /-- Before the remote call of `module_info/1`. -/
  | info2 {regs : RegFile} {process : Process World} {v : FullVal} :
      regs 0 = some (.atom 31) → regs 1 = some v → Inv (st 43 regs [] none [] process)

/-- A step that ends, or goes on or blocks inside the invariant. -/
def Good (r : TracedStep (State World)) : Prop :=
  (∃ tr s', r = .next tr s' ∧ Inv s') ∨ (∃ tr s', r = .blocked tr s' ∧ Inv s') ∨ ∃ tr final, r = .done tr final

theorem Good.next {r : TracedStep (State World)} {tr : Trace} {s' : State World} (h : r = .next tr s') (inv : Inv s') :
    Good r := .inl ⟨tr, s', h, inv⟩

theorem Good.ends {r : TracedStep (State World)} (h : ∃ tr final, r = .done tr final) : Good r := .inr (.inr h)

/-! ## The invariant is kept -/

section Kept

variable (runtime : Runtime World) {src : SourceProgram}

theorem good_value (shape : RtShape src) {pc : Nat} {regs : RegFile} {process : Process World} {v : FullVal}
    (at_ : pc ∈ [3, 4, 5, 9, 10, 16, 17, 22, 23, 40, 41]) (x0 : regs 0 = some v) :
    Good (sourceStep runtime src (st pc regs [] none [] process)) := by
  have ends : ∀ pc, exec runtime src.tables (st pc regs [] none [] process) (.ret (.reg 0)) =
      .done [.evReturn v] (.returned v) := by
    intro pc
    simp only [exec, Src.read, x0]
    rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at at_
  rcases at_ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [step_reference runtime (s := st 3 regs [] none [] process) shape.r3]
    exact .next (jump_forward runtime (by show 3 < 4; decide)) (.value (pc := 4) (by decide) x0)
  · rw [step_reference runtime (s := st 4 regs [] none [] process) shape.r4]
    exact .next (jump_forward runtime (by show 4 < 5; decide)) (.value (pc := 5) (by decide) x0)
  · rw [step_reference runtime (s := st 5 regs [] none [] process) shape.r5]
    exact .next (s' := st 6 regs [handler] none [] process) rfl (.guarded (by decide) x0)
  · rw [step_reference runtime (s := st 9 regs [] none [] process) shape.r9]
    exact .next (jump_forward runtime (by show 9 < 10; decide)) (.value (pc := 10) (by decide) x0)
  · rw [step_reference runtime (s := st 10 regs [] none [] process) shape.r10]
    exact .ends ⟨_, _, ends 10⟩
  · rw [step_reference runtime (s := st 16 regs [] none [] process) shape.r16]
    exact .next (jump_forward runtime (by show 16 < 17; decide)) (.value (pc := 17) (by decide) x0)
  · rw [step_reference runtime (s := st 17 regs [] none [] process) shape.r17]
    exact .ends ⟨_, _, ends 17⟩
  · rw [step_reference runtime (s := st 22 regs [] none [] process) shape.r22]
    exact .next (jump_forward runtime (by show 22 < 23; decide)) (.value (pc := 23) (by decide) x0)
  · rw [step_reference runtime (s := st 23 regs [] none [] process) shape.r23]
    exact .ends ⟨_, _, ends 23⟩
  · rw [step_reference runtime (s := st 40 regs [] none [] process) shape.r40]
    exact .next (jump_forward runtime (by show 40 < 41; decide)) (.value (pc := 41) (by decide) x0)
  · rw [step_reference runtime (s := st 41 regs [] none [] process) shape.r41]
    refine .next (exec_values runtime _ (values := [v]) (results := [v]) (process := process) (tr := [])
      (regs := regs.write 1 v) ?_ rfl rfl) (.info1 (v := v) ?_)
    · simp [Src.read, x0]
    · simp [RegFile.write]

theorem good_free (shape : RtShape src) {pc : Nat} {regs : RegFile} {process : Process World}
    (at_ : pc ∈ [13, 14, 18, 19, 20, 21, 34, 35]) :
    Good (sourceStep runtime src (st pc regs [] none [] process)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at at_
  rcases at_ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [step_reference runtime (s := st 13 regs [] none [] process) shape.r13]
    exact .next (jump_forward runtime (by show 13 < 14; decide)) (.free (pc := 14) (by decide))
  · rw [step_reference runtime (s := st 14 regs [] none [] process) shape.r14]
    have run : Prim.eval runtime 31 process .loopRec [] =
        match (runtime.lookIn process).mailbox.peek with
        | some msg => .values [msg.value] { runtime.lookIn process with
            mailbox := { (runtime.lookIn process).mailbox with peeked := some msg } }
        | none => .failed badarg { runtime.lookIn process with
            mailbox := { (runtime.lookIn process).mailbox with peeked := none } } := rfl
    rcases look : (runtime.lookIn process).mailbox.peek with _ | msg
    · rw [look] at run
      refine .next (tr := []) (s' := st 18 regs [] none [] { runtime.lookIn process with
          mailbox := { (runtime.lookIn process).mailbox with peeked := none } })
        ((exec_failed runtime _ (s := st 14 regs [] none [] process) (values := []) rfl run).trans ?_)
        (.free (by decide))
      rw [jump_forward runtime (by show 14 < 18; decide)]
      rfl
    · rw [look] at run
      exact .next (exec_values runtime _ (values := []) (regs := regs.write 0 msg.value) rfl run rfl)
        (.peeked (v := msg.value) (msg := msg) (by simp [RegFile.write]) rfl)
  · rw [step_reference runtime (s := st 18 regs [] none [] process) shape.r18]
    exact .next (jump_forward runtime (by show 18 < 19; decide)) (.free (pc := 19) (by decide))
  · rw [step_reference runtime (s := st 19 regs [] none [] process) shape.r19]
    show Good (waitTimeout runtime (st 19 regs [] none [] process) 13 (.int 10))
    have ten : timeoutValue runtime (.int 10) = some (some 10) := by
      show (if (0 : Int) ≤ 10 ∧ (10 : Int) ≤ 0xFFFF_FFFF then some (some (10 : Int).toNat) else none) = _
      rw [ite_eq_left (by decide)]
      rfl
    have finite : ¬ (some 10 : Option Nat) = some 0 := by decide
    unfold waitTimeout
    simp only [ten, finite, ↓reduceIte, Option.isSome_some]
    rcases runtime.wait process.world process.pid (some 10) with ⟨outcome, world⟩
    cases outcome with
    | arrived messages =>
      dsimp only
      rw [jump_backward runtime (by show 13 ≤ 19; decide)]
      exact .next rfl (.free (pc := 13) (by decide))
    | timedOut messages => exact .next rfl (.free (pc := 20) (by decide))
    | blocked => exact .inr (.inl ⟨_, _, rfl, .free (pc := 19) (by decide)⟩)
  · rw [step_reference runtime (s := st 20 regs [] none [] process) shape.r20]
    exact .next (exec_values runtime _ (values := []) (results := [])
      (process := { process with mailbox := process.mailbox.reset }) (tr := []) (regs := regs) rfl rfl rfl)
      (.free (pc := 21) (by decide))
  · rw [step_reference runtime (s := st 21 regs [] none [] process) shape.r21]
    exact .next (exec_values runtime _ (values := [.atom 2]) (results := [.atom 2]) (process := process) (tr := [])
      (regs := regs.write 0 (.atom 2)) rfl rfl rfl) (.value (pc := 22) (v := .atom 2) (by decide)
        (by simp [RegFile.write]))
  · rw [step_reference runtime (s := st 34 regs [] none [] process) shape.r34]
    exact .next (jump_forward runtime (by show 34 < 35; decide)) (.free (pc := 35) (by decide))
  · rw [step_reference runtime (s := st 35 regs [] none [] process) shape.r35]
    exact .next (exec_values runtime _ (values := [.atom 31]) (results := [.atom 31]) (process := process) (tr := [])
      (regs := regs.write 0 (.atom 31)) rfl rfl rfl) (.info0 (by simp [RegFile.write]))

theorem good_guarded (shape : RtShape src) {pc : Nat} {regs : RegFile} {process : Process World} {v : FullVal}
    (at_ : pc ∈ [6, 7, 8]) (x0 : regs 0 = some v) :
    Good (sourceStep runtime src (st pc regs [handler] none [] process)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at at_
  rcases at_ with rfl | rfl | rfl
  · rw [step_reference runtime (s := st 6 regs [handler] none [] process) shape.r6]
    exact .next (jump_forward runtime (by show 6 < 7; decide)) (.guarded (pc := 7) (by decide) x0)
  · rw [step_reference runtime (s := st 7 regs [handler] none [] process) shape.r7]
    have read : [Src.reg 0].mapM (Src.read regs) = some [v] := by simp [Src.read, x0]
    have run : exec runtime src.tables (st 7 regs [handler] none [] process) (.callLocal 27 [.reg 0] (.keep 0)) =
        callLocal runtime (st 7 regs [handler] none [] process) 27 [v] (.keep 0) := by
      simp only [exec, read]
    exact .next (run.trans rfl) (.callee (pc := 27) (saved := regs) (v := v) (by decide) rfl)
  · rw [step_reference runtime (s := st 8 regs [handler] none [] process) shape.r8]
    exact .next (s' := st 9 regs [] none [] process) rfl (.value (by decide) x0)

theorem good_landed (shape : RtShape src) {pc : Nat} {regs : RegFile} {process : Process World} {exc : Exception}
    (at_ : pc ∈ [11, 12]) :
    Good (sourceStep runtime src (st pc regs [] (some (handler, exc)) [] process)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at at_
  rcases at_ with rfl | rfl
  · rw [step_reference runtime (s := st 11 regs [] (some (handler, exc)) [] process) shape.r11]
    exact .next (jump_forward runtime (by show 11 < 12; decide)) (.landed (pc := 12) (by decide))
  · rw [step_reference runtime (s := st 12 regs [] (some (handler, exc)) [] process) shape.r12]
    exact .next (s' := st 13 _ [] none [] process) rfl (.free (by decide))

theorem good_peeked (shape : RtShape src) {regs : RegFile} {process : Process World} {v : FullVal} {msg : Message}
    (x0 : regs 0 = some v) (peeked : process.mailbox.peeked = some msg) :
    Good (sourceStep runtime src (st 15 regs [] none [] process)) := by
  rw [step_reference runtime (s := st 15 regs [] none [] process) shape.r15]
  obtain ⟨taken, rest, removed⟩ : ∃ taken rest, process.mailbox.remove = some (taken, rest) :=
    ⟨_, _, by rw [Mailbox.remove, peeked]; rfl⟩
  have run : Prim.eval runtime 31 process .removeMessage [] =
      match process.mailbox.remove with
      | some (msg, mailbox) => .values [] { process with mailbox } [.evRecv process.pid msg]
      | none => .malformed := rfl
  rw [removed] at run
  exact .next (exec_values runtime _ (values := []) (regs := regs) rfl run rfl) (.value (pc := 16) (by decide) x0)

theorem good_callee (shape : RtShape src) {pc : Nat} {regs saved : RegFile} {process : Process World} {v : FullVal}
    (at_ : pc ∈ [24, 25, 26, 27, 28, 29, 30]) (x0 : regs 0 = some v) :
    Good (sourceStep runtime src
      (st pc regs [] none [⟨⟨⟨31, 8⟩, saved, [handler], none⟩, 0, none, none⟩] process)) := by
  generalize callerIs : (⟨⟨⟨31, 8⟩, saved, [handler], none⟩, 0, none, none⟩ : Continuation) = caller
  have callee : ∀ {pc : Nat} {regs : RegFile} {process : Process World} {v : FullVal},
      pc ∈ [24, 25, 26, 27, 28, 29, 30] → regs 0 = some v → Inv (st pc regs [] none [caller] process) := by
    subst callerIs
    exact Inv.callee
  simp only [List.mem_cons, List.not_mem_nil, or_false] at at_
  rcases at_ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [step_reference runtime (s := st 24 regs [] none [caller] process) shape.r24]
    exact .next (jump_forward runtime (by show 24 < 25; decide)) (callee (pc := 25) (by decide) x0)
  · rw [step_reference runtime (s := st 25 regs [] none [caller] process) shape.r25]
    exact .next (jump_forward runtime (by show 25 < 26; decide)) (callee (pc := 26) (by decide) x0)
  · -- the exception unwinds to the caller, whose handler takes it
    rw [step_reference runtime (s := st 26 regs [] none [caller] process) shape.r26]
    subst callerIs
    refine .next (tr := []) (s' := st 11 saved [] (some (handler, ⟨.error, .atom atomFunctionClause, .nil⟩)) [] process)
      ?_ (.landed (by decide))
    simp [exec, Src.read, State.raise, unwind, handler]
  · rw [step_reference runtime (s := st 27 regs [] none [caller] process) shape.r27]
    exact .next (jump_forward runtime (by show 27 < 28; decide)) (callee (pc := 28) (by decide) x0)
  · rw [step_reference runtime (s := st 28 regs [] none [caller] process) shape.r28]
    have read : [Src.reg 0, .lit (.atom 34)].mapM (Src.read regs) = some [v, .atom 34] := by simp [Src.read, x0]
    have run : Prim.eval runtime 31 process .requireExact [v, .atom 34] =
        if v.exactEq (.atom 34) then .values [] process else .failed badarg process := rfl
    by_cases same : v.exactEq (.atom 34) = true
    · rw [ite_eq_left same] at run
      exact .next (exec_values runtime _ (regs := regs) read run rfl) (callee (pc := 29) (by decide) x0)
    · rw [ite_eq_right same] at run
      refine .next (tr := ((st 28 regs [] none [caller] process).charge runtime 1).1)
        (s' := st 24 regs [] none [caller] ((st 28 regs [] none [caller] process).charge runtime 1).2.process)
        ((exec_failed runtime _ (s := st 28 regs [] none [caller] process) read run).trans ?_)
        (callee (by decide) x0)
      rw [jump_backward runtime (by show 24 ≤ 28; decide)]
      rfl
  · rw [step_reference runtime (s := st 29 regs [] none [caller] process) shape.r29]
    exact .next (exec_values runtime _ (values := [.atom 2]) (results := [.atom 2]) (process := process) (tr := [])
      (regs := regs.write 0 (.atom 2)) rfl rfl rfl) (callee (pc := 30) (v := .atom 2) (by decide)
        (by simp [RegFile.write]))
  · rw [step_reference runtime (s := st 30 regs [] none [caller] process) shape.r30]
    subst callerIs
    have run : exec runtime src.tables
        (st 30 regs [] none [⟨⟨⟨31, 8⟩, saved, [handler], none⟩, 0, none, none⟩] process) (.ret (.reg 0)) =
        returnValue (st 30 regs [] none [⟨⟨⟨31, 8⟩, saved, [handler], none⟩, 0, none, none⟩] process) v := by
      simp only [exec, Src.read, x0]
    exact .next (s' := st 8 (saved.write 0 v) [handler] none [] process) (run.trans rfl)
      (.guarded (v := v) (by decide) (by simp [RegFile.write]))

theorem good_info0 (shape : RtShape src) {regs : RegFile} {process : Process World} (x0 : regs 0 = some (.atom 31)) :
    Good (sourceStep runtime src (st 36 regs [] none [] process)) := by
  rw [step_reference runtime (s := st 36 regs [] none [] process) shape.r36]
  have read : [Src.reg 0].mapM (Src.read regs) = some [.atom 31] := by simp [Src.read, x0]
  have run : exec runtime src.tables (st 36 regs [] none [] process) (.callExt 25 36 [.reg 0] .tail) =
      callExt runtime src.tables.exports src.tables.funs (st 36 regs [] none [] process) 25 36 [.atom 31] .tail := by
    simp only [exec, read]
  rw [run]
  exact .ends (callExt_tail_ends runtime _ _ _ 25 36 [.atom 31] rfl rfl (fun pc => shape.builtin 1 pc)
    (by simp [Runtime.isApply]))

theorem good_info1 (shape : RtShape src) {regs : RegFile} {process : Process World} {v : FullVal}
    (x1 : regs 1 = some v) : Good (sourceStep runtime src (st 42 regs [] none [] process)) := by
  rw [step_reference runtime (s := st 42 regs [] none [] process) shape.r42]
  exact .next (exec_values runtime _ (values := [.atom 31]) (results := [.atom 31]) (process := process) (tr := [])
    (regs := regs.write 0 (.atom 31)) rfl rfl rfl) (.info2 (v := v) (by simp [RegFile.write])
      (by simp [RegFile.write, x1]))

theorem good_info2 (shape : RtShape src) {regs : RegFile} {process : Process World} {v : FullVal}
    (x0 : regs 0 = some (.atom 31)) (x1 : regs 1 = some v) :
    Good (sourceStep runtime src (st 43 regs [] none [] process)) := by
  rw [step_reference runtime (s := st 43 regs [] none [] process) shape.r43]
  have read : [Src.reg 0, .reg 1].mapM (Src.read regs) = some [.atom 31, v] := by simp [Src.read, x0, x1]
  have run : exec runtime src.tables (st 43 regs [] none [] process) (.callExt 25 36 [.reg 0, .reg 1] .tail) =
      callExt runtime src.tables.exports src.tables.funs (st 43 regs [] none [] process) 25 36 [.atom 31, v] .tail := by
    simp only [exec, read]
  rw [run]
  exact .ends (callExt_tail_ends_atom2 runtime _ _ _ 25 36 31 v rfl rfl (fun pc => shape.builtin 2 pc))

theorem good (shape : RtShape src) {s : State World} (inv : Inv s) : Good (sourceStep runtime src s) := by
  cases inv with
  | value at_ x0 => exact good_value runtime shape at_ x0
  | free at_ => exact good_free runtime shape at_
  | guarded at_ x0 => exact good_guarded runtime shape at_ x0
  | landed at_ => exact good_landed runtime shape at_
  | peeked x0 has => exact good_peeked runtime shape x0 has
  | callee at_ x0 => exact good_callee runtime shape at_ x0
  | info0 x0 => exact good_info0 runtime shape x0
  | info1 x1 => exact good_info1 runtime shape x1
  | info2 x0 x1 => exact good_info2 runtime shape x0 x1

end Kept

/-! ## Safety -/

theorem inv_segment (runtime : Runtime World) {src : SourceProgram} (shape : RtShape src) {s t : State World} {n : Nat}
    {trace : Trace} (run : Segment (resumeStep (sourceStep runtime src)) s n trace t) (inv : Inv s) : Inv t := by
  induction run with
  | nil => exact inv
  | cons first _ next =>
    refine next ?_
    rcases good runtime shape inv with ⟨tr, s', h, inv'⟩ | ⟨tr, s', h, inv'⟩ | ⟨tr, final, h⟩
    · rw [resumeStep_next h] at first
      cases first
      exact inv'
    · rw [resumeStep_blocked h] at first
      cases first
      exact inv'
    · rw [resumeStep_done h] at first
      cases first

/-- **No run of `rt.beam` from any export gets stuck**, on every runtime. -/
theorem rt_safeFrom {src : SourceProgram} (shape : RtShape src) (runtime : Runtime World)
    (call : BeamcProofs.Opt.FullPassSound.ExportedCall) (process : Process World) (start : State World)
    (boot : SourceBoot src call process start) : SafeFrom (sourceStep runtime src) start := by
  obtain ⟨modAtom, funAtom, args⟩ := call
  obtain ⟨pc, exported, rfl⟩ := boot
  dsimp only at exported ⊢
  obtain ⟨rfl, which⟩ := shape.entry _ _ _ _ exported
  have inv : Inv (State.initial ⟨31, pc⟩ process args) := by
    rcases which with ⟨one, rfl⟩ | ⟨-, rfl⟩ | ⟨one, rfl⟩
    · rcases args with _ | ⟨v, _ | ⟨_, _⟩⟩ <;> simp at one
      exact .value (v := v) (by decide) rfl
    · exact .free (by decide)
    · rcases args with _ | ⟨v, _ | ⟨_, _⟩⟩ <;> simp at one
      exact .value (v := v) (by decide) rfl
  intro n trace s run stuck
  rcases good runtime shape (inv_segment runtime shape run inv) with ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, _, h⟩ <;>
    rw [h] at stuck <;> cases stuck

/-- The shape survives the renaming of local functions. -/
theorem RtShape.canonical {src : SourceProgram} (shape : RtShape src) (names : LiftSourceNames.ModuleNames) :
    RtShape (LiftSourceNames.canonicalModules names src) := by
  have fetch := LiftSourceNames.canonical_fetch names src
  have ex := LiftSourceNames.canonical_exports names src
  constructor
  · rw [ex]; exact shape.entry
  · rw [ex]; exact shape.builtin
  · rw [fetch, shape.r3]; rfl
  · rw [fetch, shape.r4]; rfl
  · rw [fetch, shape.r5]; rfl
  · rw [fetch, shape.r6]; rfl
  · rw [fetch, shape.r7]; rfl
  · rw [fetch, shape.r8]; rfl
  · rw [fetch, shape.r9]; rfl
  · rw [fetch, shape.r10]; rfl
  · rw [fetch, shape.r11]; rfl
  · rw [fetch, shape.r12]; rfl
  · rw [fetch, shape.r13]; rfl
  · rw [fetch, shape.r14]; rfl
  · rw [fetch, shape.r15]; rfl
  · rw [fetch, shape.r16]; rfl
  · rw [fetch, shape.r17]; rfl
  · rw [fetch, shape.r18]; rfl
  · rw [fetch, shape.r19]; rfl
  · rw [fetch, shape.r20]; rfl
  · rw [fetch, shape.r21]; rfl
  · rw [fetch, shape.r22]; rfl
  · rw [fetch, shape.r23]; rfl
  · rw [fetch, shape.r24]; rfl
  · rw [fetch, shape.r25]; rfl
  · rw [fetch, shape.r26]; rfl
  · rw [fetch, shape.r27]; rfl
  · rw [fetch, shape.r28]; rfl
  · rw [fetch, shape.r29]; rfl
  · rw [fetch, shape.r30]; rfl
  · rw [fetch, shape.r34]; rfl
  · rw [fetch, shape.r35]; rfl
  · rw [fetch, shape.r36]; rfl
  · rw [fetch, shape.r40]; rfl
  · rw [fetch, shape.r41]; rfl
  · rw [fetch, shape.r42]; rfl
  · rw [fetch, shape.r43]; rfl

end BeamcProofs.Top.Rt.Safe
