import BeamcProofs.Spec.FullSsaSpec
import BeamcProofs.Spec.ApplyFree

/-!
# Every FullSsa step keeps `ApplyFree` (APPLY-VIA-CALLFUN-MACH step 3)

`State.ApplyFree names s`: no value of the source state (the registers and caught exception of
every frame, the messages of the mailbox) holds an export fun naming `erlang:apply/2,3` or a
`.legacy` fun. `step_applyFree`: a step of a program whose constants and static operands are
`ApplyFree` (`Program.ApplyFree`) keeps it, when

* every builtin event of the step names a builtin of `applyFreeBasis` (`TraceBifsOk`): the source
  semantics has no runtime gate, so an `apply` may reach any builtin; in a certified run the gate
  (R-RT-BIF-GATE) fail-stops the instance at a builtin outside `ADMITTED` before it returns, which
  step 5 uses to discharge this condition; pure-table builtins emit no event and keep `ApplyFree`
  by `inlineBifOutcome_applyFree`;
* the trusted clause R-RT-BIF-APPLYFREE holds (`AdmittedBifsApplyFree`);
* a failed `send` raises an `ApplyFree` exception (`SendApplyFree`), and messages from other
  processes are `ApplyFree` (`ArrivalsApplyFree`): both are oracle facts the single-process model
  cannot prove; step 5 names them (lead's ruling 12-20 12:15).
-/

namespace BeamcProofs.Sim.ApplyFree

open BeamcProofs.Spec FullMachine FullSsa

variable {World : Type} (names : Nat → String)

/-- Every register value is `ApplyFree`. -/
def RegFile.ApplyFree (regs : RegFile) : Prop := ∀ slot v, regs slot = some v → v.ApplyFree names

/-- A frame's registers and caught exception. -/
def Frame.ApplyFree (frame : Frame) : Prop :=
  RegFile.ApplyFree names frame.regs ∧ ∀ h e, frame.caught = some (h, e) → e.ApplyFree names

/-- The whole source state. -/
def State.ApplyFree (s : State World) : Prop :=
  Frame.ApplyFree names s.frame ∧ (∀ c ∈ s.stack, Frame.ApplyFree names c.frame) ∧
    s.process.mailbox.ApplyFree names

/-- An instance's end: the returned value or the exception. -/
def Final.ApplyFree : Final → Prop
  | .returned v => v.ApplyFree names
  | .exited e => e.ApplyFree names

/-- The state (or final value) a step reaches. -/
def StepApplyFree : TracedStep (State World) → Prop
  | .next _ s => State.ApplyFree names s
  | .blocked _ s => State.ApplyFree names s
  | .done _ final => Final.ApplyFree names final
  | .stuck => True

variable {names}

theorem regs_write {regs : RegFile} (h : RegFile.ApplyFree names regs) {slot : Nat} {v : FullVal}
    (hv : v.ApplyFree names) : RegFile.ApplyFree names (regs.write slot v) := by
  intro q w hq
  unfold RegFile.write at hq
  split at hq
  · cases hq; exact hv
  · exact h q w hq

theorem regs_writeMany :
    ∀ {regs : RegFile} {dsts : List Nat} {vals : List FullVal} {out : RegFile},
      RegFile.ApplyFree names regs → (∀ v ∈ vals, v.ApplyFree names) →
      regs.writeMany dsts vals = some out → RegFile.ApplyFree names out
  | regs, [], [], out, h, _, hw => by simp [RegFile.writeMany] at hw; subst hw; exact h
  | regs, d :: ds, v :: vs, out, h, hv, hw => by
    simp only [RegFile.writeMany] at hw
    exact regs_writeMany (regs_write h (hv v (List.mem_cons_self ..)))
      (fun x hx => hv x (List.mem_cons_of_mem _ hx)) hw
  | _, [], _ :: _, _, _, _, hw => by simp [RegFile.writeMany] at hw
  | _, _ :: _, [], _, _, _, hw => by simp [RegFile.writeMany] at hw

theorem regs_ofList {args : List FullVal} (h : ∀ v ∈ args, v.ApplyFree names) :
    RegFile.ApplyFree names (fun n => args[n]?) := by
  intro q w hq
  exact h w (List.mem_of_getElem? hq)

theorem state_charge {s : State World} (h : State.ApplyFree names s) (runtime : Runtime World)
    (cost : Nat) : State.ApplyFree names (s.charge runtime cost).2 := h

theorem state_atPc {s : State World} (h : State.ApplyFree names s) (pc : Nat) :
    State.ApplyFree names (s.atPc pc) := h

theorem state_advance {s : State World} (h : State.ApplyFree names s) :
    State.ApplyFree names s.advance := h

theorem state_withRegs {s : State World} (h : State.ApplyFree names s) {regs : RegFile}
    (hr : RegFile.ApplyFree names regs) : State.ApplyFree names (s.withRegs regs) :=
  ⟨⟨hr, h.1.2⟩, h.2⟩

theorem step_prepend {x : TracedStep (State World)} (h : StepApplyFree names x) (tr : Trace) :
    StepApplyFree names (x.prepend tr) := by
  cases x <;> exact h

theorem jump_applyFree {s : State World} (h : State.ApplyFree names s) (runtime : Runtime World)
    (target : Nat) : StepApplyFree names (jump runtime s target) := by
  unfold jump
  split
  · exact h
  · exact h

theorem unwind_applyFree (process : Process World) (hmb : process.mailbox.ApplyFree names)
    (exc : Exception) (he : exc.ApplyFree names) :
    ∀ (frame : Frame) (stack : List Continuation), Frame.ApplyFree names frame →
      (∀ c ∈ stack, Frame.ApplyFree names c.frame) →
      StepApplyFree names (unwind process exc frame stack)
  | frame, stack, hf, hs => by
    rw [unwind.eq_def]
    dsimp only
    split
    · refine ⟨⟨hf.1, ?_⟩, hs, hmb⟩
      intro h' e' hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨-, rfl⟩ := hc
      exact he
    · split
      · exact he
      · rename_i caller rest
        split
        · refine ⟨⟨(hs caller (List.mem_cons_self ..)).1, ?_⟩,
            fun c hc => hs c (List.mem_cons_of_mem _ hc), hmb⟩
          intro h' e' hc
          simp only [Option.some.injEq, Prod.mk.injEq] at hc
          obtain ⟨-, rfl⟩ := hc
          exact he
        · exact unwind_applyFree process hmb exc he caller.frame rest
            (hs caller (List.mem_cons_self ..)) (fun c hc => hs c (List.mem_cons_of_mem _ hc))
  termination_by _ stack => stack.length

theorem raise_applyFree {s : State World} (h : State.ApplyFree names s) {exc : Exception}
    (he : exc.ApplyFree names) : StepApplyFree names (s.raise exc) :=
  unwind_applyFree _ h.2.2 exc he s.frame s.stack h.1 h.2.1

theorem enterCall_applyFree {s : State World} (h : State.ApplyFree names s) (point : Point)
    {args : List FullVal} (ha : ∀ v ∈ args, v.ApplyFree names) (mode : CallMode) :
    StepApplyFree names (enterCall s point args mode) := by
  unfold enterCall
  refine ⟨⟨regs_ofList ha, fun _ _ hc => by cases hc⟩, ?_, h.2.2⟩
  cases mode with
  | tail => exact h.2.1
  | keep dst =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact h.2.1 c hc
  | keepMany dsts =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact h.2.1 c hc

theorem returnValues_applyFree {s : State World} (h : State.ApplyFree names s)
    {values : List FullVal} (hv : ∀ v ∈ values, v.ApplyFree names) :
    StepApplyFree names (returnValues s values) := by
  unfold returnValues
  split
  · split
    · exact hv _ (List.mem_singleton_self _)
    · trivial
  · rename_i caller stack hstack
    split
    · rename_i regs hw
      have hst : ∀ c ∈ caller :: stack, Frame.ApplyFree names c.frame := by
        rw [← hstack]; exact h.2.1
      have hc := hst caller (List.mem_cons_self ..)
      exact ⟨⟨regs_writeMany hc.1 hv hw, hc.2⟩, fun c hm => hst c (List.mem_cons_of_mem _ hm),
        h.2.2⟩
    · trivial

theorem returnValue_applyFree {s : State World} (h : State.ApplyFree names s) {v : FullVal}
    (hv : v.ApplyFree names) : StepApplyFree names (returnValue s v) :=
  returnValues_applyFree h (by simpa using hv)

theorem returnCall_applyFree {s : State World} (h : State.ApplyFree names s) (mode : CallMode)
    {v : FullVal} (hv : v.ApplyFree names) : StepApplyFree names (returnCall s mode v) := by
  unfold returnCall
  split
  · exact returnValue_applyFree h hv
  · exact state_withRegs h (regs_write h.1.1 hv)
  · exact state_withRegs h (regs_write h.1.1 hv)
  · trivial

theorem pushHandler_applyFree {s : State World} (h : State.ApplyFree names s) (slot target : Nat)
    (kind : HandlerKind) : StepApplyFree names (pushHandler s slot target kind) :=
  ⟨⟨h.1.1, h.1.2⟩, h.2⟩

theorem popHandler_applyFree {s : State World} (h : State.ApplyFree names s) (slot : Nat)
    (kind : HandlerKind) : StepApplyFree names (popHandler s slot kind) := by
  unfold popHandler
  split
  · split
    · exact ⟨⟨h.1.1, h.1.2⟩, h.2⟩
    · trivial
  · trivial

theorem tryCase_applyFree {s : State World} (h : State.ApplyFree names s) (slot : Nat) :
    StepApplyFree names (tryCase s slot) := by
  unfold tryCase
  split
  · rename_i handler exc hc
    have he := h.1.2 handler exc hc
    split
    · refine ⟨⟨?_, fun _ _ hc' => by cases hc'⟩, h.2⟩
      exact regs_write (regs_write (regs_write h.1.1 (.atom _)) he.1) (.rawStacktrace he.2)
    · trivial
  · trivial

theorem catchEnd_applyFree {s : State World} (h : State.ApplyFree names s) (runtime : Runtime World)
    (slot : Nat) : StepApplyFree names (catchEnd runtime s slot) := by
  unfold catchEnd
  split
  · rename_i handler exc hc
    have he := h.1.2 handler exc hc
    split
    · refine ⟨⟨regs_write h.1.1 ?_, fun _ _ hc' => by cases hc'⟩, h.2⟩
      split
      · exact he.1
      · refine .tuple ?_
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact .atom _
        · exact he.1
      · refine .tuple ?_
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact .atom _
        · refine .tuple ?_
          intro y hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · exact he.1
          · exact he.2
    · trivial
  · exact popHandler_applyFree h slot .catchHandler

end BeamcProofs.Sim.ApplyFree
