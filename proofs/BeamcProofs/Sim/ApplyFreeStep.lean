import Batteries.Tactic.OpenPrivate
import BeamcProofs.Spec.FullSsaSpec
import BeamcProofs.Spec.ApplyFree

/-!
# Every FullSsa step keeps `ApplyFree` (APPLY-VIA-CALLFUN-MACH step 3)

`State.ApplyFree names ok s`: no value of the source state (the registers and caught exception of
every frame, the messages of the mailbox) holds an export fun naming `erlang:apply/2,3` or a
`.legacy` fun, and the world is `ok`. `step_ok`: a step of a program whose constants and static operands are
`ApplyFree` (`Program.ApplyFree`) keeps it, when

* every builtin event of the step names a builtin of `applyFreeBasis` (`TraceOk`): the source
  semantics has no runtime gate, so an `apply` may reach any builtin; in a certified run the gate
  (R-RT-BIF-GATE) fail-stops the instance at a builtin outside `ADMITTED` before it returns, which
  step 5 uses to discharge this condition; pure-table builtins emit no event and keep `ApplyFree`
  by `pureOutcome_applyFree`;
* the world is one an invariant holds of that every oracle call keeps, and from which every call
  answers `ApplyFree` values (`WorldStoreApplyFree`, trusted: R-RT-BIF-APPLYFREE). The invariant is
  part of `State.ApplyFree`, so a run needs it only of the world it starts in (`StartsApplyFree`).
-/

namespace BeamcProofs.Sim.ApplyFree

open BeamcProofs.Spec FullMachine FullSsa

variable {World : Type} (names : Nat → String)

/-- Every register value is `ApplyFree`. -/
def RegFile.ApplyFree (regs : RegFile) : Prop := ∀ slot v, regs slot = some v → v.ApplyFree names

/-- A frame's registers and caught exception. -/
def Frame.ApplyFree (frame : Frame) : Prop :=
  RegFile.ApplyFree names frame.regs ∧ ∀ h e, frame.caught = some (h, e) → e.ApplyFree names

/-- The whole source state, `ok` said of its world. -/
def State.ApplyFree (ok : World → Prop) (s : State World) : Prop :=
  Frame.ApplyFree names s.frame ∧ (∀ c ∈ s.stack, Frame.ApplyFree names c.frame) ∧
    s.process.mailbox.ApplyFree names ∧ ok s.process.world

/-- An instance's end: the returned value or the exception. -/
def Final.ApplyFree : Final → Prop
  | .returned v => v.ApplyFree names
  | .exited e => e.ApplyFree names

/-- The state (or final value) a step reaches. -/
def StepApplyFree (ok : World → Prop) : TracedStep (State World) → Prop
  | .next _ s => State.ApplyFree names ok s
  | .blocked _ s => State.ApplyFree names ok s
  | .done _ final => Final.ApplyFree names final
  | .stuck => True

variable {names} {ok : World → Prop}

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

theorem state_charge {s : State World} (h : State.ApplyFree names ok s) (runtime : Runtime World)
    (cost : Nat) : State.ApplyFree names ok (s.charge runtime cost).2 := h

theorem state_atPc {s : State World} (h : State.ApplyFree names ok s) (pc : Nat) :
    State.ApplyFree names ok (s.atPc pc) := h

theorem state_advance {s : State World} (h : State.ApplyFree names ok s) :
    State.ApplyFree names ok s.advance := h

theorem state_withRegs {s : State World} (h : State.ApplyFree names ok s) {regs : RegFile}
    (hr : RegFile.ApplyFree names regs) : State.ApplyFree names ok (s.withRegs regs) :=
  ⟨⟨hr, h.1.2⟩, h.2⟩

theorem step_prepend {x : TracedStep (State World)} (h : StepApplyFree names ok x) (tr : Trace) :
    StepApplyFree names ok (x.prepend tr) := by
  cases x <;> exact h

theorem jump_applyFree {s : State World} (h : State.ApplyFree names ok s) (runtime : Runtime World)
    (target : Nat) : StepApplyFree names ok (jump runtime s target) := by
  unfold jump
  split
  · exact h
  · exact h

theorem unwind_applyFree (process : Process World)
    (hmb : process.mailbox.ApplyFree names ∧ ok process.world) (exc : Exception) (he : exc.ApplyFree names) :
    ∀ (frame : Frame) (stack : List Continuation), Frame.ApplyFree names frame →
      (∀ c ∈ stack, Frame.ApplyFree names c.frame) →
      StepApplyFree names ok (unwind process exc frame stack)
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

theorem raise_applyFree {s : State World} (h : State.ApplyFree names ok s) {exc : Exception}
    (he : exc.ApplyFree names) : StepApplyFree names ok (s.raise exc) :=
  unwind_applyFree _ h.2.2 exc he s.frame s.stack h.1 h.2.1

theorem enterCall_applyFree {s : State World} (h : State.ApplyFree names ok s) (point : Point)
    {args : List FullVal} (ha : ∀ v ∈ args, v.ApplyFree names) (mode : CallMode) :
    StepApplyFree names ok (enterCall s point args mode) := by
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

theorem returnValues_applyFree {s : State World} (h : State.ApplyFree names ok s)
    {values : List FullVal} (hv : ∀ v ∈ values, v.ApplyFree names) :
    StepApplyFree names ok (returnValues s values) := by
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

theorem returnValue_applyFree {s : State World} (h : State.ApplyFree names ok s) {v : FullVal}
    (hv : v.ApplyFree names) : StepApplyFree names ok (returnValue s v) :=
  returnValues_applyFree h (by simpa using hv)

theorem returnCall_applyFree {s : State World} (h : State.ApplyFree names ok s) (mode : CallMode)
    {v : FullVal} (hv : v.ApplyFree names) : StepApplyFree names ok (returnCall s mode v) := by
  unfold returnCall
  split
  · exact returnValue_applyFree h hv
  · exact state_withRegs h (regs_write h.1.1 hv)
  · exact state_withRegs h (regs_write h.1.1 hv)
  · trivial

theorem pushHandler_applyFree {s : State World} (h : State.ApplyFree names ok s) (slot target : Nat)
    (kind : HandlerKind) : StepApplyFree names ok (pushHandler s slot target kind) :=
  ⟨⟨h.1.1, h.1.2⟩, h.2⟩

theorem popHandler_applyFree {s : State World} (h : State.ApplyFree names ok s) (slot : Nat)
    (kind : HandlerKind) : StepApplyFree names ok (popHandler s slot kind) := by
  unfold popHandler
  split
  · split
    · exact ⟨⟨h.1.1, h.1.2⟩, h.2⟩
    · trivial
  · trivial

theorem tryCase_applyFree {s : State World} (h : State.ApplyFree names ok s) (slot : Nat) :
    StepApplyFree names ok (tryCase s slot) := by
  unfold tryCase
  split
  · rename_i handler exc hc
    have he := h.1.2 handler exc hc
    split
    · refine ⟨⟨?_, fun _ _ hc' => by cases hc'⟩, h.2⟩
      exact regs_write (regs_write (regs_write h.1.1 (.atom _)) he.1) (.rawStacktrace he.2)
    · trivial
  · trivial

theorem catchEnd_applyFree {s : State World} (h : State.ApplyFree names ok s) (runtime : Runtime World)
    (slot : Nat) : StepApplyFree names ok (catchEnd runtime s slot) := by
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

/-! ## Builtin events and the oracle premises -/

variable (names) in
/-- A builtin event names a builtin of `applyFreeBasis`. -/
def BifEventOk : Event → Prop
  | .evBif _ m f args _ => (names m, names f, args.length) ∈ applyFreeBasis
  | _ => True

variable (names) in
/-- Every builtin event of a trace names a builtin of `applyFreeBasis` (in a certified run, the
gate R-RT-BIF-GATE ends the instance before any other builtin returns). -/
def TraceOk (tr : Trace) : Prop := ∀ e ∈ tr, BifEventOk names e

/-- The trace of a step. -/
def stepTrace : TracedStep (State World) → Trace
  | .next tr _ | .done tr _ | .blocked tr _ => tr
  | .stuck => []

variable (names) in
/-- `StepApplyFree` when the step's builtin events are admitted. -/
def StepOk (ok : World → Prop) (x : TracedStep (State World)) : Prop :=
  TraceOk names (stepTrace x) → StepApplyFree names ok x

/-- **Fetches keep the invariant** (the machine fetches at rows the source does not, `MachRel.ahead`):
every message and exit they bring is `ApplyFree`, and the world after them is `ok`. -/
theorem WorldStoreApplyFree.fetches {names : Nat → String} {runtime : Runtime World}
    {ok : World → Prop} (h : WorldStoreApplyFree names runtime ok) {pid : EntityId} {w w' : World}
    {msgs : List (Bool × FullVal)} {exit : Option FullVal}
    (hf : runtime.Fetches pid w msgs exit w') (hw : ok w) :
    (∀ m ∈ msgs, m.2.ApplyFree names) ∧ (∀ e, exit = some e → e.ApplyFree names) ∧ ok w' := by
  induction hf with
  | done w => exact ⟨fun _ hm => (by cases hm), fun _ he => (by cases he), hw⟩
  | @fetch w w₁ w' f msgs exit hstep _ ih =>
    obtain ⟨hm, he, hw₁⟩ := h.fetch w pid hw
    rw [hstep.1] at hm he hw₁
    obtain ⟨im, ie, iw⟩ := ih hw₁
    refine ⟨fun m hin => ?_, fun e hx => ?_, iw⟩
    · rcases List.mem_append.mp hin with hin | hin
      · exact hm m hin
      · exact im m hin
    · cases hfe : f.exit with
      | some x => rw [hfe] at hx; simp only [Option.orElse_some, Option.some.injEq] at hx
                  exact hx ▸ he x hfe
      | none => rw [hfe] at hx; exact ie e (by simpa using hx)

theorem stepOk_of {x : TracedStep (State World)} (h : StepApplyFree names ok x) : StepOk names ok x :=
  fun _ => h

theorem stepOk_prepend {x : TracedStep (State World)} (h : StepOk names ok x) (tr : Trace) :
    StepOk names ok (x.prepend tr) := by
  intro ht
  apply step_prepend
  apply h
  cases x <;> simp only [TracedStep.prepend, stepTrace] at ht ⊢
  all_goals first | trivial | exact fun e he => ht e (List.mem_append_right _ he)

theorem stepOk_prepend_of {x : TracedStep (State World)} {t : Trace}
    (hx : TraceOk names t → StepApplyFree names ok x) : StepOk names ok (x.prepend t) := by
  intro ht
  cases x with
  | stuck => trivial
  | next tr s => exact hx (fun e he => ht e (by simp [TracedStep.prepend, stepTrace, he]))
  | done tr fin => exact hx (fun e he => ht e (by simp [TracedStep.prepend, stepTrace, he]))
  | blocked tr s => exact hx (fun e he => ht e (by simp [TracedStep.prepend, stepTrace, he]))

/-- `bifStep_ok` with the world: pure-table builtins leave the world as it is. -/
theorem bifStep_ok {runtime : Runtime World}
    {ok : World → Prop} (h : WorldStoreApplyFree names runtime ok) {world : World} (hok : ok world)
    {callerMod m f : Nat} {args : List FullVal} (ha : ∀ a ∈ args, a.ApplyFree names)
    (htr : TraceOk names (runtime.bifStep world callerMod m f args).2.2) :
    (runtime.bifStep world callerMod m f args).1.ApplyFree names ∧
      ok (runtime.bifStep world callerMod m f args).2.1 := by
  cases hp : pureOutcome runtime.atomNames m f args with
  | none =>
    refine h.builtin world callerMod m f args hok ?_ ha
    unfold Runtime.bifStep at htr
    simp only [hp] at htr
    exact htr _ (List.mem_singleton_self _)
  | some outcome =>
    unfold Runtime.bifStep
    simp only [hp]
    exact ⟨pureOutcome_applyFree ha hp, hok⟩

theorem bifCall_ok {runtime : Runtime World}
    {ok : World → Prop} (h : WorldStoreApplyFree names runtime ok) {process : Process World}
    (hok : ok process.world) {callerMod m f : Nat} {args : List FullVal} (ha : ∀ a ∈ args, a.ApplyFree names)
    (htr : TraceOk names (runtime.bifCall process callerMod m f args).2.2) :
    (runtime.bifCall process callerMod m f args).1.ApplyFree names ∧
      ok (runtime.bifCall process callerMod m f args).2.1 :=
  bifStep_ok h hok (bifArgs_af runtime process m f ha) htr

theorem mailbox_enqueue {mb : Mailbox} (h : mb.ApplyFree names) (prio : Bool) {v : FullVal}
    (hv : v.ApplyFree names) : (mb.enqueue prio v).ApplyFree names := by
  refine ⟨fun m hm => ?_, h.2⟩
  simp only [Mailbox.enqueue, List.mem_append, List.mem_singleton] at hm
  rcases hm with hm | rfl
  · exact h.1 m hm
  · exact hv

theorem mailbox_enqueueAll :
    ∀ (msgs : List (Bool × FullVal)) {mb : Mailbox}, mb.ApplyFree names →
      (∀ m ∈ msgs, m.2.ApplyFree names) →
      (msgs.foldl (fun mb (priority, msg) => mb.enqueue priority msg) mb).ApplyFree names
  | [], _, h, _ => h
  | (p, v) :: rest, mb, h, hm => by
    simp only [List.foldl_cons]
    exact mailbox_enqueueAll rest (mailbox_enqueue h p (hm _ (List.mem_cons_self ..)))
      (fun m h' => hm m (List.mem_cons_of_mem _ h'))

/-! ## Calls -/

theorem forall₂_mem_right' {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ b ∈ l2, ∃ a ∈ l1, R a b
  | _, _, .nil, _, hb => by cases hb
  | _, _, .cons hr rest, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self .., hr⟩
    · obtain ⟨a, ha, r⟩ := forall₂_mem_right' rest b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, r⟩

theorem af_ofBool' (boxed b : Bool) : (FullVal.ofBool boxed b).ApplyFree names := by
  cases boxed <;> cases b <;> simp [FullVal.ofBool]


theorem af_list_cons {args : List FullVal} (ha : ∀ a ∈ args, a.ApplyFree names) :
    (args.foldr FullVal.cons .nil).ApplyFree names := by
  induction args with
  | nil => exact .nil
  | cons a rest ih =>
    exact .cons (ha a (List.mem_cons_self ..)) (ih fun x hx => ha x (List.mem_cons_of_mem _ hx))

theorem lookIn_applyFree {runtime : Runtime World} (hw : WorldStoreApplyFree names runtime ok)
    {process : Process World} (h : process.mailbox.ApplyFree names ∧ ok process.world) :
    (runtime.lookIn process).mailbox.ApplyFree names ∧ ok (runtime.lookIn process).world := by
  unfold Runtime.lookIn
  split
  · exact h
  · rename_i msgs w hl
    have hlook := hw.look _ _ msgs w h.2 hl
    exact ⟨mailbox_enqueueAll msgs h.1 hlook.1, hlook.2⟩

theorem mailbox_af_reset' {mb : Mailbox} (h : mb.ApplyFree names) : mb.reset.ApplyFree names :=
  ⟨h.1, fun _ hm => by cases hm⟩

/-- What a poll of a wait leaves (`Runtime.waitIn`). -/
theorem waitIn_applyFree {runtime : Runtime World} (hw : WorldStoreApplyFree names runtime ok)
    {process : Process World} (h : process.mailbox.ApplyFree names ∧ ok process.world) (duration : Option Nat) :
    (runtime.waitIn process duration).process.mailbox.ApplyFree names ∧
      ok (runtime.waitIn process duration).process.world := by
  unfold Runtime.waitIn
  split
  · exact h
  · rename_i messages world looked
    have came := hw.look _ _ messages world h.2 looked
    have kept := mailbox_enqueueAll messages h.1 came.1
    dsimp only
    split
    · exact ⟨⟨kept.1, kept.2⟩, came.2⟩
    · split
      · exact ⟨mailbox_af_reset' kept, came.2⟩
      · split
        · exact ⟨⟨kept.1, kept.2⟩, came.2⟩
        · exact ⟨kept, came.2⟩


theorem properList_applyFree :
    ∀ (v : FullVal) {xs : List FullVal}, v.ApplyFree names → v.properList? = some xs →
      ∀ x ∈ xs, x.ApplyFree names
  | .nil, xs, _, h => by
    simp only [FullVal.properList?, Option.some.injEq] at h; subst h; simp
  | .cons hd tl, xs, hv, h => by
    simp only [FullVal.properList?, Option.map_eq_some_iff] at h
    obtain ⟨xs', h', rfl⟩ := h
    simp only [af_cons_iff] at hv
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hv.1
    · exact properList_applyFree tl hv.2 h' x hx
  | .int _, _, _, h | .floatBits _, _, _, h | .atom _, _, _, h | .tuple _, _, _, h
  | .bitstring _, _, _, h | .map _, _, _, h | .fn _ _, _, _, h | .record _ _ _ _, _, _, h
  | .pid _, _, _, h | .port _, _, _, h | .ref _, _, _, h | .matchCtx _, _, _, h
  | .rawStacktrace _ _, _, _, h | .i64 _, _, _, h | .f64 _, _, _, h | .bool _, _, _, h => by
    simp [FullVal.properList?] at h

/-- The values an unwrapped `erlang:apply/2,3` carries are `ApplyFree`. -/
def Unwrapped.ApplyFree : Unwrapped → Prop
  | .call _ _ args _ _ => ∀ a ∈ args, a.ApplyFree names
  | .localFun fv _ _ _ caps args _ _ => fv.ApplyFree names ∧ (∀ a ∈ caps, a.ApplyFree names) ∧
      ∀ a ∈ args, a.ApplyFree names
  | .raise e _ _ => e.ApplyFree names

theorem unwrapped_after {u : Unwrapped} (h : Unwrapped.ApplyFree (names := names) u) (evs : Trace)
    (cost : Nat) : Unwrapped.ApplyFree (names := names) (u.after evs cost) := by
  cases u <;> exact h

private theorem af_pair {a b : FullVal} (ha : a.ApplyFree names) (hb : b.ApplyFree names) :
    (FullVal.tuple [a, b]).ApplyFree names := by
  refine .tuple ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ha
  · exact hb

private theorem unwrapApply_applyFree_aux (runtime : Runtime World) :
    ∀ (n : Nat) (modAtom funAtom : Nat) (args : List FullVal), sizeOf args < n →
      (∀ a ∈ args, a.ApplyFree names) →
      Unwrapped.ApplyFree (names := names) (unwrapApply runtime modAtom funAtom args)
  | 0, _, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, modAtom, funAtom, args, hn, ha => by
    rw [unwrapApply.eq_def]
    split
    · split
      · rename_i modVal funVal argsVal _
        have hav : argsVal.ApplyFree names := ha _ (by simp)
        split
        · rename_i xs hxs
          have hxs' := properList_applyFree argsVal hav hxs
          split
          · split
            · exact unwrapped_after (unwrapApply_applyFree_aux runtime n _ _ xs (by
                have := FullVal.properList?_sizeOf _ _ hxs
                simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec] at hn
                omega) hxs') _ _
            · split
              · exact ⟨.atom _, .nil⟩
              · exact ⟨.atom _, .nil⟩
          · exact ⟨.atom _, .nil⟩
        · split
          · split
            · exact ⟨.atom _, .nil⟩
            · exact ⟨.atom _, .nil⟩
          · exact ⟨.atom _, .nil⟩
      · rename_i funVal argsVal _
        have hfv : funVal.ApplyFree names := ha _ (by simp)
        have hav : argsVal.ApplyFree names := ha _ (by simp)
        split
        · rename_i xs hxs
          have hxs' := properList_applyFree argsVal hav hxs
          split
          · split
            · split
              · exact unwrapped_after (unwrapApply_applyFree_aux runtime n _ _ xs (by
                have := FullVal.properList?_sizeOf _ _ hxs
                simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec] at hn
                omega) hxs') _ _
              · exact ⟨af_pair (.atom _) (af_pair hfv hav), .nil⟩
            · rename_i m index arity captures
              cases hfv with
              | localFn hc => exact ⟨.localFn hc, hc, hxs'⟩
            · cases hfv
            · exact ⟨af_pair (.atom _) hfv, .nil⟩
          · split
            · split
              · exact ⟨af_pair (.atom _) (af_pair hfv hav), .nil⟩
              · exact ⟨af_pair (.atom _) hfv, .nil⟩
            · exact ⟨.atom _, .nil⟩
        · split
          · exact ⟨.atom _, .nil⟩
          · exact ⟨.atom _, .nil⟩
      · exact ha
    · exact ha
theorem unwrapApply_applyFree (runtime : Runtime World) (modAtom funAtom : Nat)
    (args : List FullVal) (ha : ∀ a ∈ args, a.ApplyFree names) :
    Unwrapped.ApplyFree (names := names) (unwrapApply runtime modAtom funAtom args) :=
  unwrapApply_applyFree_aux runtime _ modAtom funAtom args (Nat.lt_succ_self _) ha

theorem invokeResolved_ok {runtime : Runtime World} (hw : WorldStoreApplyFree names runtime ok)
    (exports : Exports) {s : State World} (h : State.ApplyFree names ok s) (m f : Nat)
    {args : List FullVal} (ha : ∀ a ∈ args, a.ApplyFree names) (mode : CallMode) :
    StepOk names ok (invokeResolved runtime exports s m f args mode) := by
  unfold invokeResolved
  split
  · exact stepOk_of (enterCall_applyFree h _ ha mode)
  · simp only [Runtime.callBif_bifStep]
    generalize hr : runtime.bifCall s.process s.currentModule m f args = r
    obtain ⟨o, w, t⟩ := r
    dsimp only
    apply stepOk_prepend_of
    intro htr
    have hb := bifCall_ok hw h.2.2.2 ha (by rw [hr]; exact htr)
    rw [hr] at hb
    have h' : State.ApplyFree names ok { s with process := { s.process with world := w } } :=
      ⟨h.1, h.2.1, h.2.2.1, hb.2⟩
    cases o with
    | returned v => exact returnCall_applyFree h' mode hb.1
    | raised e => exact raise_applyFree h' hb.1
  · exact stepOk_of (raise_applyFree h ⟨.atom _, .nil⟩)

theorem enterLocalFun_applyFree (runtime : Runtime World) (funs : FunEntries) {s : State World}
    (h : State.ApplyFree names ok s) {funVal : FullVal} (hfv : funVal.ApplyFree names)
    (m index arity : Nat) {captures args : List FullVal}
    (hc : ∀ a ∈ captures, a.ApplyFree names) (ha : ∀ a ∈ args, a.ApplyFree names) (mode : CallMode) :
    StepApplyFree names ok (enterLocalFun runtime funs s funVal m index arity captures args mode) := by
  have hunres : (unresolvedLocalExc runtime funVal m args captures).ApplyFree names := by
    unfold unresolvedLocalExc
    split
    · exact ⟨.atom _, .nil⟩
    · split
      · exact ⟨af_pair (.atom _) hfv, .nil⟩
      · exact ⟨.atom _, .nil⟩
  unfold enterLocalFun
  split
  · exact raise_applyFree h ⟨af_pair (.atom _) (af_pair hfv (af_list_cons ha)), .nil⟩
  · split
    · split
      · exact enterCall_applyFree h _ (fun a hm => by
          rcases List.mem_append.mp hm with hm | hm
          · exact ha a hm
          · exact hc a hm) mode
      · exact raise_applyFree h hunres
    · exact raise_applyFree h hunres

theorem invokeExport_ok {runtime : Runtime World} (hw : WorldStoreApplyFree names runtime ok)
    (exports : Exports) (funs : FunEntries) {s : State World} (h : State.ApplyFree names ok s)
    (m f : Nat) {args : List FullVal} (ha : ∀ a ∈ args, a.ApplyFree names) (mode : CallMode) :
    StepOk names ok (invokeExport runtime exports funs s m f args mode) := by
  unfold invokeExport
  split
  · have hu := unwrapApply_applyFree (names := names) runtime m f args ha
    split
    · rename_i m' f' xs evs cost heq
      rw [heq] at hu
      exact stepOk_prepend (stepOk_prepend (invokeResolved_ok hw exports
        (state_charge h runtime cost) m' f' hu mode) _) _
    · rename_i fv m' index arity caps xs evs cost heq
      rw [heq] at hu
      exact stepOk_of (step_prepend (step_prepend (enterLocalFun_applyFree runtime funs
        (state_charge h runtime cost) hu.1 m' index arity hu.2.1 hu.2.2 mode) _) _)
    · rename_i exc evs cost heq
      rw [heq] at hu
      exact stepOk_of (step_prepend (step_prepend (raise_applyFree (state_charge h runtime cost) hu) _) _)
  · exact invokeResolved_ok hw exports h m f ha mode

theorem callExt_ok {runtime : Runtime World} (hw : WorldStoreApplyFree names runtime ok)
    (exports : Exports) (funs : FunEntries) {s : State World} (h : State.ApplyFree names ok s)
    (m f : Nat) {args : List FullVal} (ha : ∀ a ∈ args, a.ApplyFree names) (mode : CallMode) :
    StepOk names ok (callExt runtime exports funs s m f args mode) :=
  stepOk_prepend (invokeExport_ok hw exports funs (state_charge h runtime 1) m f ha mode) _

theorem apply_ok {runtime : Runtime World} (hw : WorldStoreApplyFree names runtime ok)
    (exports : Exports) (funs : FunEntries) {s : State World} (h : State.ApplyFree names ok s)
    (modVal funVal : FullVal) {args : List FullVal} (ha : ∀ a ∈ args, a.ApplyFree names)
    (mode : CallMode) : StepOk names ok (apply runtime exports funs s modVal funVal args mode) := by
  unfold apply
  apply stepOk_prepend
  split
  · exact stepOk_prepend (invokeExport_ok hw exports funs (state_charge h runtime 1) _ _ ha mode) _
  · exact stepOk_of (raise_applyFree (state_charge h runtime 1) ⟨.atom _, .nil⟩)

theorem callFun_ok {runtime : Runtime World} (hw : WorldStoreApplyFree names runtime ok)
    (exports : Exports) (funs : FunEntries) {s : State World} (h : State.ApplyFree names ok s)
    {funVal : FullVal} (hfv : funVal.ApplyFree names) {args : List FullVal}
    (ha : ∀ a ∈ args, a.ApplyFree names) (mode : CallMode) :
    StepOk names ok (callFun runtime exports funs s funVal args mode) := by
  have hc := state_charge h runtime 1
  have hbad : (Exception.mk .error (.tuple [.atom atomBadarity,
      .tuple [funVal, args.foldr FullVal.cons .nil]]) .nil).ApplyFree names :=
    ⟨af_pair (.atom _) (af_pair hfv (af_list_cons ha)), .nil⟩
  unfold callFun
  apply stepOk_prepend
  split
  · rename_i target captures
    apply stepOk_prepend
    split
    · rename_i m index arity
      cases hfv with
      | localFn hcap =>
        split
        · exact stepOk_of (raise_applyFree hc hbad)
        · have hunres : ∀ x, (unresolvedLocalExc runtime (.fn (.local m index arity) captures)
              m args x).ApplyFree names := by
            intro x
            unfold unresolvedLocalExc
            split
            · exact ⟨.atom _, .nil⟩
            · split
              · exact ⟨af_pair (.atom _) (.localFn hcap), .nil⟩
              · exact ⟨.atom _, .nil⟩
          split
          · split
            · exact stepOk_of (enterCall_applyFree hc _ (fun a hm => by
                rcases List.mem_append.mp hm with hm | hm
                · exact ha a hm
                · exact hcap a hm) mode)
            · exact stepOk_of (raise_applyFree hc (hunres _))
          · exact stepOk_of (raise_applyFree hc (hunres _))
    · split
      · exact invokeExport_ok hw exports funs hc _ _ ha mode
      · exact stepOk_of (raise_applyFree hc hbad)
    · cases hfv
  · exact stepOk_of (raise_applyFree hc ⟨af_pair (.atom _) hfv, .nil⟩)

theorem waitTimeout_applyFree {runtime : Runtime World} (hw : WorldStoreApplyFree names runtime ok)
    {s : State World} (h : State.ApplyFree names ok s) (resume : Nat) {timeout : FullVal}
    (_ht : timeout.ApplyFree names) : StepApplyFree names ok (waitTimeout runtime s resume timeout) := by
  unfold waitTimeout
  cases hto : timeoutValue runtime timeout with
  | none =>
    exact raise_applyFree
      (s := { s with process := { s.process with mailbox := s.process.mailbox.reset } })
      ⟨h.1, h.2.1, mailbox_af_reset' h.2.2.1, h.2.2.2⟩ ⟨.atom _, .nil⟩
  | some duration =>
    try dsimp only
    by_cases h0 : duration = some 0
    · rw [if_pos h0]; exact ⟨h.1, h.2.1, mailbox_af_reset' h.2.2.1, h.2.2.2⟩
    · rw [if_neg h0]
      have hwait := waitIn_applyFree hw h.2.2 duration
      split
      · rename_i process heq
        rw [heq] at hwait
        refine step_prepend (jump_applyFree ?_ runtime resume) _
        exact ⟨h.1, h.2.1, hwait.1, hwait.2⟩
      · rename_i process heq
        rw [heq] at hwait
        exact ⟨h.1, h.2.1, hwait.1, hwait.2⟩
      · rename_i process heq
        rw [heq] at hwait
        exact ⟨h.1, h.2.1, hwait.1, hwait.2⟩

/-! ## The program's static operands -/

variable (names) in
/-- A constant operand is `ApplyFree`. -/
def Operand.ApplyFree : Operand → Prop
  | .constant v => v.ApplyFree names
  | .param _ => True

variable (names) in
def Edge.ApplyFree (edge : Edge) : Prop := ∀ p ∈ edge.arguments, Operand.ApplyFree names p.2

variable (names) in
def Operands.ApplyFree (ops : List Operand) : Prop := ∀ o ∈ ops, Operand.ApplyFree names o

variable (names) in
def Term.ApplyFree : Term → Prop
  | .condBr c yes no => Operand.ApplyFree names c ∧ Edge.ApplyFree names yes ∧ Edge.ApplyFree names no
  | .raiseTryClause o => Operand.ApplyFree names o
  | .throwException _ r t => Operand.ApplyFree names r ∧ Operand.ApplyFree names t
  | .callDirect _ args _ | .reenterLocal _ args | .callWorker _ _ args _ | .callImport _ _ args _ =>
    Operands.ApplyFree names args
  | .callClosure f args _ => Operand.ApplyFree names f ∧ Operands.ApplyFree names args
  | .callApply m f args _ =>
    Operand.ApplyFree names m ∧ Operand.ApplyFree names f ∧ Operands.ApplyFree names args
  | .recvWait _ t => Operand.ApplyFree names t
  | .ret o => Operand.ApplyFree names o
  | .retMany os => Operands.ApplyFree names os
  | _ => True

variable (names) in
def ExtPrim.ApplyFreeOp : ExtPrim → Prop
  | .reference op | .test op _ => op.ApplyFreeOp names
  | .boxBool inner => ExtPrim.ApplyFreeOp inner
  | _ => True

variable (names) in
def ExtBlock.ApplyFree : ExtBlock → Prop
  | .primitive op args _ _ | .caughtPrimitive op args _ _ =>
    ExtPrim.ApplyFreeOp names op ∧ Operands.ApplyFree names args
  | .caughtCall call _ => Term.ApplyFree names call
  | .select _ v cases fallback =>
    Operand.ApplyFree names v ∧ Edge.ApplyFree names fallback ∧ ∀ c ∈ cases, Edge.ApplyFree names c.2
  | .recvWait d _ resume => Operand.ApplyFree names d ∧ Edge.ApplyFree names resume
  | .recvWaitForever resume => Edge.ApplyFree names resume
  | .nifStart m f a args _ _ => Operand.ApplyFree names m ∧ Operand.ApplyFree names f ∧
    Operand.ApplyFree names a ∧ Operands.ApplyFree names args
  | _ => True

variable (names) in
def Block.ApplyFree : Block → Prop
  | .prim b => Operands.ApplyFree names b.args ∧ b.op.ApplyFreeOp names
  | .control t => Term.ApplyFree names t
  | .ext e => ExtBlock.ApplyFree names e

variable (names) in
/-- **The program's static operands are `ApplyFree`**: every constant operand, `makeFun` target
and record default (from the certified build's literal checks, step 4). -/
def Program.ApplyFree (p : Program) : Prop :=
  ∀ (m pc : Nat) (b : Block), (p.blocks m)[pc]? = some b → Block.ApplyFree names b

theorem read_applyFree {regs : RegFile} (h : RegFile.ApplyFree names regs) {o : Operand}
    (ho : Operand.ApplyFree names o) {v : FullVal} (hr : o.read regs = some v) : v.ApplyFree names := by
  cases o with
  | constant c => simp only [Operand.read, Option.some.injEq] at hr; subst hr; exact ho
  | param n =>
    cases n with
    | zero => simp [Operand.read] at hr
    | succ k => exact h k v hr

theorem reads_applyFree {regs : RegFile} (h : RegFile.ApplyFree names regs) :
    ∀ {os : List Operand} {vs : List FullVal}, Operands.ApplyFree names os →
      os.mapM (Operand.read regs) = some vs → ∀ v ∈ vs, v.ApplyFree names := by
  intro os vs ho hr v hv
  obtain ⟨o, mem, ho'⟩ := forall₂_mem_right' (List.mapM_eq_some_iff_forall₂.mp hr) v hv
  exact read_applyFree h (ho o mem) ho'

theorem bindResults_applyFree {params : RegFile} (h : RegFile.ApplyFree names params)
    {reps : List Nat} {defs : List FullVal} (hd : ∀ v ∈ defs, v.ApplyFree names) {out : RegFile}
    (hb : bindResults params reps defs = some out) : RegFile.ApplyFree names out := by
  unfold bindResults at hb
  split at hb
  · cases hb
    have : ∀ (l : List (Nat × FullVal)) (r : RegFile), RegFile.ApplyFree names r →
        (∀ p ∈ l, p.2.ApplyFree names) →
        RegFile.ApplyFree names (l.foldl (fun vector (slot, value) => vector.write slot value) r) := by
      intro l
      induction l with
      | nil => intro r hr _; exact hr
      | cons p rest ih =>
        intro r hr hp
        exact ih _ (regs_write hr (hp p (List.mem_cons_self ..)))
          (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    exact this _ _ h (fun p hp => hd _ (List.of_mem_zip hp).2)
  · cases hb

/-- The trace of a primitive outcome. -/
def primTrace : PrimOutcome World → Trace
  | .values _ _ tr | .failed _ _ tr => tr
  | .malformed => []

variable (names) (ok) in
/-- What a primitive leaves: `ApplyFree` results or exception, an `ApplyFree` mailbox and an `ok`
world. -/
def PrimOk : PrimOutcome World → Prop
  | .values vals process _ =>
    (∀ v ∈ vals, v.ApplyFree names) ∧ process.mailbox.ApplyFree names ∧ ok process.world
  | .failed exception process _ =>
    exception.ApplyFree names ∧ process.mailbox.ApplyFree names ∧ ok process.world
  | .malformed => True

variable (ok) in
/-- The world a primitive leaves is `ok`. -/
def PrimWorld : PrimOutcome World → Prop
  | .values _ process _ | .failed _ process _ => ok process.world
  | .malformed => True

theorem primOk_of {x : PrimOutcome World} (h : x.ApplyFree names) (hx : PrimWorld ok x) :
    PrimOk names ok x := by
  cases x with
  | values => exact ⟨h.1, h.2, hx⟩
  | failed => exact ⟨h.1, h.2, hx⟩
  | malformed => trivial

open private mapPutMany from BeamcProofs.Spec.FullPrim in
private theorem mapPutMany_world (exact : Bool) (process : Process World) (hok : ok process.world) :
    ∀ (entries : List (FullVal × FullVal)) (args : List FullVal),
      PrimWorld ok (mapPutMany exact process entries args) := by
  intro entries args
  fun_induction mapPutMany exact process entries args <;> first | exact hok | trivial

open private evalIndependent arithmetic fixnumCheckedOutcome divRem floatArith mapPutMany mapGetMany
  bsGetFloatAt consume consumeDecoded from BeamcProofs.Spec.FullPrim in
/-- Only `send`, the three builtin calls and the two looks at the mailbox (`Runtime.lookIn`) touch the world. -/
theorem prim_world (runtime : Runtime World) (caller : Nat) (process : Process World) (op : Prim)
    (args : List FullVal) (hok : ok process.world)
    (hbif : ∀ m f, (op = .callBif m f ∨ op = .callSizeBif m f ∧ oversized process args = false ∨
        op = .callTotalBif m f ∧ ∃ value, (runtime.bifCall process caller m f args).1 = .returned value) →
      ok (runtime.bifCall process caller m f args).2.1)
    (hsend : ∀ d ∈ args, ∀ m ∈ args, ok (runtime.send process.world process.pid d m).2)
    (hlook : ok (runtime.lookIn process).world) :
    PrimWorld ok (Prim.eval runtime caller process op args) := by
  unfold Prim.eval
  split
  · repeat' split
    all_goals first | exact hok | trivial
  · repeat' split
    all_goals first | exact hok | trivial
  · have hb := hbif _ _ (.inl rfl)
    simp only [Runtime.callBif_bifStep]
    generalize runtime.bifCall process caller _ _ args = r at hb ⊢
    obtain ⟨o, w, t⟩ := r
    cases o <;> exact hb
  · split
    · trivial
    · rename_i fits
      have hb := hbif _ _ (.inr (.inl ⟨rfl, by simpa using fits⟩))
      simp only [Runtime.callBif_bifStep]
      generalize runtime.bifCall process caller _ _ args = r at hb ⊢
      obtain ⟨o, w, t⟩ := r
      cases o <;> exact hb
  · have hb := fun returned => hbif _ _ (.inr (.inr ⟨rfl, returned⟩))
    simp only [Runtime.callBif_bifStep]
    generalize runtime.bifCall process caller _ _ args = r at hb ⊢
    obtain ⟨o, w, t⟩ := r
    cases o with
    | returned v => exact hb ⟨v, rfl⟩
    | raised e => trivial
  · unfold evalIndependent
    split
    all_goals first
      | exact hok
      | exact hlook
      | trivial
      | (have hs := hsend _ (List.mem_cons_self ..) _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
         generalize runtime.send _ _ _ _ = r at hs ⊢
         obtain ⟨o, w⟩ := r
         cases o <;> exact hs)
      | exact mapPutMany_world _ _ hok _ _
      | (first
          | unfold arithmetic
          | unfold fixnumCheckedOutcome
          | unfold divRem
          | unfold floatArith
          | unfold mapGetMany
          | unfold bsGetFloatAt
          | unfold consume
          | unfold consumeDecoded
          | skip
         repeat' first
           | exact hok
           | exact hlook
           | trivial
           | split
           | dsimp only
           | unfold arithOutcome
           | unfold consumeDecoded)

theorem prim_ok {runtime : Runtime World} (hw : WorldStoreApplyFree names runtime ok) (caller : Nat)
    {process : Process World} {op : Prim}
    {args : List FullVal} (hop : op.ApplyFreeOp names) (ha : ∀ a ∈ args, a.ApplyFree names)
    (hmb : process.mailbox.ApplyFree names ∧ ok process.world)
    (htr : TraceOk names (primTrace (op.eval runtime caller process args))) :
    PrimOk names ok (op.eval runtime caller process args) := by
  have hb : ∀ m f, (op = .callBif m f ∨ op = .callSizeBif m f ∧ oversized process args = false ∨
        op = .callTotalBif m f ∧ ∃ value, (runtime.bifCall process caller m f args).1 = .returned value) →
      (runtime.bifCall process caller m f args).1.ApplyFree names ∧
        ok (runtime.bifCall process caller m f args).2.1 := by
    intro m f hcall
    apply bifCall_ok hw hmb.2 ha
    rcases hcall with rfl | ⟨rfl, fits⟩ | ⟨rfl, value, returned⟩
    on_goal 2 => rw [Prim.eval_callSizeBif_eq_callBif fits] at htr
    on_goal 3 => rw [Prim.eval_callTotalBif_of_returned returned] at htr
    all_goals
      simp only [Prim.eval, Runtime.callBif_bifStep] at htr
      revert htr
      generalize runtime.bifCall _ _ _ _ _ = r
      obtain ⟨o, w, t⟩ := r
      cases o <;> exact id
  exact primOk_of
    (Prim.eval_applyFree runtime caller process op args hop ha hmb.1 (fun m f h => (hb m f h).1)
      (fun d m e w hd hm h => (hw.send _ _ d m hmb.2 hd hm).1 e (by rw [h]))
      (lookIn_applyFree hw hmb).1)
    (prim_world runtime caller process op args hmb.2 (fun m f h => (hb m f h).2)
      (fun d hd m hm => (hw.send _ _ d m hmb.2 (ha d hd) (ha m hm)).2)
      (lookIn_applyFree hw hmb).2)

theorem extPrim_ok {runtime : Runtime World} (hw : WorldStoreApplyFree names runtime ok) (caller : Nat) {process : Process World} :
    ∀ {op : ExtPrim} {args : List FullVal}, ExtPrim.ApplyFreeOp names op →
      (∀ a ∈ args, a.ApplyFree names) → process.mailbox.ApplyFree names ∧ ok process.world →
      TraceOk names (primTrace (op.eval runtime caller process args)) →
      PrimOk names ok (op.eval runtime caller process args)
  | .reference p, args, hop, ha, hmb, htr => prim_ok hw caller hop ha hmb htr
  | .test p boxed, args, hop, ha, hmb, htr => by
    simp only [ExtPrim.eval] at htr ⊢
    have hp := prim_ok hw caller (process := process) (args := args) hop ha hmb
    revert hp htr
    cases p.eval runtime caller process args with
    | values defs next ev =>
      intro htr hp
      refine ⟨?_, (hp htr).2⟩
      intro v hv
      simp only [List.mem_singleton] at hv
      subst hv
      split <;> simp
    | failed e next ev =>
      intro _ _
      refine ⟨?_, hmb⟩
      intro v hv
      simp only [List.mem_singleton] at hv
      subst hv
      split <;> simp
    | malformed => intro _ _; trivial
  | .boxBool inner, args, hop, ha, hmb, htr => by
    have hi := extPrim_ok hw caller (op := inner) (args := args) hop ha hmb
    simp only [ExtPrim.eval] at htr ⊢
    revert hi htr
    cases inner.eval runtime caller process args with
    | values vs next ev =>
      intro htr hi
      rcases vs with _ | ⟨v, _ | ⟨w, rest⟩⟩
      · exact hi htr
      · cases v
        all_goals first
          | exact hi htr
          | exact ⟨by simp [af_ofBool'], (hi htr).2⟩
      · cases v <;> exact hi htr
    | failed e next ev => intro htr hi; exact hi htr
    | malformed => intro _ _; trivial
  | .comparison _ _, args, _, ha, hmb, _ => by
    unfold ExtPrim.eval; split <;> first | trivial | (split <;> first | trivial | exact ⟨by simp, hmb⟩)
  | .isAtom, args, _, ha, hmb, _ | .isTuple, args, _, ha, hmb, _ | .isMap, args, _, ha, hmb, _
  | .isCons, args, _, ha, hmb, _ | .isNil, args, _, ha, hmb, _ | .tupleArity _, args, _, ha, hmb, _ => by
    unfold ExtPrim.eval; split <;> first | trivial | exact ⟨by simp, hmb⟩
  | .makeCons, args, _, ha, hmb, _ => by
    unfold ExtPrim.eval
    split
    all_goals first
      | trivial
      | (refine ⟨?_, hmb⟩
         intro v hv; simp only [List.mem_singleton] at hv; subst hv
         exact .cons (ha _ (by simp)) (ha _ (by simp)))
  | .bsSkipInteger u, [c, .int size], _, ha, hmb, htr =>
    prim_ok hw caller (op := .bsSkip u) trivial ha hmb htr
  | .bsSkipInteger u, [c, x], _, ha, hmb, htr => by
    cases x
    case int => exact prim_ok hw caller (op := .bsSkip u) trivial ha hmb htr
    all_goals exact ⟨⟨.atom _, .nil⟩, hmb⟩
  | .bsSkipInteger u, [], _, _, _, _ | .bsSkipInteger u, [_], _, _, _, _
  | .bsSkipInteger u, _ :: _ :: _ :: _, _, _, _, _ => by simp [ExtPrim.eval, PrimOk]
  | .bsTestTail w, args, _, ha, hmb, htr => by
    simp only [ExtPrim.eval] at htr ⊢
    exact prim_ok hw caller (op := .bsTestTail w) trivial ha hmb htr
  | .checkTimeout, args, _, _, hmb, _ => by
    unfold ExtPrim.eval
    split
    all_goals first
      | trivial
      | (split
         · exact ⟨fun _ h => (by cases h), hmb⟩
         · exact ⟨⟨.atom _, .nil⟩, mailbox_af_reset' hmb.1, hmb.2⟩)
  | .raise _, args, _, ha, hmb, _ => by
    unfold ExtPrim.eval
    split
    all_goals first
      | trivial
      | exact ⟨⟨ha _ (by simp), .nil⟩, hmb⟩

/-! ## Rows -/

theorem regs_writeAll :
    ∀ (l : List (Nat × FullVal)) {r : RegFile}, RegFile.ApplyFree names r →
      (∀ p ∈ l, p.2.ApplyFree names) →
      RegFile.ApplyFree names (l.foldl (fun regs (dst, value) => regs.write dst value) r)
  | [], _, hr, _ => hr
  | p :: rest, r, hr, hp => by
    simp only [List.foldl_cons]
    exact regs_writeAll rest (regs_write hr (hp p (List.mem_cons_self ..)))
      (fun q hq => hp q (List.mem_cons_of_mem _ hq))

theorem execEdge_applyFree (runtime : Runtime World) {s : State World} (h : State.ApplyFree names ok s)
    {edge : Edge} (he : Edge.ApplyFree names edge) : StepApplyFree names ok (execEdge runtime s edge) := by
  unfold execEdge
  split
  · trivial
  · rename_i args hargs
    have hp : ∀ p ∈ args, p.2.ApplyFree names := by
      intro p hp
      obtain ⟨⟨dst, o⟩, mem, ho⟩ := forall₂_mem_right' (List.mapM_eq_some_iff_forall₂.mp hargs) p hp
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp ho
      exact read_applyFree h.1.1 (he _ mem) hv
    exact jump_applyFree (state_withRegs h (regs_writeAll args h.1.1 hp)) runtime edge.target

theorem execPrim_ok {runtime : Runtime World} (hw : WorldStoreApplyFree names runtime ok) {s : State World} (h : State.ApplyFree names ok s)
    {block : PrimBlock} (hb : Operands.ApplyFree names block.args ∧ block.op.ApplyFreeOp names) :
    StepOk names ok (execPrim runtime s block) := by
  unfold execPrim
  split
  · exact stepOk_of trivial
  · rename_i args hargs
    have ha := reads_applyFree h.1.1 hb.1 hargs
    have hp := prim_ok hw s.currentModule (process := s.process) hb.2 ha h.2.2
    revert hp
    cases block.op.eval runtime s.currentModule s.process args with
    | malformed => intro _; exact stepOk_of trivial
    | values defs process tr =>
      intro hp
      dsimp only
      split
      · rename_i params hparams
        intro ht
        have hp' := hp ht
        exact state_withRegs (s := { s with process }.advance) ⟨h.1, h.2.1, hp'.2⟩
          (bindResults_applyFree h.1.1 hp'.1 hparams)
      · exact stepOk_of trivial
    | failed exc process tr =>
      intro hp
      dsimp only
      apply stepOk_prepend_of
      intro ht
      have hp' := hp ht
      have hn : State.ApplyFree names ok { s with process } := ⟨h.1, h.2.1, hp'.2⟩
      split
      · exact jump_applyFree hn runtime _
      · exact raise_applyFree hn hp'.1

theorem execTerm_ok {runtime : Runtime World} (hw : WorldStoreApplyFree names runtime ok) (p : Program) {s : State World}
    (h : State.ApplyFree names ok s) {term : Term} (ht : Term.ApplyFree names term) :
    StepOk names ok (execTerm runtime p s term) := by
  cases term with
  | branch target => exact stepOk_of (jump_applyFree h runtime target)
  | condBr c yes no =>
    simp only [execTerm]
    split
    · rename_i value _
      cases value
      · exact stepOk_of (execEdge_applyFree runtime h ht.2.2)
      · exact stepOk_of (execEdge_applyFree runtime h ht.2.1)
    · exact stepOk_of trivial
  | installHandler slot target kind => exact stepOk_of (pushHandler_applyFree h slot target kind)
  | removeTry slot => exact stepOk_of (popHandler_applyFree h slot .tryHandler)
  | landingPad slot => exact stepOk_of (tryCase_applyFree h slot)
  | raiseTryClause o =>
    simp only [execTerm]
    split
    · rename_i v hv
      exact stepOk_of (raise_applyFree h ⟨af_pair (.atom _) (read_applyFree h.1.1 ht hv), .nil⟩)
    · exact stepOk_of trivial
  | finishCatch slot => exact stepOk_of (catchEnd_applyFree h runtime slot)
  | throwException cls r t =>
    simp only [execTerm]
    split
    · rename_i rv tv hr htv
      exact stepOk_of (raise_applyFree h ⟨read_applyFree h.1.1 ht.1 hr, read_applyFree h.1.1 ht.2 htv⟩)
    · exact stepOk_of trivial
  | callDirect target args mode =>
    simp only [execTerm]
    split
    · rename_i vs hvs
      exact stepOk_of (step_prepend (enterCall_applyFree (state_charge h runtime 1) _
        (reads_applyFree h.1.1 ht hvs) mode) _)
    · exact stepOk_of trivial
  | reenterLocal target args =>
    simp only [execTerm]
    split
    · exact stepOk_of trivial
    · rename_i vs hvs
      exact stepOk_of ⟨⟨regs_ofList (reads_applyFree h.1.1 ht hvs), fun _ _ hc => by cases hc⟩,
        h.2.1, h.2.2⟩
  | callWorker target params args mode =>
    simp only [execTerm]
    split
    · rename_i vs hvs
      split
      · exact stepOk_of (step_prepend (enterCall_applyFree (state_charge h runtime 1) _
          (reads_applyFree h.1.1 ht hvs) mode) _)
      · exact stepOk_of trivial
    · exact stepOk_of trivial
  | callImport m f args mode =>
    simp only [execTerm]
    split
    · rename_i vs hvs
      exact callExt_ok hw p.exports p.funs h m f (reads_applyFree h.1.1 ht hvs) mode
    · exact stepOk_of trivial
  | callClosure fo args mode =>
    simp only [execTerm]
    split
    · rename_i fv vs hfv hvs
      exact callFun_ok hw p.exports p.funs h (read_applyFree h.1.1 ht.1 hfv)
        (reads_applyFree h.1.1 ht.2 hvs) mode
    · exact stepOk_of trivial
  | callApply mo fo args mode =>
    simp only [execTerm]
    split
    · rename_i mv fv vs hm hf hvs
      exact apply_ok hw p.exports p.funs h mv fv (reads_applyFree h.1.1 ht.2.2 hvs) mode
    · exact stepOk_of trivial
  | recvWait resume t =>
    simp only [execTerm]
    split
    · rename_i v hv
      exact stepOk_of (waitTimeout_applyFree hw h resume (read_applyFree h.1.1 ht hv))
    · exact stepOk_of trivial
  | recvWaitForever resume => exact stepOk_of (waitTimeout_applyFree hw h resume (.atom _))
  | checkReductions cost => exact stepOk_of (state_advance (state_charge h runtime cost))
  | ret o =>
    simp only [execTerm]
    split
    · rename_i v hv
      exact stepOk_of (returnValue_applyFree h (read_applyFree h.1.1 ht hv))
    · exact stepOk_of trivial
  | retMany os =>
    simp only [execTerm]
    split
    · rename_i vs hvs
      exact stepOk_of (returnValues_applyFree h (reads_applyFree h.1.1 ht hvs))
    · exact stepOk_of trivial

theorem peek_applyFree {mb : Mailbox} (h : mb.ApplyFree names) {m : Message}
    (hp : mb.peek = some m) : m.value.ApplyFree names := by
  unfold Mailbox.peek at hp
  cases h1 : mb.messages.find? (fun m => m.priority && m.id ≥ mb.priorityCursor) with
  | some m' =>
    rw [h1] at hp
    simp only [Option.orElse, Option.some.injEq] at hp
    subst hp
    exact h.1 _ (List.mem_of_find?_eq_some h1)
  | none =>
    rw [h1] at hp
    simp only [Option.orElse] at hp
    exact h.1 _ (List.mem_of_find?_eq_some hp)

theorem execExtPrimitive_ok {runtime : Runtime World} (hw : WorldStoreApplyFree names runtime ok) {s : State World} (h : State.ApplyFree names ok s)
    {op : ExtPrim} {args : List Operand} (hop : ExtPrim.ApplyFreeOp names op)
    (ha : Operands.ApplyFree names args) (writes : List Nat)
    {fail : State World → Exception → TracedStep (State World)}
    (hfail : ∀ next exc, State.ApplyFree names ok next → exc.ApplyFree names →
      StepApplyFree names ok (fail next exc)) :
    StepOk names ok (execExtPrimitive runtime s op args writes fail) := by
  unfold execExtPrimitive
  split
  · exact stepOk_of trivial
  · rename_i vs hvs
    have hv := reads_applyFree h.1.1 ha hvs
    have hp := extPrim_ok hw s.currentModule (process := s.process) hop hv h.2.2
    revert hp
    cases op.eval runtime s.currentModule s.process vs with
    | malformed => intro _; exact stepOk_of trivial
    | values defs process ev =>
      intro hp
      dsimp only
      split
      · exact stepOk_of trivial
      · rename_i regs hregs
        intro ht
        have hp' := hp ht
        exact ⟨⟨bindResults_applyFree h.1.1 hp'.1 hregs, h.1.2⟩, h.2.1, hp'.2⟩
    | failed exc process ev =>
      intro hp
      dsimp only
      apply stepOk_prepend_of
      intro ht
      have hp' := hp ht
      exact hfail _ exc ⟨h.1, h.2.1, hp'.2⟩ hp'.1

theorem landingValues_applyFree (runtime : Runtime World) (kind : HandlerKind) {exc : Exception}
    (he : exc.ApplyFree names) : ∀ v ∈ landingValues runtime kind exc, v.ApplyFree names := by
  intro v hv
  cases kind with
  | tryHandler =>
    simp only [landingValues, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact .atom _
    · exact he.1
    · exact .rawStacktrace he.2
  | catchHandler =>
    simp only [landingValues, List.mem_singleton] at hv
    subst hv
    split
    · exact he.1
    · exact af_pair (.atom _) he.1
    · exact af_pair (.atom _) (af_pair he.1 he.2)


theorem nifCall_ok {runtime : Runtime World} (hw : WorldStoreApplyFree names runtime ok)
    {s : State World} (h : State.ApplyFree names ok s) (m f : Nat) {vals : List FullVal}
    (ha : ∀ a ∈ vals, a.ApplyFree names) : StepOk names ok (nifCall runtime s m f vals) :=
  apply_ok hw nifExports nifFuns h (.atom m) (.atom f) ha .tail

theorem waitValue_applyFree (runtime : Runtime World) {value : FullVal} (hv : value.ApplyFree names) :
    (waitValue runtime value).ApplyFree names := by
  unfold waitValue
  split
  · exact hv
  · exact .atom _

theorem execWait_applyFree {runtime : Runtime World} (hw : WorldStoreApplyFree names runtime ok)
    {s : State World} (h : State.ApplyFree names ok s) {value : FullVal} (hv : value.ApplyFree names)
    (timedOut : Option Nat) {resume : Edge} (he : Edge.ApplyFree names resume) :
    StepApplyFree names ok (execWait runtime s value timedOut resume) := by
  unfold execWait
  have hw := waitTimeout_applyFree hw h s.advance.frame.point.pc hv
  revert hw
  cases waitTimeout runtime s s.advance.frame.point.pc value with
  | next tr next =>
    intro hw
    dsimp only
    split
    · exact hw
    · split
      · exact state_atPc hw _
      · exact step_prepend (execEdge_applyFree runtime hw he) _
  | done tr fin => intro hw; exact hw
  | blocked tr sus => intro hw; exact hw
  | stuck => intro hw; exact hw

theorem selectDestination_mem {α : Type} (kind : SelectKind) (value : FullVal)
    (cases : List (FullVal × α)) (fallback : α) :
    selectDestination kind value cases fallback = fallback ∨
      ∃ c ∈ cases, selectDestination kind value cases fallback = c.2 := by
  unfold selectDestination
  cases h : List.find? (fun (key, _) => kind.matches value key) cases with
  | none => left; simp
  | some c => right; exact ⟨c, List.mem_of_find?_eq_some h, by simp⟩

theorem execExt_ok {runtime : Runtime World} (hw : WorldStoreApplyFree names runtime ok) (p : Program)
    {s : State World} (h : State.ApplyFree names ok s) {block : ExtBlock}
    (hb : ExtBlock.ApplyFree names block) : StepOk names ok (execExt runtime p s block) := by
  cases block with
  | primitive op args writes failure =>
    simp only [execExt]
    refine execExtPrimitive_ok hw h hb.1 hb.2 writes ?_
    intro next exc hn he
    split
    · exact jump_applyFree hn runtime _
    · exact raise_applyFree hn he
  | caughtPrimitive op args writes handler =>
    simp only [execExt]
    refine execExtPrimitive_ok hw h hb.1 hb.2 writes ?_
    intro next exc hn he
    refine ⟨⟨hn.1.1, ?_⟩, hn.2.1, hn.2.2⟩
    intro h' e' hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨-, rfl⟩ := hc
    exact he
  | caughtCall call handler =>
    simp only [execExt]
    split
    · exact stepOk_of trivial
    · have hin : State.ApplyFree names ok
          { s with frame := { s.frame with handlers := [handler.handler] }, stack := [] } :=
        ⟨⟨h.1.1, h.1.2⟩, (fun c hc => by cases hc), h.2.2⟩
      have hx := execTerm_ok hw p hin hb
      revert hx
      cases execTerm runtime p
          { s with frame := { s.frame with handlers := [handler.handler] }, stack := [] } call with
      | next ev next =>
        intro hx ht
        have hn := hx ht
        refine ⟨⟨hn.1.1, hn.1.2⟩, ?_, hn.2.2⟩
        intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
          exact hn.2.1 c' hc'
        · exact h.2.1 c hc
      | done ev fin => intro hx ht; exact hx ht
      | blocked ev sus =>
        intro hx ht
        have hn := hx ht
        refine ⟨hn.1, ?_, hn.2.2⟩
        intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · exact hn.2.1 c hc
        · exact h.2.1 c hc
      | stuck => intro _; exact stepOk_of trivial
  | select kind v cases fallback =>
    simp only [execExt]
    split
    · exact stepOk_of trivial
    · apply stepOk_of
      apply execEdge_applyFree runtime h
      rcases selectDestination_mem kind _ cases fallback with he | ⟨c, hc, he⟩
      · rw [he]; exact hb.2.1
      · rw [he]; exact hb.2.2 c hc
  | recvPeek message flag =>
    apply stepOk_of
    have hl := lookIn_applyFree hw h.2.2
    refine ⟨⟨regs_write ?_ (.bool _), h.1.2⟩, h.2.1, ⟨hl.1.1, ?_⟩, hl.2⟩
    · intro q w hq
      simp only at hq
      split at hq
      · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hq
        exact peek_applyFree hl.1 hm
      · exact h.1.1 q w hq
    · intro m hm
      exact peek_applyFree hl.1 hm
  | recvWait d timedOut resume =>
    simp only [execExt]
    split
    · rename_i v hv
      exact stepOk_of (execWait_applyFree hw h (waitValue_applyFree runtime (read_applyFree h.1.1 hb.1 hv)) _ hb.2)
    · exact stepOk_of trivial
  | recvWaitForever resume =>
    exact stepOk_of (execWait_applyFree hw h (.atom _) _ hb)
  | nifStart m f a args writes boxed =>
    simp only [execExt]
    unfold execNifStart
    split
    · split
      · split
        · split
          · rename_i ma fa vs _ hvs
            exact nifCall_ok hw h ma fa (reads_applyFree h.1.1 hb.2.2.2 hvs)
          · exact stepOk_of trivial
        · exact stepOk_of trivial
      · split
        · rename_i regs hregs
          refine stepOk_of (state_withRegs h (bindResults_applyFree h.1.1 ?_ hregs))
          intro v hv
          obtain ⟨_, -, rfl⟩ := List.mem_map.mp hv
          unfold nifFalse; split <;> simp
        · exact stepOk_of trivial
    · exact stepOk_of trivial
  | landing kind writes =>
    simp only [execExt]
    split
    · rename_i handler exc hc
      split
      · split
        · rename_i regs hregs
          exact stepOk_of ⟨⟨bindResults_applyFree h.1.1
            (landingValues_applyFree runtime kind (h.1.2 handler exc hc)) hregs,
            fun _ _ hc' => by cases hc'⟩, h.2.1, h.2.2⟩
        · exact stepOk_of trivial
      · exact stepOk_of trivial
    · exact stepOk_of trivial

/-- **Every FullSsa step keeps `ApplyFree`** (APPLY-VIA-CALLFUN-MACH step 3): when the step's
builtin events are admitted (`TraceOk`), the state it reaches (or the value it ends with) is
`ApplyFree`. -/
theorem step_ok {runtime : Runtime World} (hw : WorldStoreApplyFree names runtime ok) {p : Program}
    (hp : Program.ApplyFree names p) {s : State World} (h : State.ApplyFree names ok s) :
    StepOk names ok (FullSsa.step runtime p s) := by
  unfold FullSsa.step
  split
  · exact stepOk_of trivial
  · rename_i block hblock
    have hb := hp _ _ _ hblock
    cases block with
    | prim b => exact execPrim_ok hw h hb
    | control t => exact execTerm_ok hw p h hb
    | ext e => exact execExt_ok hw p h hb

end BeamcProofs.Sim.ApplyFree
