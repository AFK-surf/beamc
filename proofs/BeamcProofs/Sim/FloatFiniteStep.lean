import BeamcProofs.Spec.FullSsaSpec
import BeamcProofs.Spec.FloatFinitePrim
import BeamcProofs.Sim.ApplyFreeStep

/-!
# Every FullSsa step keeps `FloatFinite` (`FLOAT-FINITE`)

`State.FloatFinite ok s`: no value of the source state (the registers and caught exception of every frame, the
messages of the mailbox) holds an infinity or a NaN, and the world is `ok`. `step_ok`: a step of a program whose
constants and static operands are `FloatFinite` (`Program.FloatFinite`) keeps it, when the world is one an
invariant holds of that every oracle call keeps, and from which every call answers `FloatFinite` values
(`WorldStoreFloatFinite`, trusted: R-RT-FLOAT-FINITE).

The shape is `Sim/ApplyFreeStep.lean`'s. No condition on the step's builtin events is needed (`TraceOk` there): the
clause covers every builtin.
-/

namespace BeamcProofs.Sim.FloatFinite

open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Sim.ApplyFree (forall₂_mem_right' selectDestination_mem PrimWorld prim_world)

variable {World : Type}

/-- Every register value is `FloatFinite`. -/
def RegFile.FloatFinite (regs : RegFile) : Prop := ∀ slot v, regs slot = some v → v.FloatFinite

/-- A frame's registers and caught exception. -/
def Frame.FloatFinite (frame : Frame) : Prop :=
  RegFile.FloatFinite frame.regs ∧ ∀ h e, frame.caught = some (h, e) → e.FloatFinite

/-- The whole source state, `ok` said of its world. -/
def State.FloatFinite (ok : World → Prop) (s : State World) : Prop :=
  Frame.FloatFinite s.frame ∧ (∀ c ∈ s.stack, Frame.FloatFinite c.frame) ∧
    s.process.mailbox.FloatFinite ∧ ok s.process.world

/-- An instance's end: the returned value or the exception. -/
def Final.FloatFinite : Final → Prop
  | .returned v => v.FloatFinite
  | .exited e => e.FloatFinite

/-- The state (or final value) a step reaches. -/
def StepFloatFinite (ok : World → Prop) : TracedStep (State World) → Prop
  | .next _ s => State.FloatFinite ok s
  | .blocked _ s => State.FloatFinite ok s
  | .done _ final => Final.FloatFinite final
  | .stuck => True

variable {ok : World → Prop}

theorem regs_write {regs : RegFile} (h : RegFile.FloatFinite regs) {slot : Nat} {v : FullVal}
    (hv : v.FloatFinite) : RegFile.FloatFinite (regs.write slot v) := by
  intro q w hq
  unfold RegFile.write at hq
  split at hq
  · cases hq; exact hv
  · exact h q w hq

theorem regs_writeMany :
    ∀ {regs : RegFile} {dsts : List Nat} {vals : List FullVal} {out : RegFile},
      RegFile.FloatFinite regs → (∀ v ∈ vals, v.FloatFinite) →
      regs.writeMany dsts vals = some out → RegFile.FloatFinite out
  | regs, [], [], out, h, _, hw => by simp [RegFile.writeMany] at hw; subst hw; exact h
  | regs, d :: ds, v :: vs, out, h, hv, hw => by
    simp only [RegFile.writeMany] at hw
    exact regs_writeMany (regs_write h (hv v (List.mem_cons_self ..)))
      (fun x hx => hv x (List.mem_cons_of_mem _ hx)) hw
  | _, [], _ :: _, _, _, _, hw => by simp [RegFile.writeMany] at hw
  | _, _ :: _, [], _, _, _, hw => by simp [RegFile.writeMany] at hw

theorem regs_ofList {args : List FullVal} (h : ∀ v ∈ args, v.FloatFinite) :
    RegFile.FloatFinite (fun n => args[n]?) := by
  intro q w hq
  exact h w (List.mem_of_getElem? hq)

theorem state_charge {s : State World} (h : State.FloatFinite ok s) (runtime : Runtime World)
    (cost : Nat) : State.FloatFinite ok (s.charge runtime cost).2 := h

theorem state_atPc {s : State World} (h : State.FloatFinite ok s) (pc : Nat) :
    State.FloatFinite ok (s.atPc pc) := h

theorem state_advance {s : State World} (h : State.FloatFinite ok s) :
    State.FloatFinite ok s.advance := h

theorem state_withRegs {s : State World} (h : State.FloatFinite ok s) {regs : RegFile}
    (hr : RegFile.FloatFinite regs) : State.FloatFinite ok (s.withRegs regs) :=
  ⟨⟨hr, h.1.2⟩, h.2⟩

theorem step_prepend {x : TracedStep (State World)} (h : StepFloatFinite ok x) (tr : Trace) :
    StepFloatFinite ok (x.prepend tr) := by
  cases x <;> exact h

theorem jump_floatFinite {s : State World} (h : State.FloatFinite ok s) (runtime : Runtime World)
    (target : Nat) : StepFloatFinite ok (jump runtime s target) := by
  unfold jump
  split
  · exact h
  · exact h

theorem unwind_floatFinite (process : Process World)
    (hmb : process.mailbox.FloatFinite ∧ ok process.world) (exc : Exception) (he : exc.FloatFinite) :
    ∀ (frame : Frame) (stack : List Continuation), Frame.FloatFinite frame →
      (∀ c ∈ stack, Frame.FloatFinite c.frame) →
      StepFloatFinite ok (unwind process exc frame stack)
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
        · exact unwind_floatFinite process hmb exc he caller.frame rest
            (hs caller (List.mem_cons_self ..)) (fun c hc => hs c (List.mem_cons_of_mem _ hc))
  termination_by _ stack => stack.length

theorem raise_floatFinite {s : State World} (h : State.FloatFinite ok s) {exc : Exception}
    (he : exc.FloatFinite) : StepFloatFinite ok (s.raise exc) :=
  unwind_floatFinite _ h.2.2 exc he s.frame s.stack h.1 h.2.1

theorem enterCall_floatFinite {s : State World} (h : State.FloatFinite ok s) (point : Point)
    {args : List FullVal} (ha : ∀ v ∈ args, v.FloatFinite) (mode : CallMode) :
    StepFloatFinite ok (enterCall s point args mode) := by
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

theorem returnValues_floatFinite {s : State World} (h : State.FloatFinite ok s)
    {values : List FullVal} (hv : ∀ v ∈ values, v.FloatFinite) :
    StepFloatFinite ok (returnValues s values) := by
  unfold returnValues
  split
  · split
    · exact hv _ (List.mem_singleton_self _)
    · trivial
  · rename_i caller stack hstack
    split
    · rename_i regs hw
      have hst : ∀ c ∈ caller :: stack, Frame.FloatFinite c.frame := by
        rw [← hstack]; exact h.2.1
      have hc := hst caller (List.mem_cons_self ..)
      exact ⟨⟨regs_writeMany hc.1 hv hw, hc.2⟩, fun c hm => hst c (List.mem_cons_of_mem _ hm),
        h.2.2⟩
    · trivial

theorem returnValue_floatFinite {s : State World} (h : State.FloatFinite ok s) {v : FullVal}
    (hv : v.FloatFinite) : StepFloatFinite ok (returnValue s v) :=
  returnValues_floatFinite h (by simpa using hv)

theorem returnCall_floatFinite {s : State World} (h : State.FloatFinite ok s) (mode : CallMode)
    {v : FullVal} (hv : v.FloatFinite) : StepFloatFinite ok (returnCall s mode v) := by
  unfold returnCall
  split
  · exact returnValue_floatFinite h hv
  · exact state_withRegs h (regs_write h.1.1 hv)
  · exact state_withRegs h (regs_write h.1.1 hv)
  · trivial

theorem pushHandler_floatFinite {s : State World} (h : State.FloatFinite ok s) (slot target : Nat)
    (kind : HandlerKind) : StepFloatFinite ok (pushHandler s slot target kind) :=
  ⟨⟨h.1.1, h.1.2⟩, h.2⟩

theorem popHandler_floatFinite {s : State World} (h : State.FloatFinite ok s) (slot : Nat)
    (kind : HandlerKind) : StepFloatFinite ok (popHandler s slot kind) := by
  unfold popHandler
  split
  · split
    · exact ⟨⟨h.1.1, h.1.2⟩, h.2⟩
    · trivial
  · trivial

theorem tryCase_floatFinite {s : State World} (h : State.FloatFinite ok s) (slot : Nat) :
    StepFloatFinite ok (tryCase s slot) := by
  unfold tryCase
  split
  · rename_i handler exc hc
    have he := h.1.2 handler exc hc
    split
    · refine ⟨⟨?_, fun _ _ hc' => by cases hc'⟩, h.2⟩
      exact regs_write (regs_write (regs_write h.1.1 (.atom _)) he.1) (.rawStacktrace he.2)
    · trivial
  · trivial

theorem catchEnd_floatFinite {s : State World} (h : State.FloatFinite ok s) (runtime : Runtime World)
    (slot : Nat) : StepFloatFinite ok (catchEnd runtime s slot) := by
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
  · exact popHandler_floatFinite h slot .catchHandler

/-! ## The oracle premises -/

/-- A builtin call keeps the invariant: the clause for an oracle builtin, `pureOutcome_floatFinite` for a pure one,
which leaves the world as it is. -/
theorem bifCall_ok {runtime : Runtime World} {ok : World → Prop} (h : WorldStoreFloatFinite runtime ok)
    {process : Process World} (hok : ok process.world) {callerMod m f : Nat} {args : List FullVal}
    (ha : ∀ a ∈ args, a.FloatFinite) :
    (runtime.bifCall process callerMod m f args).1.FloatFinite ∧
      ok (runtime.bifCall process callerMod m f args).2.1 := by
  have hargs := bifArgs_ff runtime process m f ha
  unfold Runtime.bifCall
  cases pure : pureOutcome runtime.atomNames m f (runtime.bifArgs process m f args) with
  | none => exact h.builtin _ callerMod m f _ hok pure hargs
  | some outcome =>
    unfold Runtime.bifStep
    simp only [pure]
    exact ⟨pureOutcome_floatFinite hargs pure, hok⟩

theorem mailbox_enqueue {mb : Mailbox} (h : mb.FloatFinite) (prio : Bool) {v : FullVal}
    (hv : v.FloatFinite) : (mb.enqueue prio v).FloatFinite := by
  refine ⟨fun m hm => ?_, h.2⟩
  simp only [Mailbox.enqueue, List.mem_append, List.mem_singleton] at hm
  rcases hm with hm | rfl
  · exact h.1 m hm
  · exact hv

theorem mailbox_enqueueAll :
    ∀ (msgs : List (Bool × FullVal)) {mb : Mailbox}, mb.FloatFinite →
      (∀ m ∈ msgs, m.2.FloatFinite) →
      (msgs.foldl (fun mb (priority, msg) => mb.enqueue priority msg) mb).FloatFinite
  | [], _, h, _ => h
  | (p, v) :: rest, mb, h, hm => by
    simp only [List.foldl_cons]
    exact mailbox_enqueueAll rest (mailbox_enqueue h p (hm _ (List.mem_cons_self ..)))
      (fun m h' => hm m (List.mem_cons_of_mem _ h'))

/-! ## Calls -/

theorem ff_ofBool' (boxed b : Bool) : (FullVal.ofBool boxed b).FloatFinite := by
  cases boxed <;> cases b <;> simp [FullVal.ofBool]


theorem ff_list_cons {args : List FullVal} (ha : ∀ a ∈ args, a.FloatFinite) :
    (args.foldr FullVal.cons .nil).FloatFinite := by
  induction args with
  | nil => exact .nil
  | cons a rest ih =>
    exact .cons (ha a (List.mem_cons_self ..)) (ih fun x hx => ha x (List.mem_cons_of_mem _ hx))

theorem lookIn_floatFinite {runtime : Runtime World} (hw : WorldStoreFloatFinite runtime ok)
    {process : Process World} (h : process.mailbox.FloatFinite ∧ ok process.world) :
    (runtime.lookIn process).mailbox.FloatFinite ∧ ok (runtime.lookIn process).world := by
  unfold Runtime.lookIn
  split
  · exact h
  · rename_i msgs w hl
    have hlook := hw.look _ _ msgs w h.2 hl
    exact ⟨mailbox_enqueueAll msgs h.1 hlook.1, hlook.2⟩

theorem mailbox_ff_reset' {mb : Mailbox} (h : mb.FloatFinite) : mb.reset.FloatFinite :=
  ⟨h.1, fun _ hm => by cases hm⟩

/-- What a poll of a wait leaves (`Runtime.waitIn`). -/
theorem waitIn_floatFinite {runtime : Runtime World} (hw : WorldStoreFloatFinite runtime ok)
    {process : Process World} (h : process.mailbox.FloatFinite ∧ ok process.world) (duration : Option Nat) :
    (runtime.waitIn process duration).process.mailbox.FloatFinite ∧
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
      · exact ⟨mailbox_ff_reset' kept, came.2⟩
      · split
        · exact ⟨⟨kept.1, kept.2⟩, came.2⟩
        · exact ⟨kept, came.2⟩


theorem properList_floatFinite :
    ∀ (v : FullVal) {xs : List FullVal}, v.FloatFinite → v.properList? = some xs →
      ∀ x ∈ xs, x.FloatFinite
  | .nil, xs, _, h => by
    simp only [FullVal.properList?, Option.some.injEq] at h; subst h; simp
  | .cons hd tl, xs, hv, h => by
    simp only [FullVal.properList?, Option.map_eq_some_iff] at h
    obtain ⟨xs', h', rfl⟩ := h
    simp only [ff_cons_iff] at hv
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hv.1
    · exact properList_floatFinite tl hv.2 h' x hx
  | .int _, _, _, h | .floatBits _, _, _, h | .atom _, _, _, h | .tuple _, _, _, h
  | .bitstring _, _, _, h | .map _, _, _, h | .fn _ _, _, _, h | .record _ _ _ _, _, _, h
  | .pid _, _, _, h | .port _, _, _, h | .ref _, _, _, h | .matchCtx _, _, _, h
  | .rawStacktrace _ _, _, _, h | .i64 _, _, _, h | .f64 _, _, _, h | .bool _, _, _, h => by
    simp [FullVal.properList?] at h

/-- The values an unwrapped `erlang:apply/2,3` carries are `FloatFinite`. -/
def Unwrapped.FloatFinite : Unwrapped → Prop
  | .call _ _ args _ _ => ∀ a ∈ args, a.FloatFinite
  | .localFun fv _ _ _ caps args _ _ => fv.FloatFinite ∧ (∀ a ∈ caps, a.FloatFinite) ∧
      ∀ a ∈ args, a.FloatFinite
  | .raise e _ _ => e.FloatFinite

theorem unwrapped_after {u : Unwrapped} (h : Unwrapped.FloatFinite u) (evs : Trace)
    (cost : Nat) : Unwrapped.FloatFinite (u.after evs cost) := by
  cases u <;> exact h

private theorem ff_pair {a b : FullVal} (ha : a.FloatFinite) (hb : b.FloatFinite) :
    (FullVal.tuple [a, b]).FloatFinite := by
  refine .tuple ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ha
  · exact hb

private theorem legacyFunExc_ff {v : FullVal} (hv : v.FloatFinite) : (legacyFunExc v).FloatFinite :=
  ⟨ff_pair (.atom _) hv, .nil⟩

private theorem unwrapApply_floatFinite_aux (runtime : Runtime World) :
    ∀ (n : Nat) (modAtom funAtom : Nat) (args : List FullVal), sizeOf args < n →
      (∀ a ∈ args, a.FloatFinite) →
      Unwrapped.FloatFinite (unwrapApply runtime modAtom funAtom args)
  | 0, _, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, modAtom, funAtom, args, hn, ha => by
    rw [unwrapApply.eq_def]
    split
    · split
      · rename_i modVal funVal argsVal _
        have hav : argsVal.FloatFinite := ha _ (by simp)
        split
        · rename_i xs hxs
          have hxs' := properList_floatFinite argsVal hav hxs
          split
          · split
            · exact unwrapped_after (unwrapApply_floatFinite_aux runtime n _ _ xs (by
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
        have hfv : funVal.FloatFinite := ha _ (by simp)
        have hav : argsVal.FloatFinite := ha _ (by simp)
        split
        · rename_i xs hxs
          have hxs' := properList_floatFinite argsVal hav hxs
          split
          · split
            · split
              · exact unwrapped_after (unwrapApply_floatFinite_aux runtime n _ _ xs (by
                have := FullVal.properList?_sizeOf _ _ hxs
                simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec] at hn
                omega) hxs') _ _
              · exact ⟨ff_pair (.atom _) (ff_pair hfv hav), .nil⟩
            · rename_i m index arity captures
              cases hfv with
              | fn hc => exact ⟨.fn hc, hc, hxs'⟩
            · exact legacyFunExc_ff hfv
            · exact ⟨ff_pair (.atom _) hfv, .nil⟩
          · split
            · split
              · exact ⟨ff_pair (.atom _) (ff_pair hfv hav), .nil⟩
              · exact ⟨ff_pair (.atom _) hfv, .nil⟩
            · exact ⟨.atom _, .nil⟩
        · split
          · exact ⟨.atom _, .nil⟩
          · exact ⟨.atom _, .nil⟩
      · exact ha
    · exact ha

theorem unwrapApply_floatFinite (runtime : Runtime World) (modAtom funAtom : Nat)
    (args : List FullVal) (ha : ∀ a ∈ args, a.FloatFinite) :
    Unwrapped.FloatFinite (unwrapApply runtime modAtom funAtom args) :=
  unwrapApply_floatFinite_aux runtime _ modAtom funAtom args (Nat.lt_succ_self _) ha

theorem invokeResolved_ok {runtime : Runtime World} (hw : WorldStoreFloatFinite runtime ok)
    (exports : Exports) {s : State World} (h : State.FloatFinite ok s) (m f : Nat)
    {args : List FullVal} (ha : ∀ a ∈ args, a.FloatFinite) (mode : CallMode) :
    StepFloatFinite ok (invokeResolved runtime exports s m f args mode) := by
  unfold invokeResolved
  split
  · exact enterCall_floatFinite h _ ha mode
  · simp only [Runtime.callBif_bifStep]
    generalize hr : runtime.bifCall s.process s.currentModule m f args = r
    obtain ⟨o, w, t⟩ := r
    dsimp only
    apply step_prepend
    have hb := bifCall_ok hw (callerMod := s.currentModule) (m := m) (f := f) h.2.2.2 ha
    rw [hr] at hb
    have h' : State.FloatFinite ok { s with process := { s.process with world := w } } :=
      ⟨h.1, h.2.1, h.2.2.1, hb.2⟩
    cases o with
    | returned v => exact returnCall_floatFinite h' mode hb.1
    | raised e => exact raise_floatFinite h' hb.1
  · exact raise_floatFinite h ⟨.atom _, .nil⟩

theorem enterLocalFun_floatFinite (runtime : Runtime World) (funs : FunEntries) {s : State World}
    (h : State.FloatFinite ok s) {funVal : FullVal} (hfv : funVal.FloatFinite)
    (m index arity : Nat) {captures args : List FullVal}
    (hc : ∀ a ∈ captures, a.FloatFinite) (ha : ∀ a ∈ args, a.FloatFinite) (mode : CallMode) :
    StepFloatFinite ok (enterLocalFun runtime funs s funVal m index arity captures args mode) := by
  have hunres : (unresolvedLocalExc runtime funVal m args captures).FloatFinite := by
    unfold unresolvedLocalExc
    split
    · exact ⟨.atom _, .nil⟩
    · split
      · exact ⟨ff_pair (.atom _) hfv, .nil⟩
      · exact ⟨.atom _, .nil⟩
  unfold enterLocalFun
  split
  · exact raise_floatFinite h ⟨ff_pair (.atom _) (ff_pair hfv (ff_list_cons ha)), .nil⟩
  · split
    · split
      · exact enterCall_floatFinite h _ (fun a hm => by
          rcases List.mem_append.mp hm with hm | hm
          · exact ha a hm
          · exact hc a hm) mode
      · exact raise_floatFinite h hunres
    · exact raise_floatFinite h hunres

theorem invokeExport_ok {runtime : Runtime World} (hw : WorldStoreFloatFinite runtime ok)
    (exports : Exports) (funs : FunEntries) {s : State World} (h : State.FloatFinite ok s)
    (m f : Nat) {args : List FullVal} (ha : ∀ a ∈ args, a.FloatFinite) (mode : CallMode) :
    StepFloatFinite ok (invokeExport runtime exports funs s m f args mode) := by
  unfold invokeExport
  split
  · have hu := unwrapApply_floatFinite runtime m f args ha
    split
    · rename_i m' f' xs evs cost heq
      rw [heq] at hu
      exact step_prepend (step_prepend (invokeResolved_ok hw exports
        (state_charge h runtime cost) m' f' hu mode) _) _
    · rename_i fv m' index arity caps xs evs cost heq
      rw [heq] at hu
      exact (step_prepend (step_prepend (enterLocalFun_floatFinite runtime funs
        (state_charge h runtime cost) hu.1 m' index arity hu.2.1 hu.2.2 mode) _) _)
    · rename_i exc evs cost heq
      rw [heq] at hu
      exact step_prepend (step_prepend (raise_floatFinite (state_charge h runtime cost) hu) _) _
  · exact invokeResolved_ok hw exports h m f ha mode

theorem callExt_ok {runtime : Runtime World} (hw : WorldStoreFloatFinite runtime ok)
    (exports : Exports) (funs : FunEntries) {s : State World} (h : State.FloatFinite ok s)
    (m f : Nat) {args : List FullVal} (ha : ∀ a ∈ args, a.FloatFinite) (mode : CallMode) :
    StepFloatFinite ok (callExt runtime exports funs s m f args mode) :=
  step_prepend (invokeExport_ok hw exports funs (state_charge h runtime 1) m f ha mode) _

theorem apply_ok {runtime : Runtime World} (hw : WorldStoreFloatFinite runtime ok)
    (exports : Exports) (funs : FunEntries) {s : State World} (h : State.FloatFinite ok s)
    (modVal funVal : FullVal) {args : List FullVal} (ha : ∀ a ∈ args, a.FloatFinite)
    (mode : CallMode) : StepFloatFinite ok (apply runtime exports funs s modVal funVal args mode) := by
  unfold apply
  apply step_prepend
  split
  · exact step_prepend (invokeExport_ok hw exports funs (state_charge h runtime 1) _ _ ha mode) _
  · exact raise_floatFinite (state_charge h runtime 1) ⟨.atom _, .nil⟩

theorem callFun_ok {runtime : Runtime World} (hw : WorldStoreFloatFinite runtime ok)
    (exports : Exports) (funs : FunEntries) {s : State World} (h : State.FloatFinite ok s)
    {funVal : FullVal} (hfv : funVal.FloatFinite) {args : List FullVal}
    (ha : ∀ a ∈ args, a.FloatFinite) (mode : CallMode) :
    StepFloatFinite ok (callFun runtime exports funs s funVal args mode) := by
  have hc := state_charge h runtime 1
  have hbad : (Exception.mk .error (.tuple [.atom atomBadarity,
      .tuple [funVal, args.foldr FullVal.cons .nil]]) .nil).FloatFinite :=
    ⟨ff_pair (.atom _) (ff_pair hfv (ff_list_cons ha)), .nil⟩
  unfold callFun
  apply step_prepend
  split
  · rename_i target captures
    apply step_prepend
    split
    · rename_i m index arity
      cases hfv with
      | fn hcap =>
        split
        · exact raise_floatFinite hc hbad
        · have hunres : ∀ x, (unresolvedLocalExc runtime (.fn (.local m index arity) captures)
              m args x).FloatFinite := by
            intro x
            unfold unresolvedLocalExc
            split
            · exact ⟨.atom _, .nil⟩
            · split
              · exact ⟨ff_pair (.atom _) (.fn hcap), .nil⟩
              · exact ⟨.atom _, .nil⟩
          split
          · split
            · exact (enterCall_floatFinite hc _ (fun a hm => by
                rcases List.mem_append.mp hm with hm | hm
                · exact ha a hm
                · exact hcap a hm) mode)
            · exact raise_floatFinite hc (hunres _)
          · exact raise_floatFinite hc (hunres _)
    · split
      · exact invokeExport_ok hw exports funs hc _ _ ha mode
      · exact raise_floatFinite hc hbad
    · exact raise_floatFinite hc (legacyFunExc_ff hfv)
  · exact raise_floatFinite hc ⟨ff_pair (.atom _) hfv, .nil⟩

theorem waitTimeout_floatFinite {runtime : Runtime World} (hw : WorldStoreFloatFinite runtime ok)
    {s : State World} (h : State.FloatFinite ok s) (resume : Nat) {timeout : FullVal}
    (_ht : timeout.FloatFinite) : StepFloatFinite ok (waitTimeout runtime s resume timeout) := by
  unfold waitTimeout
  cases hto : timeoutValue runtime timeout with
  | none =>
    exact raise_floatFinite
      (s := { s with process := { s.process with mailbox := s.process.mailbox.reset } })
      ⟨h.1, h.2.1, mailbox_ff_reset' h.2.2.1, h.2.2.2⟩ ⟨.atom _, .nil⟩
  | some duration =>
    try dsimp only
    by_cases h0 : duration = some 0
    · rw [if_pos h0]; exact ⟨h.1, h.2.1, mailbox_ff_reset' h.2.2.1, h.2.2.2⟩
    · rw [if_neg h0]
      have hwait := waitIn_floatFinite hw h.2.2 duration
      split
      · rename_i process heq
        rw [heq] at hwait
        refine step_prepend (jump_floatFinite ?_ runtime resume) _
        exact ⟨h.1, h.2.1, hwait.1, hwait.2⟩
      · rename_i process heq
        rw [heq] at hwait
        exact ⟨h.1, h.2.1, hwait.1, hwait.2⟩
      · rename_i process heq
        rw [heq] at hwait
        exact ⟨h.1, h.2.1, hwait.1, hwait.2⟩

/-! ## The program's static operands -/

/-- A constant operand is `FloatFinite`. -/
def Operand.FloatFinite : Operand → Prop
  | .constant v => v.FloatFinite
  | .param _ => True

def Edge.FloatFinite (edge : Edge) : Prop := ∀ p ∈ edge.arguments, Operand.FloatFinite p.2

def Operands.FloatFinite (ops : List Operand) : Prop := ∀ o ∈ ops, Operand.FloatFinite o

def Term.FloatFinite : Term → Prop
  | .condBr c yes no => Operand.FloatFinite c ∧ Edge.FloatFinite yes ∧ Edge.FloatFinite no
  | .raiseTryClause o => Operand.FloatFinite o
  | .throwException _ r t => Operand.FloatFinite r ∧ Operand.FloatFinite t
  | .callDirect _ args _ | .reenterLocal _ args | .callWorker _ _ args _ | .callImport _ _ args _ =>
    Operands.FloatFinite args
  | .callClosure f args _ => Operand.FloatFinite f ∧ Operands.FloatFinite args
  | .callApply m f args _ =>
    Operand.FloatFinite m ∧ Operand.FloatFinite f ∧ Operands.FloatFinite args
  | .recvWait _ t => Operand.FloatFinite t
  | .ret o => Operand.FloatFinite o
  | .retMany os => Operands.FloatFinite os
  | _ => True

def ExtPrim.FloatFiniteOp : ExtPrim → Prop
  | .reference op | .test op _ => op.FloatFiniteOp
  | .boxBool inner => ExtPrim.FloatFiniteOp inner
  | _ => True

def ExtBlock.FloatFinite : ExtBlock → Prop
  | .primitive op args _ _ | .caughtPrimitive op args _ _ =>
    ExtPrim.FloatFiniteOp op ∧ Operands.FloatFinite args
  | .caughtCall call _ => Term.FloatFinite call
  | .select _ v cases fallback =>
    Operand.FloatFinite v ∧ Edge.FloatFinite fallback ∧ ∀ c ∈ cases, Edge.FloatFinite c.2
  | .recvWait d _ resume => Operand.FloatFinite d ∧ Edge.FloatFinite resume
  | .recvWaitForever resume => Edge.FloatFinite resume
  | .nifStart m f a args _ _ => Operand.FloatFinite m ∧ Operand.FloatFinite f ∧
    Operand.FloatFinite a ∧ Operands.FloatFinite args
  | _ => True

def Block.FloatFinite : Block → Prop
  | .prim b => Operands.FloatFinite b.args ∧ b.op.FloatFiniteOp
  | .control t => Term.FloatFinite t
  | .ext e => ExtBlock.FloatFinite e

/-- **The program's static operands are `FloatFinite`**: every constant operand, `makeFun` target
and record default (from the certified build's literal checks, step 4). -/
def Program.FloatFinite (p : Program) : Prop :=
  ∀ (m pc : Nat) (b : Block), (p.blocks m)[pc]? = some b → Block.FloatFinite b

theorem read_floatFinite {regs : RegFile} (h : RegFile.FloatFinite regs) {o : Operand}
    (ho : Operand.FloatFinite o) {v : FullVal} (hr : o.read regs = some v) : v.FloatFinite := by
  cases o with
  | constant c => simp only [Operand.read, Option.some.injEq] at hr; subst hr; exact ho
  | param n =>
    cases n with
    | zero => simp [Operand.read] at hr
    | succ k => exact h k v hr

theorem reads_floatFinite {regs : RegFile} (h : RegFile.FloatFinite regs) :
    ∀ {os : List Operand} {vs : List FullVal}, Operands.FloatFinite os →
      os.mapM (Operand.read regs) = some vs → ∀ v ∈ vs, v.FloatFinite := by
  intro os vs ho hr v hv
  obtain ⟨o, mem, ho'⟩ := forall₂_mem_right' (List.mapM_eq_some_iff_forall₂.mp hr) v hv
  exact read_floatFinite h (ho o mem) ho'

theorem bindResults_floatFinite {params : RegFile} (h : RegFile.FloatFinite params)
    {reps : List Nat} {defs : List FullVal} (hd : ∀ v ∈ defs, v.FloatFinite) {out : RegFile}
    (hb : bindResults params reps defs = some out) : RegFile.FloatFinite out := by
  unfold bindResults at hb
  split at hb
  · cases hb
    have : ∀ (l : List (Nat × FullVal)) (r : RegFile), RegFile.FloatFinite r →
        (∀ p ∈ l, p.2.FloatFinite) →
        RegFile.FloatFinite (l.foldl (fun vector (slot, value) => vector.write slot value) r) := by
      intro l
      induction l with
      | nil => intro r hr _; exact hr
      | cons p rest ih =>
        intro r hr hp
        exact ih _ (regs_write hr (hp p (List.mem_cons_self ..)))
          (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    exact this _ _ h (fun p hp => hd _ (List.of_mem_zip hp).2)
  · cases hb

variable (ok) in
/-- What a primitive leaves: `FloatFinite` results or exception, an `FloatFinite` mailbox and an `ok`
world. -/
def PrimOk : PrimOutcome World → Prop
  | .values vals process _ =>
    (∀ v ∈ vals, v.FloatFinite) ∧ process.mailbox.FloatFinite ∧ ok process.world
  | .failed exception process _ =>
    exception.FloatFinite ∧ process.mailbox.FloatFinite ∧ ok process.world
  | .malformed => True

theorem primOk_of {x : PrimOutcome World} (h : x.FloatFinite) (hx : PrimWorld ok x) :
    PrimOk ok x := by
  cases x with
  | values => exact ⟨h.1, h.2, hx⟩
  | failed => exact ⟨h.1, h.2, hx⟩
  | malformed => trivial

theorem prim_ok {runtime : Runtime World} (hw : WorldStoreFloatFinite runtime ok) (caller : Nat)
    {process : Process World} {op : Prim} {args : List FullVal} (hop : op.FloatFiniteOp)
    (ha : ∀ a ∈ args, a.FloatFinite) (hmb : process.mailbox.FloatFinite ∧ ok process.world) :
    PrimOk ok (op.eval runtime caller process args) :=
  primOk_of
    (Prim.eval_floatFinite runtime caller process op args hop ha hmb.1
      (fun _ _ _ => (bifCall_ok hw hmb.2 ha).1)
      (fun d m e w hd hm h => (hw.send _ _ d m hmb.2 hd hm).1 e (by rw [h]))
      (lookIn_floatFinite hw hmb).1)
    (prim_world runtime caller process op args hmb.2 (fun _ _ _ => (bifCall_ok hw hmb.2 ha).2)
      (fun d hd m hm => (hw.send _ _ d m hmb.2 (ha d hd) (ha m hm)).2)
      (lookIn_floatFinite hw hmb).2)

theorem extPrim_ok {runtime : Runtime World} (hw : WorldStoreFloatFinite runtime ok) (caller : Nat) {process : Process World} :
    ∀ {op : ExtPrim} {args : List FullVal}, ExtPrim.FloatFiniteOp op →
      (∀ a ∈ args, a.FloatFinite) → process.mailbox.FloatFinite ∧ ok process.world →
      PrimOk ok (op.eval runtime caller process args)
  | .reference p, args, hop, ha, hmb => prim_ok hw caller hop ha hmb
  | .test p boxed, args, hop, ha, hmb => by
    simp only [ExtPrim.eval]
    have hp := prim_ok hw caller (process := process) (args := args) hop ha hmb
    revert hp
    cases p.eval runtime caller process args with
    | values defs next ev =>
      intro hp
      refine ⟨?_, hp.2⟩
      intro v hv
      simp only [List.mem_singleton] at hv
      subst hv
      split <;> simp
    | failed e next ev =>
      intro _
      refine ⟨?_, hmb⟩
      intro v hv
      simp only [List.mem_singleton] at hv
      subst hv
      split <;> simp
    | malformed => intro _; trivial
  | .boxBool inner, args, hop, ha, hmb => by
    have hi := extPrim_ok hw caller (op := inner) (args := args) hop ha hmb
    simp only [ExtPrim.eval]
    revert hi
    cases inner.eval runtime caller process args with
    | values vs next ev =>
      intro hi
      rcases vs with _ | ⟨v, _ | ⟨w, rest⟩⟩
      · exact hi
      · cases v
        all_goals first
          | exact hi
          | exact ⟨by simp [ff_ofBool'], hi.2⟩
      · cases v <;> exact hi
    | failed e next ev => intro hi; exact hi
    | malformed => intro _; trivial
  | .comparison _ _, args, _, ha, hmb => by
    unfold ExtPrim.eval; split <;> first | trivial | (split <;> first | trivial | exact ⟨by simp, hmb⟩)
  | .isAtom, args, _, ha, hmb | .isTuple, args, _, ha, hmb | .isMap, args, _, ha, hmb
  | .isCons, args, _, ha, hmb | .isNil, args, _, ha, hmb | .tupleArity _, args, _, ha, hmb => by
    unfold ExtPrim.eval; split <;> first | trivial | exact ⟨by simp, hmb⟩
  | .makeCons, args, _, ha, hmb => by
    unfold ExtPrim.eval
    split
    all_goals first
      | trivial
      | (refine ⟨?_, hmb⟩
         intro v hv; simp only [List.mem_singleton] at hv; subst hv
         exact .cons (ha _ (by simp)) (ha _ (by simp)))
  | .bsSkipInteger u, [c, .int size], _, ha, hmb =>
    prim_ok hw caller (op := .bsSkip u) trivial ha hmb
  | .bsSkipInteger u, [c, x], _, ha, hmb => by
    cases x
    case int => exact prim_ok hw caller (op := .bsSkip u) trivial ha hmb
    all_goals exact ⟨⟨.atom _, .nil⟩, hmb⟩
  | .bsSkipInteger u, [], _, _, _ | .bsSkipInteger u, [_], _, _, _
  | .bsSkipInteger u, _ :: _ :: _ :: _, _, _, _ => by simp [ExtPrim.eval, PrimOk]
  | .bsTestTail w, args, _, ha, hmb => by
    simp only [ExtPrim.eval]
    exact prim_ok hw caller (op := .bsTestTail w) trivial ha hmb
  | .checkTimeout, args, _, _, hmb => by
    unfold ExtPrim.eval
    split
    all_goals first
      | trivial
      | (split
         · exact ⟨fun _ h => (by cases h), hmb⟩
         · exact ⟨⟨.atom _, .nil⟩, mailbox_ff_reset' hmb.1, hmb.2⟩)
  | .raise _, args, _, ha, hmb => by
    unfold ExtPrim.eval
    split
    all_goals first
      | trivial
      | exact ⟨⟨ha _ (by simp), .nil⟩, hmb⟩

/-! ## Rows -/

theorem regs_writeAll :
    ∀ (l : List (Nat × FullVal)) {r : RegFile}, RegFile.FloatFinite r →
      (∀ p ∈ l, p.2.FloatFinite) →
      RegFile.FloatFinite (l.foldl (fun regs (dst, value) => regs.write dst value) r)
  | [], _, hr, _ => hr
  | p :: rest, r, hr, hp => by
    simp only [List.foldl_cons]
    exact regs_writeAll rest (regs_write hr (hp p (List.mem_cons_self ..)))
      (fun q hq => hp q (List.mem_cons_of_mem _ hq))

theorem execEdge_floatFinite (runtime : Runtime World) {s : State World} (h : State.FloatFinite ok s)
    {edge : Edge} (he : Edge.FloatFinite edge) : StepFloatFinite ok (execEdge runtime s edge) := by
  unfold execEdge
  split
  · trivial
  · rename_i args hargs
    have hp : ∀ p ∈ args, p.2.FloatFinite := by
      intro p hp
      obtain ⟨⟨dst, o⟩, mem, ho⟩ := forall₂_mem_right' (List.mapM_eq_some_iff_forall₂.mp hargs) p hp
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp ho
      exact read_floatFinite h.1.1 (he _ mem) hv
    exact jump_floatFinite (state_withRegs h (regs_writeAll args h.1.1 hp)) runtime edge.target

theorem execPrim_ok {runtime : Runtime World} (hw : WorldStoreFloatFinite runtime ok) {s : State World} (h : State.FloatFinite ok s)
    {block : PrimBlock} (hb : Operands.FloatFinite block.args ∧ block.op.FloatFiniteOp) :
    StepFloatFinite ok (execPrim runtime s block) := by
  unfold execPrim
  split
  · trivial
  · rename_i args hargs
    have ha := reads_floatFinite h.1.1 hb.1 hargs
    have hp := prim_ok hw s.currentModule (process := s.process) hb.2 ha h.2.2
    revert hp
    cases block.op.eval runtime s.currentModule s.process args with
    | malformed => intro _; trivial
    | values defs process tr =>
      intro hp
      dsimp only
      split
      · rename_i params hparams
        exact state_withRegs (s := { s with process }.advance) ⟨h.1, h.2.1, hp.2⟩
          (bindResults_floatFinite h.1.1 hp.1 hparams)
      · trivial
    | failed exc process tr =>
      intro hp
      dsimp only
      apply step_prepend
      have hn : State.FloatFinite ok { s with process } := ⟨h.1, h.2.1, hp.2⟩
      split
      · exact jump_floatFinite hn runtime _
      · exact raise_floatFinite hn hp.1

theorem execTerm_ok {runtime : Runtime World} (hw : WorldStoreFloatFinite runtime ok) (p : Program) {s : State World}
    (h : State.FloatFinite ok s) {term : Term} (ht : Term.FloatFinite term) :
    StepFloatFinite ok (execTerm runtime p s term) := by
  cases term with
  | branch target => exact jump_floatFinite h runtime target
  | condBr c yes no =>
    simp only [execTerm]
    split
    · rename_i value _
      cases value
      · exact execEdge_floatFinite runtime h ht.2.2
      · exact execEdge_floatFinite runtime h ht.2.1
    · trivial
  | installHandler slot target kind => exact pushHandler_floatFinite h slot target kind
  | removeTry slot => exact popHandler_floatFinite h slot .tryHandler
  | landingPad slot => exact tryCase_floatFinite h slot
  | raiseTryClause o =>
    simp only [execTerm]
    split
    · rename_i v hv
      exact raise_floatFinite h ⟨ff_pair (.atom _) (read_floatFinite h.1.1 ht hv), .nil⟩
    · trivial
  | finishCatch slot => exact catchEnd_floatFinite h runtime slot
  | throwException cls r t =>
    simp only [execTerm]
    split
    · rename_i rv tv hr htv
      exact raise_floatFinite h ⟨read_floatFinite h.1.1 ht.1 hr, read_floatFinite h.1.1 ht.2 htv⟩
    · trivial
  | callDirect target args mode =>
    simp only [execTerm]
    split
    · rename_i vs hvs
      exact (step_prepend (enterCall_floatFinite (state_charge h runtime 1) _
        (reads_floatFinite h.1.1 ht hvs) mode) _)
    · trivial
  | reenterLocal target args =>
    simp only [execTerm]
    split
    · trivial
    · rename_i vs hvs
      exact ⟨⟨regs_ofList (reads_floatFinite h.1.1 ht hvs), fun _ _ hc => by cases hc⟩,
        h.2.1, h.2.2⟩
  | callWorker target params args mode =>
    simp only [execTerm]
    split
    · rename_i vs hvs
      split
      · exact (step_prepend (enterCall_floatFinite (state_charge h runtime 1) _
          (reads_floatFinite h.1.1 ht hvs) mode) _)
      · trivial
    · trivial
  | callImport m f args mode =>
    simp only [execTerm]
    split
    · rename_i vs hvs
      exact callExt_ok hw p.exports p.funs h m f (reads_floatFinite h.1.1 ht hvs) mode
    · trivial
  | callClosure fo args mode =>
    simp only [execTerm]
    split
    · rename_i fv vs hfv hvs
      exact callFun_ok hw p.exports p.funs h (read_floatFinite h.1.1 ht.1 hfv)
        (reads_floatFinite h.1.1 ht.2 hvs) mode
    · trivial
  | callApply mo fo args mode =>
    simp only [execTerm]
    split
    · rename_i mv fv vs hm hf hvs
      exact apply_ok hw p.exports p.funs h mv fv (reads_floatFinite h.1.1 ht.2.2 hvs) mode
    · trivial
  | recvWait resume t =>
    simp only [execTerm]
    split
    · rename_i v hv
      exact waitTimeout_floatFinite hw h resume (read_floatFinite h.1.1 ht hv)
    · trivial
  | recvWaitForever resume => exact waitTimeout_floatFinite hw h resume (.atom _)
  | checkReductions cost => exact state_advance (state_charge h runtime cost)
  | ret o =>
    simp only [execTerm]
    split
    · rename_i v hv
      exact returnValue_floatFinite h (read_floatFinite h.1.1 ht hv)
    · trivial
  | retMany os =>
    simp only [execTerm]
    split
    · rename_i vs hvs
      exact returnValues_floatFinite h (reads_floatFinite h.1.1 ht hvs)
    · trivial

theorem peek_floatFinite {mb : Mailbox} (h : mb.FloatFinite) {m : Message}
    (hp : mb.peek = some m) : m.value.FloatFinite := by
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

theorem execExtPrimitive_ok {runtime : Runtime World} (hw : WorldStoreFloatFinite runtime ok) {s : State World} (h : State.FloatFinite ok s)
    {op : ExtPrim} {args : List Operand} (hop : ExtPrim.FloatFiniteOp op)
    (ha : Operands.FloatFinite args) (writes : List Nat)
    {fail : State World → Exception → TracedStep (State World)}
    (hfail : ∀ next exc, State.FloatFinite ok next → exc.FloatFinite →
      StepFloatFinite ok (fail next exc)) :
    StepFloatFinite ok (execExtPrimitive runtime s op args writes fail) := by
  unfold execExtPrimitive
  split
  · trivial
  · rename_i vs hvs
    have hv := reads_floatFinite h.1.1 ha hvs
    have hp := extPrim_ok hw s.currentModule (process := s.process) hop hv h.2.2
    revert hp
    cases op.eval runtime s.currentModule s.process vs with
    | malformed => intro _; trivial
    | values defs process ev =>
      intro hp
      dsimp only
      split
      · trivial
      · rename_i regs hregs
        exact ⟨⟨bindResults_floatFinite h.1.1 hp.1 hregs, h.1.2⟩, h.2.1, hp.2⟩
    | failed exc process ev =>
      intro hp
      dsimp only
      apply step_prepend
      exact hfail _ exc ⟨h.1, h.2.1, hp.2⟩ hp.1

theorem landingValues_floatFinite (runtime : Runtime World) (kind : HandlerKind) {exc : Exception}
    (he : exc.FloatFinite) : ∀ v ∈ landingValues runtime kind exc, v.FloatFinite := by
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
    · exact ff_pair (.atom _) he.1
    · exact ff_pair (.atom _) (ff_pair he.1 he.2)


theorem nifCall_ok {runtime : Runtime World} (hw : WorldStoreFloatFinite runtime ok)
    {s : State World} (h : State.FloatFinite ok s) (m f : Nat) {vals : List FullVal}
    (ha : ∀ a ∈ vals, a.FloatFinite) : StepFloatFinite ok (nifCall runtime s m f vals) :=
  apply_ok hw nifExports nifFuns h (.atom m) (.atom f) ha .tail

theorem waitValue_floatFinite (runtime : Runtime World) {value : FullVal} (hv : value.FloatFinite) :
    (waitValue runtime value).FloatFinite := by
  unfold waitValue
  split
  · exact hv
  · exact .atom _

theorem execWait_floatFinite {runtime : Runtime World} (hw : WorldStoreFloatFinite runtime ok)
    {s : State World} (h : State.FloatFinite ok s) {value : FullVal} (hv : value.FloatFinite)
    (timedOut : Option Nat) {resume : Edge} (he : Edge.FloatFinite resume) :
    StepFloatFinite ok (execWait runtime s value timedOut resume) := by
  unfold execWait
  have hw := waitTimeout_floatFinite hw h s.advance.frame.point.pc hv
  revert hw
  cases waitTimeout runtime s s.advance.frame.point.pc value with
  | next tr next =>
    intro hw
    dsimp only
    split
    · exact hw
    · split
      · exact state_atPc hw _
      · exact step_prepend (execEdge_floatFinite runtime hw he) _
  | done tr fin => intro hw; exact hw
  | blocked tr sus => intro hw; exact hw
  | stuck => intro hw; exact hw

theorem execExt_ok {runtime : Runtime World} (hw : WorldStoreFloatFinite runtime ok) (p : Program)
    {s : State World} (h : State.FloatFinite ok s) {block : ExtBlock}
    (hb : ExtBlock.FloatFinite block) : StepFloatFinite ok (execExt runtime p s block) := by
  cases block with
  | primitive op args writes failure =>
    simp only [execExt]
    refine execExtPrimitive_ok hw h hb.1 hb.2 writes ?_
    intro next exc hn he
    split
    · exact jump_floatFinite hn runtime _
    · exact raise_floatFinite hn he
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
    · trivial
    · have hin : State.FloatFinite ok
          { s with frame := { s.frame with handlers := [handler.handler] }, stack := [] } :=
        ⟨⟨h.1.1, h.1.2⟩, (fun c hc => by cases hc), h.2.2⟩
      have hx := execTerm_ok hw p hin hb
      revert hx
      cases execTerm runtime p
          { s with frame := { s.frame with handlers := [handler.handler] }, stack := [] } call with
      | next ev next =>
        intro hn
        refine ⟨⟨hn.1.1, hn.1.2⟩, ?_, hn.2.2⟩
        intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
          exact hn.2.1 c' hc'
        · exact h.2.1 c hc
      | done ev fin => intro hx; exact hx
      | blocked ev sus =>
        intro hn
        refine ⟨hn.1, ?_, hn.2.2⟩
        intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · exact hn.2.1 c hc
        · exact h.2.1 c hc
      | stuck => intro _; trivial
  | select kind v cases fallback =>
    simp only [execExt]
    split
    · trivial
    · apply execEdge_floatFinite runtime h
      rcases selectDestination_mem kind _ cases fallback with he | ⟨c, hc, he⟩
      · rw [he]; exact hb.2.1
      · rw [he]; exact hb.2.2 c hc
  | recvPeek message flag =>
    have hl := lookIn_floatFinite hw h.2.2
    refine ⟨⟨regs_write ?_ (.bool _), h.1.2⟩, h.2.1, ⟨hl.1.1, ?_⟩, hl.2⟩
    · intro q w hq
      simp only at hq
      split at hq
      · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hq
        exact peek_floatFinite hl.1 hm
      · exact h.1.1 q w hq
    · intro m hm
      exact peek_floatFinite hl.1 hm
  | recvWait d timedOut resume =>
    simp only [execExt]
    split
    · rename_i v hv
      exact execWait_floatFinite hw h (waitValue_floatFinite runtime (read_floatFinite h.1.1 hb.1 hv)) _ hb.2
    · trivial
  | recvWaitForever resume =>
    exact execWait_floatFinite hw h (.atom _) _ hb
  | nifStart m f a args writes boxed =>
    simp only [execExt]
    unfold execNifStart
    split
    · split
      · split
        · split
          · rename_i ma fa vs _ hvs
            exact nifCall_ok hw h ma fa (reads_floatFinite h.1.1 hb.2.2.2 hvs)
          · trivial
        · trivial
      · split
        · rename_i regs hregs
          refine (state_withRegs h (bindResults_floatFinite h.1.1 ?_ hregs))
          intro v hv
          obtain ⟨_, -, rfl⟩ := List.mem_map.mp hv
          unfold nifFalse; split <;> simp
        · trivial
    · trivial
  | landing kind writes =>
    simp only [execExt]
    split
    · rename_i handler exc hc
      split
      · split
        · rename_i regs hregs
          exact ⟨⟨bindResults_floatFinite h.1.1
            (landingValues_floatFinite runtime kind (h.1.2 handler exc hc)) hregs,
            fun _ _ hc' => by cases hc'⟩, h.2.1, h.2.2⟩
        · trivial
      · trivial
    · trivial

/-- **Every FullSsa step keeps `FloatFinite`**: the state it reaches, or the value it ends with, is
`FloatFinite`. -/
theorem step_ok {runtime : Runtime World} (hw : WorldStoreFloatFinite runtime ok) {p : Program}
    (hp : Program.FloatFinite p) {s : State World} (h : State.FloatFinite ok s) :
    StepFloatFinite ok (FullSsa.step runtime p s) := by
  unfold FullSsa.step
  split
  · trivial
  · rename_i block hblock
    have hb := hp _ _ _ hblock
    cases block with
    | prim b => exact execPrim_ok hw h hb
    | control t => exact execTerm_ok hw p h hb
    | ext e => exact execExt_ok hw p h hb

end BeamcProofs.Sim.FloatFinite
