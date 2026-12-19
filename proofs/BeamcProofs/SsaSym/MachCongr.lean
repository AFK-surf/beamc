import BeamcProofs.SsaSym.Rel

/-!
# Group 4, machine level: the FullSsa machine operations respect `StateRelS`

Every operation below reads registers only through operands (checked by the caller), so
two states related by `StateRelS R Rs` step to results related as `After R Rs` says: the
same relations while the stack is unchanged, a fresh one for a callee, the saved caller's
one after a return or an unwinding exception.
-/

namespace BeamcProofs.SsaSym

open Spec FullMachine

abbrev Regs := RegFile → RegFile → Prop

theorem frameRel_iff {R : Regs} {a b : Frame} :
    FrameRel R a b ↔ R a.regs b.regs ∧ a.point = b.point ∧ a.handlers = b.handlers ∧
      a.caught = b.caught := by
  rcases a with ⟨pa, ra, ha, ca⟩
  rcases b with ⟨pb, rb, hb, cb⟩
  simp [FrameRel]

theorem contRel_iff {R : Regs} {a b : Continuation} :
    ContRel R a b ↔ FrameRel R a.frame b.frame ∧ a.dst = b.dst ∧
      a.workerDsts = b.workerDsts ∧ a.callHandler = b.callHandler := by
  rcases a with ⟨⟨pa, ra, ha, ca⟩, da, wa, cha⟩
  rcases b with ⟨⟨pb, rb, hb, cb⟩, db, wb, chb⟩
  simp [ContRel, FrameRel]
  tauto

/-- Build a related pair of states from shared parts. -/
theorem stateRelS_mk {R : Regs} {Rs : List Regs} {pt : Point} {r₁ r₂ : RegFile}
    {h : List Handler} {c : Option (Handler × Exception)} {st₁ st₂ : List Continuation}
    {pr : Process World} (hr : R r₁ r₂) (hs : StackRel Rs st₁ st₂) :
    StateRelS R Rs (⟨⟨pt, r₁, h, c⟩, st₁, pr⟩ : State World) ⟨⟨pt, r₂, h, c⟩, st₂, pr⟩ :=
  ⟨rfl, ⟨hr, rfl⟩, hs⟩

/-- Take a related pair of states apart: the same point, handlers, caught exception and
process, related registers and stacks. -/
theorem stateRelS_cases {R : Regs} {Rs : List Regs} {s₁ s₂ : State World}
    (h : StateRelS R Rs s₁ s₂) :
    ∃ pt r₁ r₂ hs c st₁ st₂ pr, s₁ = ⟨⟨pt, r₁, hs, c⟩, st₁, pr⟩ ∧
      s₂ = ⟨⟨pt, r₂, hs, c⟩, st₂, pr⟩ ∧ R r₁ r₂ ∧ StackRel Rs st₁ st₂ := by
  obtain ⟨hp, hf, hst⟩ := h
  obtain ⟨hr, hpt, hh, hc⟩ := frameRel_iff.mp hf
  rcases s₁ with ⟨⟨pt₁, r₁, h₁, c₁⟩, st₁, pr₁⟩
  rcases s₂ with ⟨⟨pt₂, r₂, h₂, c₂⟩, st₂, pr₂⟩
  simp only at hp hr hpt hh hc hst
  subst hp hpt hh hc
  exact ⟨_, _, _, _, _, _, _, _, rfl, rfl, hr, hst⟩

theorem prepend_congr {Q : State World → State World → Prop} (tr : Trace)
    {x y : TracedStep (State World)} (h : StepRel Q x y) :
    StepRel Q (x.prepend tr) (y.prepend tr) := by
  cases x <;> cases y <;> simp only [StepRel] at h <;>
    simp only [TracedStep.prepend, StepRel] <;> first | trivial | exact ⟨by rw [h.1], h.2⟩

theorem After.prepend {R : Regs} {Rs : List Regs} (tr : Trace) {x y : TracedStep (State World)}
    (h : After R Rs x y) : After R Rs (x.prepend tr) (y.prepend tr) := by
  cases h with
  | same h => exact .same (prepend_congr tr h)
  | call h => exact .call fun R' rel => prepend_congr tr (h R' rel)
  | tail h => exact .tail fun R' rel => prepend_congr tr (h R' rel)
  | pop k drop h => exact .pop k drop (prepend_congr tr h)

theorem jump_congr {R : Regs} {Rs : List Regs} (runtime : Runtime World)
    {s₁ s₂ : State World} (t : Nat) (h : StateRelS R Rs s₁ s₂) :
    StepRel (StateRelS R Rs) (jump runtime s₁ t) (jump runtime s₂ t) := by
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRelS_cases h
  unfold jump
  dsimp only
  split
  · exact ⟨rfl, stateRelS_mk hr hst⟩
  · exact ⟨rfl, stateRelS_mk hr hst⟩

/-- An unwinding exception lands in the active frame or in some saved caller. -/
def Popped (R : Regs) (Rs : List Regs) (x y : TracedStep (State World)) : Prop :=
  StepRel (StateRelS R Rs) x y ∨
    ∃ k R' rest, Rs.drop k = R' :: rest ∧ StepRel (StateRelS R' rest) x y

theorem Popped.after {R : Regs} {Rs : List Regs} {x y : TracedStep (State World)}
    (h : Popped R Rs x y) : After R Rs x y := by
  rcases h with h | ⟨k, R', rest, drop, h⟩
  · exact .same h
  · exact .pop k drop h

theorem unwind_congr (process : Process World) (exc : Exception) :
    ∀ (n : Nat) {R : Regs} {Rs : List Regs} (f₁ f₂ : Frame) (st₁ st₂ : List Continuation),
      st₁.length ≤ n → FrameRel R f₁ f₂ → StackRel Rs st₁ st₂ →
      Popped R Rs (unwind process exc f₁ st₁) (unwind process exc f₂ st₂)
  | n, R, Rs, f₁, f₂, st₁, st₂, hn, hf, hst => by
    obtain ⟨hr, hpt, hh, hc⟩ := frameRel_iff.mp hf
    rw [unwind.eq_def, unwind.eq_def]
    dsimp only
    rw [← hh]
    cases hfh : f₁.handlers with
    | cons hd tl =>
      dsimp only
      exact .inl ⟨rfl, rfl, frameRel_iff.mpr ⟨hr, by rw [hpt], rfl, rfl⟩, hst⟩
    | nil =>
      dsimp only
      cases hst with
      | nil => exact .inl ⟨rfl, rfl⟩
      | cons hrel hc' rest =>
        rename_i Q Qs c₁ c₂ cs₁ cs₂
        obtain ⟨hcf, hd, hw, hch⟩ := contRel_iff.mp hc'
        dsimp only
        rw [← hch]
        cases c₁.callHandler with
        | some handler =>
          dsimp only
          obtain ⟨hr', hpt', hh', hc''⟩ := frameRel_iff.mp hcf
          exact .inr ⟨0, Q, Qs, rfl,
            rfl, rfl, frameRel_iff.mpr ⟨hr', by rw [hpt'], hh', rfl⟩, rest⟩
        | none =>
          dsimp only
          cases n with
          | zero => simp at hn
          | succ n =>
            rcases unwind_congr process exc n _ _ _ _ (by simp at hn; omega) hcf rest with
              h | ⟨k, R', rest', drop, h⟩
            · exact .inr ⟨0, Q, Qs, rfl, h⟩
            · exact .inr ⟨k + 1, R', rest', by simpa using drop, h⟩

theorem raise_congr {R : Regs} {Rs : List Regs} {s₁ s₂ : State World} (e : Exception)
    (h : StateRelS R Rs s₁ s₂) : After R Rs (s₁.raise e) (s₂.raise e) := by
  obtain ⟨hp, hf, hst⟩ := h
  unfold State.raise
  rw [hp]
  exact (unwind_congr _ e _ _ _ _ _ (Nat.le_refl _) hf hst).after

theorem contRel_refl {R : Regs} (rel : RegRel R) (c : Continuation) :
    ContRel R c c := ⟨⟨rel.refl _, rfl⟩, rfl⟩

theorem writeMany_congr {R : Regs} (rel : RegRel R) :
    ∀ (ds : List Nat) (vs : List FullVal) {r₁ r₂ : RegFile}, R r₁ r₂ →
      Option.Rel R (r₁.writeMany ds vs) (r₂.writeMany ds vs)
  | [], [], _, _, h => .some h
  | d :: ds, v :: vs, _, _, h => writeMany_congr rel ds vs (rel.write d v h)
  | [], _ :: _, _, _, _ => .none
  | _ :: _, [], _, _, _ => .none

theorem pushHandler_congr {R : Regs} {Rs : List Regs} {s₁ s₂ : State World}
    (slot target : Nat) (kind : HandlerKind) (h : StateRelS R Rs s₁ s₂) :
    StepRel (StateRelS R Rs) (pushHandler s₁ slot target kind)
      (pushHandler s₂ slot target kind) := by
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRelS_cases h
  exact ⟨rfl, stateRelS_mk hr hst⟩

theorem tryEnd_congr {R : Regs} {Rs : List Regs} {s₁ s₂ : State World}
    (slot : Nat) (h : StateRelS R Rs s₁ s₂) :
    StepRel (StateRelS R Rs) (tryEnd s₁ slot) (tryEnd s₂ slot) := by
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRelS_cases h
  unfold tryEnd
  unfold BeamcProofs.Spec.FullMachine.popHandler
  dsimp only
  split
  · split
    · exact ⟨rfl, stateRelS_mk hr hst⟩
    · trivial
  · trivial

theorem tryCase_congr {R : Regs} {Rs : List Regs} (rel : RegRel R) {s₁ s₂ : State World}
    (slot : Nat) (h : StateRelS R Rs s₁ s₂) :
    StepRel (StateRelS R Rs) (tryCase s₁ slot) (tryCase s₂ slot) := by
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRelS_cases h
  unfold tryCase
  dsimp only
  split
  · split
    · exact ⟨rfl, stateRelS_mk (rel.write _ _ (rel.write _ _ (rel.write _ _ hr))) hst⟩
    · trivial
  · trivial

theorem catchEnd_congr {R : Regs} {Rs : List Regs} (rel : RegRel R) (runtime : Runtime World)
    {s₁ s₂ : State World} (slot : Nat) (h : StateRelS R Rs s₁ s₂) :
    StepRel (StateRelS R Rs) (catchEnd runtime s₁ slot) (catchEnd runtime s₂ slot) := by
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRelS_cases h
  unfold catchEnd
  dsimp only
  split
  · split
    · exact ⟨rfl, stateRelS_mk (rel.write _ _ hr) hst⟩
    · trivial
  · unfold BeamcProofs.Spec.FullMachine.popHandler
    dsimp only
    split
    · split
      · exact ⟨rfl, stateRelS_mk hr hst⟩
      · trivial
    · trivial

/-- A return continues in the first saved caller, written with the returned values. -/
theorem returnValues_congr {R : Regs} {Rs : List Regs}
    {s₁ s₂ : State World} (vs : List FullVal) (h : StateRelS R Rs s₁ s₂) :
    After R Rs (returnValues s₁ vs) (returnValues s₂ vs) := by
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRelS_cases h
  unfold returnValues
  dsimp only
  cases hst with
  | nil =>
    dsimp only
    refine .same ?_
    split <;> first | exact ⟨rfl, rfl⟩ | trivial
  | cons hrel hc rest =>
    rename_i Q Qs c₁ c₂ cs₁ cs₂
    obtain ⟨hcf, hd, hw, hch⟩ := contRel_iff.mp hc
    obtain ⟨hr', hpt', hh', hc'⟩ := frameRel_iff.mp hcf
    dsimp only
    rw [← hd, ← hw]
    refine .pop 0 (R' := Q) (rest := Qs) rfl ?_
    have := writeMany_congr hrel (c₁.workerDsts.getD [c₁.dst]) vs hr'
    revert this
    generalize c₁.frame.regs.writeMany (c₁.workerDsts.getD [c₁.dst]) vs = w₁
    generalize c₂.frame.regs.writeMany (c₁.workerDsts.getD [c₁.dst]) vs = w₂
    intro hw'
    cases hw' with
    | none => trivial
    | some hrr =>
      exact ⟨rfl, rfl, frameRel_iff.mpr ⟨hrr, hpt', hh', hc'⟩, rest⟩

/-- A kept call pushes the caller with its relation; the callee may start with any. -/
theorem enterCall_congr {R : Regs} {Rs : List Regs} (rel : RegRel R) {s₁ s₂ : State World}
    (point : Point) (args : List FullVal) (mode : CallMode) (h : StateRelS R Rs s₁ s₂) :
    After R Rs (enterCall s₁ point args mode) (enterCall s₂ point args mode) := by
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRelS_cases h
  unfold enterCall
  cases mode with
  | tail => exact .tail fun R' rel' => ⟨rfl, rfl, ⟨rel'.refl _, rfl⟩, hst⟩
  | keep dst => exact .call fun R' rel' => ⟨rfl, rfl, ⟨rel'.refl _, rfl⟩, .cons rel ⟨⟨hr, rfl⟩, rfl⟩ hst⟩
  | keepMany dsts =>
    exact .call fun R' rel' => ⟨rfl, rfl, ⟨rel'.refl _, rfl⟩, .cons rel ⟨⟨hr, rfl⟩, rfl⟩ hst⟩

theorem callLocal_congr {R : Regs} {Rs : List Regs} (rel : RegRel R) (runtime : Runtime World)
    {s₁ s₂ : State World} (pc : Nat) (args : List FullVal) (mode : CallMode)
    (h : StateRelS R Rs s₁ s₂) :
    After R Rs (callLocal runtime s₁ pc args mode) (callLocal runtime s₂ pc args mode) := by
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRelS_cases h
  unfold callLocal
  exact (enterCall_congr rel _ args mode (stateRelS_mk hr hst)).prepend _

theorem invokeResolved_congr {R : Regs} {Rs : List Regs} (rel : RegRel R)
    (runtime : Runtime World) (exports : Exports) {s₁ s₂ : State World}
    (modAtom funAtom : Nat) (args : List FullVal) (mode : CallMode)
    (h : StateRelS R Rs s₁ s₂) :
    After R Rs (invokeResolved runtime exports s₁ modAtom funAtom args mode)
      (invokeResolved runtime exports s₂ modAtom funAtom args mode) := by
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRelS_cases h
  unfold invokeResolved
  simp only [State.currentModule]
  split
  · exact enterCall_congr rel _ args mode (stateRelS_mk hr hst)
  · apply After.prepend
    split
    · unfold BeamcProofs.Spec.FullMachine.returnCall
      dsimp only
      split
      · exact returnValues_congr _ (stateRelS_mk hr hst)
      · exact .same ⟨rfl, stateRelS_mk (rel.write _ _ hr) hst⟩
      · exact .same ⟨rfl, stateRelS_mk (rel.write _ _ hr) hst⟩
      · exact .same trivial
    · exact raise_congr _ (stateRelS_mk hr hst)
  · exact raise_congr _ (stateRelS_mk hr hst)

theorem enterLocalFun_congr {R : Regs} {Rs : List Regs} (rel : RegRel R) (funs : FunEntries)
    {s₁ s₂ : State World} (funVal : FullVal) (modAtom index arity : Nat)
    (captures args : List FullVal) (mode : CallMode) (h : StateRelS R Rs s₁ s₂) :
    After R Rs (enterLocalFun runtime funs s₁ funVal modAtom index arity captures args mode)
      (enterLocalFun runtime funs s₂ funVal modAtom index arity captures args mode) := by
  unfold enterLocalFun
  split
  · exact raise_congr _ h
  · split
    · split
      · exact enterCall_congr rel _ _ mode h
      · exact raise_congr _ h
    · exact raise_congr _ h

theorem invokeExport_congr {R : Regs} {Rs : List Regs} (rel : RegRel R)
    (runtime : Runtime World) (exports : Exports) (funs : FunEntries) {s₁ s₂ : State World}
    (modAtom funAtom : Nat) (args : List FullVal) (mode : CallMode)
    (h : StateRelS R Rs s₁ s₂) :
    After R Rs (invokeExport runtime exports funs s₁ modAtom funAtom args mode)
      (invokeExport runtime exports funs s₂ modAtom funAtom args mode) := by
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRelS_cases h
  unfold invokeExport
  split
  · cases unwrapApply runtime modAtom funAtom args with
    | call m f xs evs cost =>
      unfold State.charge
      dsimp only
      exact ((invokeResolved_congr rel runtime exports m f xs mode (stateRelS_mk hr hst)).prepend _).prepend _
    | localFun funVal m index arity captures xs evs cost =>
      unfold State.charge
      dsimp only
      exact ((enterLocalFun_congr rel funs funVal m index arity captures xs mode
        (stateRelS_mk hr hst)).prepend _).prepend _
    | raise exc evs cost =>
      unfold State.charge
      dsimp only
      exact ((raise_congr _ (stateRelS_mk hr hst)).prepend _).prepend _
  · exact invokeResolved_congr rel runtime exports _ _ args mode (stateRelS_mk hr hst)

theorem callExt_congr {R : Regs} {Rs : List Regs} (rel : RegRel R) (runtime : Runtime World)
    (exports : Exports) (funs : FunEntries) {s₁ s₂ : State World} (modAtom funAtom : Nat)
    (args : List FullVal) (mode : CallMode) (h : StateRelS R Rs s₁ s₂) :
    After R Rs (callExt runtime exports funs s₁ modAtom funAtom args mode)
      (callExt runtime exports funs s₂ modAtom funAtom args mode) := by
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRelS_cases h
  unfold callExt
  exact (invokeExport_congr rel runtime exports funs _ _ args mode (stateRelS_mk hr hst)).prepend _

theorem apply_congr {R : Regs} {Rs : List Regs} (rel : RegRel R) (runtime : Runtime World)
    (exports : Exports) (funs : FunEntries) {s₁ s₂ : State World} (modVal funVal : FullVal)
    (args : List FullVal) (mode : CallMode) (h : StateRelS R Rs s₁ s₂) :
    After R Rs (apply runtime exports funs s₁ modVal funVal args mode)
      (apply runtime exports funs s₂ modVal funVal args mode) := by
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRelS_cases h
  unfold apply
  apply After.prepend
  split
  · exact (invokeExport_congr rel runtime exports funs _ _ args mode (stateRelS_mk hr hst)).prepend _
  · exact raise_congr _ (stateRelS_mk hr hst)

theorem callFun_congr {R : Regs} {Rs : List Regs} (rel : RegRel R) (runtime : Runtime World)
    (exports : Exports) (funs : FunEntries) {s₁ s₂ : State World} (funVal : FullVal)
    (args : List FullVal) (mode : CallMode) (h : StateRelS R Rs s₁ s₂) :
    After R Rs (callFun runtime exports funs s₁ funVal args mode)
      (callFun runtime exports funs s₂ funVal args mode) := by
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRelS_cases h
  unfold callFun
  apply After.prepend
  split
  · apply After.prepend
    split
    · split
      · exact raise_congr _ (stateRelS_mk hr hst)
      · split
        · split
          · exact enterCall_congr rel _ _ mode (stateRelS_mk hr hst)
          · exact raise_congr _ (stateRelS_mk hr hst)
        · exact raise_congr _ (stateRelS_mk hr hst)
    · split
      · exact invokeExport_congr rel runtime exports funs _ _ args mode (stateRelS_mk hr hst)
      · exact raise_congr _ (stateRelS_mk hr hst)
    · exact raise_congr _ (stateRelS_mk hr hst)
  · exact raise_congr _ (stateRelS_mk hr hst)

theorem waitTimeout_congr {R : Regs} {Rs : List Regs} (runtime : Runtime World)
    {s₁ s₂ : State World} (resume : Nat) (timeout : FullVal) (h : StateRelS R Rs s₁ s₂) :
    After R Rs (waitTimeout runtime s₁ resume timeout)
      (waitTimeout runtime s₂ resume timeout) := by
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRelS_cases h
  unfold waitTimeout
  dsimp only
  split
  · exact raise_congr _ (stateRelS_mk hr hst)
  · refine .same ?_
    split
    · exact jump_congr runtime _ (stateRelS_mk hr hst)
    · split
      · exact ⟨rfl, stateRelS_mk hr hst⟩
      · split
        · exact prepend_congr _ (jump_congr runtime _ (stateRelS_mk hr hst))
        · split
          · exact ⟨rfl, stateRelS_mk hr hst⟩
          · trivial
        · exact ⟨rfl, stateRelS_mk hr hst⟩

end BeamcProofs.SsaSym
