import BeamcProofs.SsaSym.Rel

/-!
# Group 4, machine level: the FullSsa machine operations respect `StateRel`

Every operation below reads registers only through operands (checked by the caller), so
two states related by `StateRel R` step to related results.
-/

namespace BeamcProofs.SsaSym

open Spec FullMachine

theorem frameRel_iff {R : RegFile → RegFile → Prop} {a b : Frame} :
    FrameRel R a b ↔ R a.regs b.regs ∧ a.point = b.point ∧ a.handlers = b.handlers ∧
      a.caught = b.caught := by
  rcases a with ⟨pa, ra, ha, ca⟩
  rcases b with ⟨pb, rb, hb, cb⟩
  simp [FrameRel]

theorem contRel_iff {R : RegFile → RegFile → Prop} {a b : Continuation} :
    ContRel R a b ↔ FrameRel R a.frame b.frame ∧ a.dst = b.dst ∧
      a.workerDsts = b.workerDsts ∧ a.callHandler = b.callHandler := by
  rcases a with ⟨⟨pa, ra, ha, ca⟩, da, wa, cha⟩
  rcases b with ⟨⟨pb, rb, hb, cb⟩, db, wb, chb⟩
  simp [ContRel, FrameRel]
  tauto

/-- Build a related pair of states from shared parts. -/
theorem stateRel_mk {R : RegFile → RegFile → Prop} {pt : Point} {r₁ r₂ : RegFile}
    {h : List Handler} {c : Option (Handler × Exception)} {st₁ st₂ : List Continuation}
    {pr : Process World} (hr : R r₁ r₂) (hs : List.Forall₂ (ContRel R) st₁ st₂) :
    StateRel R (⟨⟨pt, r₁, h, c⟩, st₁, pr⟩ : State World) ⟨⟨pt, r₂, h, c⟩, st₂, pr⟩ :=
  ⟨rfl, ⟨hr, rfl⟩, hs⟩

/-- Take a related pair of states apart: the same point, handlers, caught exception and
process, related registers and stacks. -/
theorem stateRel_cases {R : RegFile → RegFile → Prop} {s₁ s₂ : State World}
    (h : StateRel R s₁ s₂) :
    ∃ pt r₁ r₂ hs c st₁ st₂ pr, s₁ = ⟨⟨pt, r₁, hs, c⟩, st₁, pr⟩ ∧
      s₂ = ⟨⟨pt, r₂, hs, c⟩, st₂, pr⟩ ∧ R r₁ r₂ ∧ List.Forall₂ (ContRel R) st₁ st₂ := by
  obtain ⟨hp, hf, hst⟩ := h
  obtain ⟨hr, hpt, hh, hc⟩ := frameRel_iff.mp hf
  rcases s₁ with ⟨⟨pt₁, r₁, h₁, c₁⟩, st₁, pr₁⟩
  rcases s₂ with ⟨⟨pt₂, r₂, h₂, c₂⟩, st₂, pr₂⟩
  simp only at hp hr hpt hh hc hst
  subst hp hpt hh hc
  exact ⟨_, _, _, _, _, _, _, _, rfl, rfl, hr, hst⟩

theorem jump_congr {R : RegFile → RegFile → Prop} (runtime : Runtime World)
    {s₁ s₂ : State World} (t : Nat) (h : StateRel R s₁ s₂) :
    StepRel (StateRel R) (jump runtime s₁ t) (jump runtime s₂ t) := by
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRel_cases h
  unfold jump
  dsimp only
  split
  · exact ⟨rfl, stateRel_mk hr hst⟩
  · exact ⟨rfl, stateRel_mk hr hst⟩

theorem unwind_congr {R : RegFile → RegFile → Prop} (process : Process World) (exc : Exception) :
    ∀ (n : Nat) (f₁ f₂ : Frame) (st₁ st₂ : List Continuation), st₁.length ≤ n →
      FrameRel R f₁ f₂ → List.Forall₂ (ContRel R) st₁ st₂ →
      StepRel (StateRel R) (unwind process exc f₁ st₁) (unwind process exc f₂ st₂)
  | n, f₁, f₂, st₁, st₂, hn, hf, hst => by
    obtain ⟨hr, hpt, hh, hc⟩ := frameRel_iff.mp hf
    rw [unwind.eq_def, unwind.eq_def]
    dsimp only
    rw [← hh]
    cases hfh : f₁.handlers with
    | cons hd tl =>
      dsimp only
      refine ⟨rfl, rfl, frameRel_iff.mpr ⟨hr, by rw [hpt], rfl, rfl⟩, hst⟩
    | nil =>
      dsimp only
      cases hst with
      | nil => exact ⟨rfl, rfl⟩
      | cons hc' rest =>
        rename_i c₁ c₂ cs₁ cs₂
        obtain ⟨hcf, hd, hw, hch⟩ := contRel_iff.mp hc'
        dsimp only
        rw [← hch]
        cases c₁.callHandler with
        | some handler =>
          dsimp only
          obtain ⟨hr', hpt', hh', hc''⟩ := frameRel_iff.mp hcf
          refine ⟨rfl, rfl, frameRel_iff.mpr ⟨hr', by rw [hpt'], hh', rfl⟩, rest⟩
        | none =>
          dsimp only
          cases n with
          | zero => simp at hn
          | succ n =>
            exact unwind_congr process exc n _ _ _ _ (by simp at hn; omega) hcf rest

theorem raise_congr {R : RegFile → RegFile → Prop} {s₁ s₂ : State World} (e : Exception)
    (h : StateRel R s₁ s₂) : StepRel (StateRel R) (s₁.raise e) (s₂.raise e) := by
  obtain ⟨hp, hf, hst⟩ := h
  unfold State.raise
  rw [hp]
  exact unwind_congr _ e _ _ _ _ _ (Nat.le_refl _) hf hst

/-- Unfold a private definition of `Spec/FullMachine.lean` in the goal. -/
local elab "unfold_machine " helper:ident : tactic => do
  let declaration := Lean.mkPrivateNameCore `BeamcProofs.Spec.FullMachine
    (Lean.Name.append `BeamcProofs.Spec.FullMachine helper.getId.eraseMacroScopes)
  Lean.Elab.Tactic.unfoldTarget declaration

theorem prepend_congr {Q : State World → State World → Prop} (tr : Trace)
    {x y : TracedStep (State World)} (h : StepRel Q x y) :
    StepRel Q (x.prepend tr) (y.prepend tr) := by
  cases x <;> cases y <;> simp only [StepRel] at h <;>
    simp only [TracedStep.prepend, StepRel] <;> first | trivial | exact ⟨by rw [h.1], h.2⟩

theorem contRel_refl {R : RegFile → RegFile → Prop} (rel : RegRel R) (c : Continuation) :
    ContRel R c c := ⟨⟨rel.refl _, rfl⟩, rfl⟩

theorem writeMany_congr {R : RegFile → RegFile → Prop} (rel : RegRel R) :
    ∀ (ds : List Nat) (vs : List FullVal) {r₁ r₂ : RegFile}, R r₁ r₂ →
      Option.Rel R (r₁.writeMany ds vs) (r₂.writeMany ds vs)
  | [], [], _, _, h => .some h
  | d :: ds, v :: vs, _, _, h => writeMany_congr rel ds vs (rel.write d v h)
  | [], _ :: _, _, _, _ => .none
  | _ :: _, [], _, _, _ => .none

theorem pushHandler_congr {R : RegFile → RegFile → Prop} {s₁ s₂ : State World}
    (slot target : Nat) (kind : HandlerKind) (h : StateRel R s₁ s₂) :
    StepRel (StateRel R) (pushHandler s₁ slot target kind) (pushHandler s₂ slot target kind) := by
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRel_cases h
  exact ⟨rfl, stateRel_mk hr hst⟩

theorem tryEnd_congr {R : RegFile → RegFile → Prop} {s₁ s₂ : State World}
    (slot : Nat) (h : StateRel R s₁ s₂) :
    StepRel (StateRel R) (tryEnd s₁ slot) (tryEnd s₂ slot) := by
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRel_cases h
  unfold tryEnd
  unfold BeamcProofs.Spec.FullMachine.popHandler
  dsimp only
  split
  · split
    · exact ⟨rfl, stateRel_mk hr hst⟩
    · trivial
  · trivial

theorem tryCase_congr {R : RegFile → RegFile → Prop} (rel : RegRel R) {s₁ s₂ : State World}
    (slot : Nat) (h : StateRel R s₁ s₂) :
    StepRel (StateRel R) (tryCase s₁ slot) (tryCase s₂ slot) := by
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRel_cases h
  unfold tryCase
  dsimp only
  split
  · split
    · exact ⟨rfl, stateRel_mk (rel.write _ _ (rel.write _ _ (rel.write _ _ hr))) hst⟩
    · trivial
  · trivial

theorem catchEnd_congr {R : RegFile → RegFile → Prop} (rel : RegRel R) (runtime : Runtime World)
    {s₁ s₂ : State World} (slot : Nat) (h : StateRel R s₁ s₂) :
    StepRel (StateRel R) (catchEnd runtime s₁ slot) (catchEnd runtime s₂ slot) := by
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRel_cases h
  unfold catchEnd
  dsimp only
  split
  · split
    · exact ⟨rfl, stateRel_mk (rel.write _ _ hr) hst⟩
    · trivial
  · unfold BeamcProofs.Spec.FullMachine.popHandler
    dsimp only
    split
    · split
      · exact ⟨rfl, stateRel_mk hr hst⟩
      · trivial
    · trivial

theorem returnValues_congr {R : RegFile → RegFile → Prop} (rel : RegRel R)
    {s₁ s₂ : State World} (vs : List FullVal) (h : StateRel R s₁ s₂) :
    StepRel (StateRel R) (returnValues s₁ vs) (returnValues s₂ vs) := by
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRel_cases h
  unfold returnValues
  dsimp only
  cases hst with
  | nil =>
    dsimp only
    split <;> first | exact ⟨rfl, rfl⟩ | trivial
  | cons hc rest =>
    rename_i c₁ c₂ cs₁ cs₂
    obtain ⟨hcf, hd, hw, hch⟩ := contRel_iff.mp hc
    obtain ⟨hr', hpt', hh', hc'⟩ := frameRel_iff.mp hcf
    dsimp only
    rw [← hd, ← hw]
    have := writeMany_congr rel (c₁.workerDsts.getD [c₁.dst]) vs hr'
    revert this
    generalize c₁.frame.regs.writeMany (c₁.workerDsts.getD [c₁.dst]) vs = w₁
    generalize c₂.frame.regs.writeMany (c₁.workerDsts.getD [c₁.dst]) vs = w₂
    intro hw'
    cases hw' with
    | none => trivial
    | some hrr =>
      refine ⟨rfl, rfl, frameRel_iff.mpr ⟨hrr, hpt', hh', hc'⟩, rest⟩

theorem enterCall_congr {R : RegFile → RegFile → Prop} (rel : RegRel R) {s₁ s₂ : State World}
    (point : Point) (args : List FullVal) (mode : CallMode) (h : StateRel R s₁ s₂) :
    StepRel (StateRel R) (enterCall s₁ point args mode) (enterCall s₂ point args mode) := by
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRel_cases h
  unfold enterCall
  refine ⟨rfl, rfl, ⟨rel.refl _, rfl⟩, ?_⟩
  cases mode with
  | tail => exact hst
  | keep dst => exact .cons ⟨⟨hr, rfl⟩, rfl⟩ hst
  | keepMany dsts => exact .cons ⟨⟨hr, rfl⟩, rfl⟩ hst

theorem callLocal_congr {R : RegFile → RegFile → Prop} (rel : RegRel R) (runtime : Runtime World)
    {s₁ s₂ : State World} (pc : Nat) (args : List FullVal) (mode : CallMode)
    (h : StateRel R s₁ s₂) :
    StepRel (StateRel R) (callLocal runtime s₁ pc args mode) (callLocal runtime s₂ pc args mode) := by
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRel_cases h
  unfold callLocal
  exact prepend_congr _ (enterCall_congr rel _ args mode (stateRel_mk hr hst))

theorem invokeExport_congr {R : RegFile → RegFile → Prop} (rel : RegRel R)
    (runtime : Runtime World) (exports : Exports) {s₁ s₂ : State World}
    (modAtom funAtom : Nat) (args : List FullVal) (mode : CallMode) (h : StateRel R s₁ s₂) :
    StepRel (StateRel R) (invokeExport runtime exports s₁ modAtom funAtom args mode)
      (invokeExport runtime exports s₂ modAtom funAtom args mode) := by
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRel_cases h
  unfold invokeExport
  simp only [State.currentModule]
  split
  · exact enterCall_congr rel _ args mode (stateRel_mk hr hst)
  · apply prepend_congr
    split
    · unfold BeamcProofs.Spec.FullMachine.returnCall
      dsimp only
      split
      · exact returnValues_congr rel _ (stateRel_mk hr hst)
      · exact ⟨rfl, stateRel_mk (rel.write _ _ hr) hst⟩
      · exact ⟨rfl, stateRel_mk (rel.write _ _ hr) hst⟩
      · trivial
    · exact raise_congr _ (stateRel_mk hr hst)
  · exact raise_congr _ (stateRel_mk hr hst)

theorem callExt_congr {R : RegFile → RegFile → Prop} (rel : RegRel R) (runtime : Runtime World)
    (exports : Exports) {s₁ s₂ : State World} (modAtom funAtom : Nat) (args : List FullVal)
    (mode : CallMode) (h : StateRel R s₁ s₂) :
    StepRel (StateRel R) (callExt runtime exports s₁ modAtom funAtom args mode)
      (callExt runtime exports s₂ modAtom funAtom args mode) := by
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRel_cases h
  unfold callExt
  exact prepend_congr _ (invokeExport_congr rel runtime exports _ _ args mode (stateRel_mk hr hst))

theorem apply_congr {R : RegFile → RegFile → Prop} (rel : RegRel R) (runtime : Runtime World)
    (exports : Exports) {s₁ s₂ : State World} (modVal funVal : FullVal) (args : List FullVal)
    (mode : CallMode) (h : StateRel R s₁ s₂) :
    StepRel (StateRel R) (apply runtime exports s₁ modVal funVal args mode)
      (apply runtime exports s₂ modVal funVal args mode) := by
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRel_cases h
  unfold apply
  apply prepend_congr
  split
  · exact prepend_congr _ (invokeExport_congr rel runtime exports _ _ args mode (stateRel_mk hr hst))
  · exact raise_congr _ (stateRel_mk hr hst)

theorem callFun_congr {R : RegFile → RegFile → Prop} (rel : RegRel R) (runtime : Runtime World)
    (exports : Exports) (funs : FunEntries) {s₁ s₂ : State World} (funVal : FullVal)
    (args : List FullVal) (mode : CallMode) (h : StateRel R s₁ s₂) :
    StepRel (StateRel R) (callFun runtime exports funs s₁ funVal args mode)
      (callFun runtime exports funs s₂ funVal args mode) := by
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRel_cases h
  unfold callFun
  apply prepend_congr
  split
  · apply prepend_congr
    split
    · split
      · exact raise_congr _ (stateRel_mk hr hst)
      · split
        · split
          · exact enterCall_congr rel _ _ mode (stateRel_mk hr hst)
          · trivial
        · trivial
    · split
      · exact invokeExport_congr rel runtime exports _ _ args mode (stateRel_mk hr hst)
      · exact raise_congr _ (stateRel_mk hr hst)
    · trivial
  · exact raise_congr _ (stateRel_mk hr hst)

theorem waitTimeout_congr {R : RegFile → RegFile → Prop} (runtime : Runtime World)
    {s₁ s₂ : State World} (resume : Nat) (timeout : FullVal) (h : StateRel R s₁ s₂) :
    StepRel (StateRel R) (waitTimeout runtime s₁ resume timeout)
      (waitTimeout runtime s₂ resume timeout) := by
  obtain ⟨pt, r₁, r₂, hs, c, st₁, st₂, pr, rfl, rfl, hr, hst⟩ := stateRel_cases h
  unfold waitTimeout
  dsimp only
  split
  · exact raise_congr _ (stateRel_mk hr hst)
  · split
    · exact jump_congr runtime _ (stateRel_mk hr hst)
    · split
      · exact ⟨rfl, stateRel_mk hr hst⟩
      · split
        · exact prepend_congr _ (jump_congr runtime _ (stateRel_mk hr hst))
        · split
          · exact ⟨rfl, stateRel_mk hr hst⟩
          · trivial
        · exact ⟨rfl, stateRel_mk hr hst⟩

end BeamcProofs.SsaSym
