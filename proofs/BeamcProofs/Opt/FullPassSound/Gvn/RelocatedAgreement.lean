import BeamcProofs.Opt.FullPassSound.Gvn.RelocatedFrames
import BeamcProofs.Spec.FullSsaStackShape

/-!
# The stack invariant with relocated frames (X1, cross-frame transitions)

On the `programExt` domain an execution of an edited program interleaves activations of the
edited function (each with the pass's own reference history and register mask) and activations
of untouched functions (relocated rows, every register compared). `ExtAgreement` is the
invariant over both kinds, for the active frame and for every saved caller:

* `FrameOk inside point edited mask`: an activation at `point` is either inside the edited
  function with the pass's evidence `edited` for its mask, or outside it with the empty mask;
* `SavedOk`: the same, for each saved caller with its own mask;
* `ExtAgreement layout inside Edited Saved a b`: the active frame and the callers are of these
  kinds and the states agree (`StateAgreement`) under the masks.

`CrossFrame` states the transitions that leave an untouched activation (the obligations this
step needs of the semantics and of the pass): a step that keeps the stack depth keeps the stack
(local rows, same-frame handler landings, tail calls, re-entry); a call saves the untouched
caller; a return or an exception resumes a saved caller, in the caller's function; entering the
edited function, or resuming an edited caller, starts an edited activation; a wait blocks in its
own activation.

`ExtAgreement.relocated_next` / `relocated_blocked`: from an untouched active frame, the
invariant is preserved by every continuing or blocking step, whatever the mask convention of
the row (`StepAgreementAfter`: same, call, tail or pop). The edited side (steps of an edited
activation) is each pass's own replay.
-/

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Spec FullMachine FullSsa
open BeamcProofs.SsaSym (StepAgreementAfter)

variable {World : Type}

/-! ## The invariant -/

/-- One activation: inside the edited function with the pass's evidence for its mask, or
outside with the empty mask. -/
def FrameOk (inside : Point → Prop) (point : Point) (edited : Prop) (mask : Nat → Bool) : Prop :=
  (inside point ∧ edited) ∨ (¬ inside point ∧ mask = keepAll)

/-- Every saved caller is of one of the two kinds, with its own mask. -/
inductive SavedOk (inside : Point → Prop) (Saved : Continuation → (Nat → Bool) → Prop) :
    List (Nat → Bool) → List Continuation → Prop
  | nil : SavedOk inside Saved [] []
  | cons {mask : Nat → Bool} {masks : List (Nat → Bool)} {caller : Continuation}
      {callers : List Continuation} :
      FrameOk inside caller.frame.point (Saved caller mask) mask →
      SavedOk inside Saved masks callers →
      SavedOk inside Saved (mask :: masks) (caller :: callers)

/-- The stack invariant over edited and relocated activations. -/
def ExtAgreement (layout : PcLayout) (inside : Point → Prop)
    (Edited : State World → (Nat → Bool) → Prop) (Saved : Continuation → (Nat → Bool) → Prop)
    (a b : State World) : Prop :=
  ∃ (mask : Nat → Bool) (masks : List (Nat → Bool)),
    FrameOk inside a.frame.point (Edited a mask) mask ∧ SavedOk inside Saved masks a.stack ∧
      StateAgreement layout mask masks a b

/-! ## Cross-frame transitions out of an untouched activation -/

/-- What a step out of an untouched activation needs of the semantics and of the pass. -/
structure CrossFrame (runtime : Runtime World) (source : Program) (inside : Point → Prop)
    (Edited : State World → (Nat → Bool) → Prop) (Saved : Continuation → (Nat → Bool) → Prop) :
    Prop where
  /-- A step that keeps the depth of the stack keeps the stack (local rows, handler landings in
  the same frame, re-entry, tail calls); if it lands in the edited function (a tail call), it
  starts an edited activation. -/
  level : ∀ {s s' : State World} {trace : Trace}, ¬ inside s.frame.point →
    FullSsa.step runtime source s = .next trace s' → s'.stack.length = s.stack.length →
    s'.stack = s.stack ∧ (inside s'.frame.point → ∃ mask, Edited s' mask)
  /-- A kept call saves the untouched caller, in its own function, and enters the callee; a
  callee in the edited function starts an edited activation. -/
  push : ∀ {s s' : State World} {trace : Trace}, ¬ inside s.frame.point →
    FullSsa.step runtime source s = .next trace s' → s'.stack.length = s.stack.length + 1 →
    ∃ caller, s'.stack = caller :: s.stack ∧ ¬ inside caller.frame.point ∧
      (inside s'.frame.point → ∃ mask, Edited s' mask)
  /-- A return, or an exception unwinding past the active frame, resumes a saved caller: the new
  activation is in that caller's function, and an edited caller resumes as an edited activation
  with the mask it was saved with. -/
  pop : ∀ {s s' : State World} {trace : Trace}, ¬ inside s.frame.point →
    FullSsa.step runtime source s = .next trace s' → s'.stack.length < s.stack.length →
    ∃ k caller, s.stack.drop k = caller :: s'.stack ∧
      (inside s'.frame.point ↔ inside caller.frame.point) ∧
      ∀ mask, Saved caller mask → Edited s' mask
  /-- A wait blocks in its own activation. -/
  blocked : ∀ {s s' : State World} {trace : Trace}, ¬ inside s.frame.point →
    FullSsa.step runtime source s = .blocked trace s' →
    ¬ inside s'.frame.point ∧ s'.stack = s.stack

/-! ## The cross-frame transitions from landing points

The stack half of `CrossFrame` is semantics (`Spec.FullSsa.Steps.step_stackShape`); what remains is where
each landing point lies: the next row of a kept call, the entry of a callee, the resume point of a
caller. -/

/-- `CrossFrame` from the landing points alone. -/
structure CrossPoints (runtime : Runtime World) (source : Program) (inside : Point → Prop)
    (Edited : State World → (Nat → Bool) → Prop) (Saved : Continuation → (Nat → Bool) → Prop) :
    Prop where
  /-- Landing at the same depth inside the edited function (a tail call) starts an edited
  activation. -/
  levelEnter : ∀ {s s' : State World} {trace : Trace}, ¬ inside s.frame.point →
    FullSsa.step runtime source s = .next trace s' → s'.stack = s.stack →
    inside s'.frame.point → ∃ mask, Edited s' mask
  /-- The row after a kept call of an untouched activation is outside the edited function (a kept
  call falls through: `HasFallthrough`). -/
  nextRow : ∀ {s s' : State World} {trace : Trace} {caller : Continuation},
    ¬ inside s.frame.point → FullSsa.step runtime source s = .next trace s' →
    s'.stack = caller :: s.stack → ¬ inside ⟨s.currentModule, s.frame.point.pc + 1⟩
  /-- A kept call into the edited function starts an edited activation. -/
  pushEnter : ∀ {s s' : State World} {trace : Trace} {caller : Continuation},
    ¬ inside s.frame.point → FullSsa.step runtime source s = .next trace s' →
    s'.stack = caller :: s.stack → inside s'.frame.point → ∃ mask, Edited s' mask
  /-- A resumed caller continues in its own function; an edited caller resumes as an edited
  activation with the mask it was saved with. -/
  resume : ∀ {s s' : State World} {trace : Trace} {k : Nat} {caller : Continuation},
    ¬ inside s.frame.point → FullSsa.step runtime source s = .next trace s' →
    s.stack.drop k = caller :: s'.stack → Spec.FullSsa.Steps.ResumesAt caller s'.frame.point →
    (inside s'.frame.point ↔ inside caller.frame.point) ∧ ∀ mask, Saved caller mask → Edited s' mask
  /-- A wait blocks in its own activation. -/
  blocked : ∀ {s s' : State World} {trace : Trace}, ¬ inside s.frame.point →
    FullSsa.step runtime source s = .blocked trace s' →
    ¬ inside s'.frame.point ∧ s'.stack = s.stack

private theorem drop_cons_length {stack rest : List Continuation} {k : Nat} {caller : Continuation}
    (dropped : stack.drop k = caller :: rest) : rest.length < stack.length := by
  have := congrArg List.length dropped
  simp only [List.length_drop, List.length_cons] at this
  omega

theorem CrossFrame.ofPoints {runtime : Runtime World} {source : Program} {inside : Point → Prop}
    {Edited : State World → (Nat → Bool) → Prop} {Saved : Continuation → (Nat → Bool) → Prop}
    (points : CrossPoints runtime source inside Edited Saved) :
    CrossFrame runtime source inside Edited Saved where
  level := by
    intro s s' trace outside taken depth
    rcases Spec.FullSsa.Steps.step_stackShape taken with kept | ⟨caller, saved, -⟩ | ⟨k, caller, dropped, -⟩
    · exact ⟨kept, points.levelEnter outside taken kept⟩
    · rw [saved, List.length_cons] at depth
      omega
    · have := drop_cons_length dropped
      omega
  push := by
    intro s s' trace outside taken depth
    rcases Spec.FullSsa.Steps.step_stackShape taken with kept | ⟨caller, saved, point⟩ | ⟨k, caller, dropped, -⟩
    · rw [kept] at depth
      omega
    · refine ⟨caller, saved, ?_, points.pushEnter outside taken saved⟩
      rw [point]
      exact points.nextRow outside taken saved
    · have := drop_cons_length dropped
      omega
  pop := by
    intro s s' trace outside taken shallower
    rcases Spec.FullSsa.Steps.step_stackShape taken with kept | ⟨caller, saved, -⟩ | ⟨k, caller, dropped, resumes⟩
    · rw [kept] at shallower
      omega
    · rw [saved, List.length_cons] at shallower
      omega
    · exact ⟨k, caller, dropped, points.resume outside taken dropped resumes⟩
  blocked := points.blocked

/-! ## Bookkeeping -/

theorem StackAgreement.length_eq {layout : PcLayout} :
    ∀ {masks : List (Nat → Bool)} {xs ys : List Continuation},
      StackAgreement layout masks xs ys → masks.length = xs.length
  | _, _, _, .nil => rfl
  | _, _, _, .cons _ rest => by simp only [List.length_cons, rest.length_eq]

theorem SavedOk.drop {inside : Point → Prop} {Saved : Continuation → (Nat → Bool) → Prop} :
    ∀ (k : Nat) {masks : List (Nat → Bool)} {callers : List Continuation},
      SavedOk inside Saved masks callers → SavedOk inside Saved (masks.drop k) (callers.drop k)
  | 0, _, _, saved => saved
  | _ + 1, _, _, .nil => .nil
  | k + 1, _, _, .cons _ rest => by simpa only [List.drop_succ_cons] using SavedOk.drop k rest

/-- The empty mask is the strongest: an agreement under it holds under any mask. -/
theorem StateAgreement.weaken {layout : PcLayout} {masks : List (Nat → Bool)} {a b : State World}
    (same : StateAgreement layout keepAll masks a b) (mask : Nat → Bool) :
    StateAgreement layout mask masks a b :=
  ⟨⟨same.frame.control, fun slot _ => same.frame.registers slot rfl⟩, same.callers, same.process⟩

private theorem next_inv {layout : PcLayout} {mask : Nat → Bool} {masks : List (Nat → Bool)}
    {trace : Trace} {s' : State World} {y : TracedStep (State World)}
    (h : StepAgreement layout mask masks (.next trace s') y) :
    ∃ t', y = .next trace t' ∧ StateAgreement layout mask masks s' t' := by
  cases h with
  | next agree => exact ⟨_, rfl, agree⟩

private theorem blocked_inv {layout : PcLayout} {mask : Nat → Bool} {masks : List (Nat → Bool)}
    {trace : Trace} {s' : State World} {y : TracedStep (State World)}
    (h : StepAgreement layout mask masks (.blocked trace s') y) :
    ∃ t', y = .blocked trace t' ∧ StateAgreement layout mask masks s' t' := by
  cases h with
  | blocked agree => exact ⟨_, rfl, agree⟩

/-- Landing at the same depth (local row, same-frame handler, tail call) under the empty mask. -/
private theorem level_ok {runtime : Runtime World} {source : Program} {inside : Point → Prop}
    {Edited : State World → (Nat → Bool) → Prop} {Saved : Continuation → (Nat → Bool) → Prop}
    {layout : PcLayout} (cross : CrossFrame runtime source inside Edited Saved)
    {masks : List (Nat → Bool)} {s t s' t' : State World} {trace : Trace}
    (outside : ¬ inside s.frame.point) (saved : SavedOk inside Saved masks s.stack)
    (same : StateAgreement layout keepAll masks s t) (taken : FullSsa.step runtime source s = .next trace s')
    (agree : StateAgreement layout keepAll masks s' t') :
    ExtAgreement layout inside Edited Saved s' t' := by
  have depth : s'.stack.length = s.stack.length := by
    rw [← agree.callers.length_eq, ← same.callers.length_eq]
  obtain ⟨stack, enter⟩ := cross.level outside taken depth
  rw [← stack] at saved
  by_cases here : inside s'.frame.point
  · obtain ⟨mask, edited⟩ := enter here
    exact ⟨mask, masks, .inl ⟨here, edited⟩, saved, agree.weaken mask⟩
  · exact ⟨keepAll, masks, .inr ⟨here, rfl⟩, saved, agree⟩

/-! ## Preservation from an untouched active frame -/

/-- **X1, a continuing step from an untouched activation preserves the invariant**, for every
mask convention of the row: the same activation or a tail call (`same`, `tail`), a kept call
(`call`: the caller is saved outside with the empty mask), a return or an exception to the
`k`-th saved caller (`pop`: that caller's mask, edited or empty). -/
theorem ExtAgreement.relocated_next {layout : PcLayout} {source target : Program}
    {inside : Point → Prop} {Edited : State World → (Nat → Bool) → Prop}
    {Saved : Continuation → (Nat → Bool) → Prop} {runtime : Runtime World}
    (relocated : RelocatedOutside layout source target inside)
    (cross : CrossFrame runtime source inside Edited Saved)
    {masks : List (Nat → Bool)} {s t : State World} (outside : ¬ inside s.frame.point)
    (saved : SavedOk inside Saved masks s.stack) (same : StateAgreement layout keepAll masks s t)
    {b : Block} (read : (source.blocks s.currentModule)[s.frame.point.pc]? = some b)
    {trace : Trace} {s' : State World} (taken : FullSsa.step runtime source s = .next trace s') :
    ∃ t', FullSsa.step runtime target t = .next trace t' ∧
      ExtAgreement layout inside Edited Saved s' t' := by
  have after := relocated.step runtime same outside read
  rw [taken] at after
  have sourceDepth := same.callers.length_eq
  cases after with
  | same h =>
    obtain ⟨t', hy, agree⟩ := next_inv h
    exact ⟨t', hy, level_ok cross outside saved same taken agree⟩
  | tail h =>
    obtain ⟨t', hy, agree⟩ := next_inv (h keepAll)
    exact ⟨t', hy, level_ok cross outside saved same taken agree⟩
  | call h =>
    obtain ⟨t', hy, agree⟩ := next_inv (h keepAll)
    refine ⟨t', hy, ?_⟩
    have depth : s'.stack.length = s.stack.length + 1 := by
      rw [← agree.callers.length_eq, ← sourceDepth, List.length_cons]
    obtain ⟨caller, stack, callerOutside, enter⟩ := cross.push outside taken depth
    have savedNext : SavedOk inside Saved (keepAll :: masks) s'.stack := by
      rw [stack]
      exact .cons (.inr ⟨callerOutside, rfl⟩) saved
    by_cases here : inside s'.frame.point
    · obtain ⟨mask, edited⟩ := enter here
      exact ⟨mask, keepAll :: masks, .inl ⟨here, edited⟩, savedNext, agree.weaken mask⟩
    · exact ⟨keepAll, keepAll :: masks, .inr ⟨here, rfl⟩, savedNext, agree⟩
  | pop k drop h =>
    rename_i mask rest
    obtain ⟨t', hy, agree⟩ := next_inv h
    refine ⟨t', hy, ?_⟩
    have restDepth := agree.callers.length_eq
    have dropLength := congrArg List.length drop
    simp only [List.length_drop, List.length_cons] at dropLength
    have shallower : s'.stack.length < s.stack.length := by omega
    obtain ⟨k', caller, stack, iff, resume⟩ := cross.pop outside taken shallower
    have stackLength := congrArg List.length stack
    simp only [List.length_drop, List.length_cons] at stackLength
    have sameK : k' = k := by omega
    subst sameK
    have dropped := saved.drop k'
    rw [drop, stack] at dropped
    cases dropped with
    | cons head tail =>
      rcases head with ⟨callerInside, savedCaller⟩ | ⟨callerOutside, empty⟩
      · exact ⟨mask, rest, .inl ⟨iff.mpr callerInside, resume mask savedCaller⟩, tail, agree⟩
      · exact ⟨mask, rest, .inr ⟨fun here => callerOutside (iff.mp here), empty⟩, tail, agree⟩

/-- **X1, a wait in an untouched activation blocks in agreement**, with the invariant kept. -/
theorem ExtAgreement.relocated_blocked {layout : PcLayout} {source target : Program}
    {inside : Point → Prop} {Edited : State World → (Nat → Bool) → Prop}
    {Saved : Continuation → (Nat → Bool) → Prop} {runtime : Runtime World}
    (relocated : RelocatedOutside layout source target inside)
    (cross : CrossFrame runtime source inside Edited Saved)
    {masks : List (Nat → Bool)} {s t : State World} (outside : ¬ inside s.frame.point)
    (saved : SavedOk inside Saved masks s.stack) (same : StateAgreement layout keepAll masks s t)
    {b : Block} (read : (source.blocks s.currentModule)[s.frame.point.pc]? = some b)
    {trace : Trace} {s' : State World} (taken : FullSsa.step runtime source s = .blocked trace s') :
    ∃ t', FullSsa.step runtime target t = .blocked trace t' ∧
      ExtAgreement layout inside Edited Saved s' t' := by
  have after := relocated.step runtime same outside read
  rw [taken] at after
  obtain ⟨stays, stack⟩ := cross.blocked outside taken
  have sourceDepth := same.callers.length_eq
  have keep {masks' : List (Nat → Bool)} {t' : State World}
      (agree : StateAgreement layout keepAll masks' s' t') (equal : masks' = masks) :
      ExtAgreement layout inside Edited Saved s' t' := by
    subst equal
    exact ⟨keepAll, masks', .inr ⟨stays, rfl⟩, stack ▸ saved, agree⟩
  cases after with
  | same h =>
    obtain ⟨t', hy, agree⟩ := blocked_inv h
    exact ⟨t', hy, keep agree rfl⟩
  | tail h =>
    obtain ⟨t', hy, agree⟩ := blocked_inv (h keepAll)
    exact ⟨t', hy, keep agree rfl⟩
  | call h =>
    obtain ⟨t', -, agree⟩ := blocked_inv (h keepAll)
    have depth := agree.callers.length_eq
    rw [stack, List.length_cons] at depth
    omega
  | pop k drop h =>
    obtain ⟨t', -, agree⟩ := blocked_inv h
    have restDepth := agree.callers.length_eq
    have dropLength := congrArg List.length drop
    simp only [List.length_drop, List.length_cons] at dropLength
    rw [stack] at restDepth
    omega

end BeamcProofs.Opt.FullPassSound.Gvn
