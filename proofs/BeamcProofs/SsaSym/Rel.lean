import BeamcProofs.SsaSym.Denote

/-!
# Relations between two runs (groups 3+ and 4)

`StateRel R` relates states that agree on everything except registers, whose relation is
`R` in every frame. Frames and continuations are compared as equality after blanking their
registers, so fields added later (C1a's `callHandler`) are compared too.
-/

namespace BeamcProofs.SsaSym

open Spec FullMachine FullSsa

/-- A relation on register files that a validator may keep between two runs (for
instance, equality on the values that dominate the point). -/
structure RegRel (R : RegFile → RegFile → Prop) : Prop where
  refl : ∀ regs, R regs regs
  /-- Setting one slot to the same contents on both sides (a write, or clearing it, as
  `recvPeek` does on an empty mailbox) keeps the relation. -/
  update : ∀ r₁ r₂ slot (o : Option FullVal), R r₁ r₂ →
    R (fun k => if slot = k then o else r₁ k) (fun k => if slot = k then o else r₂ k)

theorem RegRel.write {R : RegFile → RegFile → Prop} (rel : RegRel R) {r₁ r₂ : RegFile}
    (slot : Nat) (v : FullVal) (h : R r₁ r₂) : R (r₁.write slot v) (r₂.write slot v) :=
  rel.update r₁ r₂ slot (some v) h

def FrameRel (R : RegFile → RegFile → Prop) (a b : Frame) : Prop :=
  R a.regs b.regs ∧ { a with regs := fun _ => none } = { b with regs := fun _ => none }

def ContRel (R : RegFile → RegFile → Prop) (a b : Continuation) : Prop :=
  FrameRel R a.frame b.frame ∧
    { a with frame := { a.frame with regs := fun _ => none } } =
      { b with frame := { b.frame with regs := fun _ => none } }

/-- Two states with the same process, point, handler stacks and call stack shape, whose
registers (in every frame) are related by `R`. -/
def StateRel (R : RegFile → RegFile → Prop) (a b : State World) : Prop :=
  a.process = b.process ∧ FrameRel R a.frame b.frame ∧ List.Forall₂ (ContRel R) a.stack b.stack

/-- Lift a state relation to step results: same constructor, same trace, related states. -/
def StepRel (Q : State World → State World → Prop) :
    TracedStep (State World) → TracedStep (State World) → Prop
  | .next t₁ a, .next t₂ b => t₁ = t₂ ∧ Q a b
  | .done t₁ x, .done t₂ y => t₁ = t₂ ∧ x = y
  | .blocked t₁ a, .blocked t₂ b => t₁ = t₂ ∧ Q a b
  | .stuck, .stuck => True
  | _, _ => False

/-- Registers equal outside `S`. -/
def AgreeOff (S : List Nat) (r₁ r₂ : RegFile) : Prop := ∀ k, k ∉ S → r₁ k = r₂ k

theorem agreeOff_regRel (S : List Nat) : RegRel (AgreeOff S) where
  refl _ _ _ := rfl
  update r₁ r₂ slot o h k hk := by
    dsimp only
    split
    · rfl
    · exact h k hk

theorem stateRel_refl {R : RegFile → RegFile → Prop} (rel : RegRel R) (a : State World) :
    StateRel R a a :=
  ⟨rfl, ⟨rel.refl _, rfl⟩, List.forall₂_same.mpr fun c _ => ⟨⟨rel.refl _, rfl⟩, rfl⟩⟩

theorem stepRel_refl {R : RegFile → RegFile → Prop} (rel : RegRel R)
    (x : TracedStep (State World)) : StepRel (StateRel R) x x := by
  cases x
  · exact ⟨rfl, stateRel_refl rel _⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, stateRel_refl rel _⟩
  · trivial

end BeamcProofs.SsaSym
