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
  ⟨rfl, ⟨rel.refl _, rfl⟩, List.forall₂_same.mpr fun _ _ => ⟨⟨rel.refl _, rfl⟩, rfl⟩⟩

theorem stepRel_refl {R : RegFile → RegFile → Prop} (rel : RegRel R)
    (x : TracedStep (State World)) : StepRel (StateRel R) x x := by
  cases x
  · exact ⟨rfl, stateRel_refl rel _⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, stateRel_refl rel _⟩
  · trivial

/-! ## Per-frame relations

Route B relates the active frame and each saved caller by its own register relation (a
per-function mask). `StackRel Rs` relates the `i`-th saved callers by `Rs[i]`; each of them is
closed under equal writes, since a return writes into that frame. -/

inductive StackRel :
    List (RegFile → RegFile → Prop) → List Continuation → List Continuation → Prop
  | nil : StackRel [] [] []
  | cons {R : RegFile → RegFile → Prop} {Rs : List (RegFile → RegFile → Prop)}
      {a b : Continuation} {xs ys : List Continuation} :
      RegRel R → ContRel R a b → StackRel Rs xs ys → StackRel (R :: Rs) (a :: xs) (b :: ys)

/-- Same process, point, handler stacks and continuation shapes; the active frame's registers
related by `R`, the saved callers' by `Rs`. -/
def StateRelS (R : RegFile → RegFile → Prop) (Rs : List (RegFile → RegFile → Prop))
    (a b : State World) : Prop :=
  a.process = b.process ∧ FrameRel R a.frame b.frame ∧ StackRel Rs a.stack b.stack

/-- How the relations move with one row: the stack is unchanged (`same`), a caller is pushed
and the callee starts with any relation (`call`), the frame is replaced by a callee (`tail`), or
the run continues in the `k`-th saved caller, the ones before it dropped (`pop`: a return or
an exception unwinding to that caller). -/
inductive After (R : RegFile → RegFile → Prop) (Rs : List (RegFile → RegFile → Prop))
    (x y : TracedStep (State World)) : Prop
  | same : StepRel (StateRelS R Rs) x y → After R Rs x y
  | call : (∀ R', RegRel R' → StepRel (StateRelS R' (R :: Rs)) x y) → After R Rs x y
  | tail : (∀ R', RegRel R' → StepRel (StateRelS R' Rs) x y) → After R Rs x y
  | pop (k : Nat) {R' : RegFile → RegFile → Prop} {rest : List (RegFile → RegFile → Prop)} :
      Rs.drop k = R' :: rest → StepRel (StateRelS R' rest) x y → After R Rs x y

theorem StepRel.mono {Q Q' : State World → State World → Prop} (hq : ∀ a b, Q a b → Q' a b) :
    ∀ {x y : TracedStep (State World)}, StepRel Q x y → StepRel Q' x y
  | .next _ _, .next _ _, h => ⟨h.1, hq _ _ h.2⟩
  | .done _ _, .done _ _, h => h
  | .blocked _ _, .blocked _ _, h => ⟨h.1, hq _ _ h.2⟩
  | .stuck, .stuck, h => h
  | .next _ _, .done _ _, h | .next _ _, .blocked _ _, h | .next _ _, .stuck, h
  | .done _ _, .next _ _, h | .done _ _, .blocked _ _, h | .done _ _, .stuck, h
  | .blocked _ _, .next _ _, h | .blocked _ _, .done _ _, h | .blocked _ _, .stuck, h
  | .stuck, .next _ _, h | .stuck, .done _ _, h | .stuck, .blocked _ _, h => h.elim

theorem stackRel_of_forall₂ {R : RegFile → RegFile → Prop} (rel : RegRel R) :
    ∀ {xs ys : List Continuation}, List.Forall₂ (ContRel R) xs ys →
      StackRel (List.replicate xs.length R) xs ys
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h rest => .cons rel h (stackRel_of_forall₂ rel rest)

theorem forall₂_of_stackRel {R : RegFile → RegFile → Prop} :
    ∀ {Rs : List (RegFile → RegFile → Prop)} {xs ys : List Continuation}, StackRel Rs xs ys →
      (∀ Q ∈ Rs, Q = R) → List.Forall₂ (ContRel R) xs ys
  | [], [], [], .nil, _ => .nil
  | _ :: _, _ :: _, _ :: _, .cons _ h rest, all => by
    have head := all _ List.mem_cons_self
    subst head
    exact .cons h (forall₂_of_stackRel rest fun Q m => all Q (List.mem_cons_of_mem _ m))

theorem stateRelS_of_stateRel {R : RegFile → RegFile → Prop} (rel : RegRel R)
    {a b : State World} (h : StateRel R a b) :
    StateRelS R (List.replicate a.stack.length R) a b :=
  ⟨h.1, h.2.1, stackRel_of_forall₂ rel h.2.2⟩

theorem stateRel_of_stateRelS {R : RegFile → RegFile → Prop}
    {Rs : List (RegFile → RegFile → Prop)} (all : ∀ Q ∈ Rs, Q = R) {a b : State World}
    (h : StateRelS R Rs a b) : StateRel R a b :=
  ⟨h.1, h.2.1, forall₂_of_stackRel h.2.2 all⟩

/-- With the same relation in every frame, every case of `After` is `StepRel (StateRel R)`. -/
theorem After.uniform {R : RegFile → RegFile → Prop} (rel : RegRel R) {n : Nat}
    {x y : TracedStep (State World)} (h : After R (List.replicate n R) x y) :
    StepRel (StateRel R) x y := by
  have rep : ∀ Q ∈ List.replicate n R, Q = R := fun Q m => List.eq_of_mem_replicate m
  cases h with
  | same h => exact h.mono fun _ _ => stateRel_of_stateRelS rep
  | call h =>
    exact (h R rel).mono fun _ _ => stateRel_of_stateRelS fun Q m => by
      rcases List.mem_cons.mp m with m | m
      · exact m
      · exact rep Q m
  | tail h => exact (h R rel).mono fun _ _ => stateRel_of_stateRelS rep
  | pop k drop h =>
    have sub : ∀ Q ∈ _ :: _, Q ∈ List.replicate n R := fun Q m =>
      List.mem_of_mem_drop (drop ▸ m)
    have head := rep _ (sub _ List.mem_cons_self)
    subst head
    exact h.mono fun _ _ => stateRel_of_stateRelS fun Q m =>
      rep Q (sub Q (List.mem_cons_of_mem _ m))

end BeamcProofs.SsaSym
