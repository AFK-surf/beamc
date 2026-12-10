import BeamcProofs.SsaSym.Pure
import BeamcProofs.SsaSym.Rel

/-!
# Two adjacent floating rows commute (Front K, v0 multiset check)
-/

namespace BeamcProofs.SsaSym

open Spec FullMachine FullSsa

/-- Raising from two states that differ only in registers (related by `R`) and in the
program counter. -/
theorem raise_rel {R : RegFile → RegFile → Prop} (rel : RegRel R) {s₁ s₂ : State World}
    (e : Exception) (hp : s₁.process = s₂.process) (hstack : s₁.stack = s₂.stack)
    (hh : s₁.frame.handlers = s₂.frame.handlers) (hc : s₁.frame.caught = s₂.frame.caught)
    (hm : s₁.frame.point.modAtom = s₂.frame.point.modAtom)
    (hr : R s₁.frame.regs s₂.frame.regs) :
    StepRel (StateRel R) (s₁.raise e) (s₂.raise e) := by
  rcases s₁ with ⟨⟨⟨m₁, pc₁⟩, r₁, h₁, c₁⟩, st₁, pr₁⟩
  rcases s₂ with ⟨⟨⟨m₂, pc₂⟩, r₂, h₂, c₂⟩, st₂, pr₂⟩
  simp only at hp hstack hh hc hm hr
  subst hp hstack hh hc hm
  unfold State.raise
  dsimp only
  rw [unwind.eq_def, unwind.eq_def]
  dsimp only
  cases h₁ with
  | cons hd tl =>
    exact ⟨rfl, rfl, ⟨hr, rfl⟩, List.forall₂_same.mpr fun c _ => ⟨⟨rel.refl _, rfl⟩, rfl⟩⟩
  | nil => exact stepRel_refl rel _

/-- Jumping from two such states, when the backward-jump test agrees. -/
theorem jump_rel {R : RegFile → RegFile → Prop} (rel : RegRel R) (runtime : Runtime World)
    {s₁ s₂ : State World} (t : Nat) (hp : s₁.process = s₂.process)
    (hstack : s₁.stack = s₂.stack)
    (hh : s₁.frame.handlers = s₂.frame.handlers) (hc : s₁.frame.caught = s₂.frame.caught)
    (hm : s₁.frame.point.modAtom = s₂.frame.point.modAtom)
    (hr : R s₁.frame.regs s₂.frame.regs)
    (hpc : t ≤ s₁.frame.point.pc ↔ t ≤ s₂.frame.point.pc) :
    StepRel (StateRel R) (jump runtime s₁ t) (jump runtime s₂ t) := by
  rcases s₁ with ⟨⟨⟨m₁, pc₁⟩, r₁, h₁, c₁⟩, st₁, pr₁⟩
  rcases s₂ with ⟨⟨⟨m₂, pc₂⟩, r₂, h₂, c₂⟩, st₂, pr₂⟩
  simp only at hp hstack hh hc hm hr hpc
  subst hp hstack hh hc hm
  unfold jump
  dsimp only
  by_cases ht : t ≤ pc₁
  · rw [if_pos ht, if_pos (hpc.mp ht)]
    exact ⟨rfl, rfl, ⟨hr, rfl⟩, List.forall₂_same.mpr fun c _ => ⟨⟨rel.refl _, rfl⟩, rfl⟩⟩
  · rw [if_neg ht, if_neg (fun h => ht (hpc.mpr h))]
    exact ⟨rfl, rfl, ⟨hr, rfl⟩, List.forall₂_same.mpr fun c _ => ⟨⟨rel.refl _, rfl⟩, rfl⟩⟩

theorem contRel_swap {R : RegFile → RegFile → Prop} (symm : ∀ a b, R a b → R b a) :
    ∀ {l₁ l₂ : List Continuation}, List.Forall₂ (ContRel R) l₁ l₂ →
      List.Forall₂ (ContRel R) l₂ l₁
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons ⟨⟨hr', hf'⟩, hc⟩ rest =>
    .cons ⟨⟨symm _ _ hr', hf'.symm⟩, hc.symm⟩ (contRel_swap symm rest)

theorem stepRel_symm {R : RegFile → RegFile → Prop} (symm : ∀ a b, R a b → R b a)
    {x y : TracedStep (State World)} (h : StepRel (StateRel R) x y) :
    StepRel (StateRel R) y x := by
  have stateSymm : ∀ a b : State World, StateRel R a b → StateRel R b a := by
    intro a b ⟨hp, ⟨hr, hf⟩, hs⟩
    refine ⟨hp.symm, ⟨symm _ _ hr, hf.symm⟩, ?_⟩
    exact contRel_swap symm hs
  cases x <;> cases y <;> simp only [StepRel] at h ⊢
  all_goals first
    | exact ⟨h.1.symm, stateSymm _ _ h.2⟩
    | exact ⟨h.1.symm, h.2.symm⟩
    | trivial
    | exact h

/-- Register slots an operand list reads. -/
def readSlots (args : List Operand) : List Nat :=
  args.flatMap fun
    | .param (k + 1) => [k]
    | _ => []

/-- The row reads its operands and either succeeds with one value or fails. (Source safety
supplies this; without it one order could be stuck while the other leaves through the
exit.) -/
def Settled (regs : RegFile) (body : PrimBlock) : Prop :=
  ∃ args, body.args.mapM (Operand.read regs) = some args ∧
    ((∃ v, pureEval body.op args = .values [v]) ∨ ∃ e, pureEval body.op args = .failed e)

theorem settled_move (regs : RegFile) (v : FullVal) (d : Nat) (fb : Option Nat) :
    Settled regs ⟨.move, [.constant v], [d], fb⟩ :=
  ⟨[v], rfl, Or.inl ⟨v, rfl⟩⟩

/-- A checked I64 operation on two `.i64` operands either succeeds with one value or fails. -/
theorem settled_checked {regs : RegFile} (op : I64Op) {l r : Nat} {a b : Int64}
    (hl : regs l = some (.i64 a)) (hr : regs r = some (.i64 b)) (d : Nat) (fb : Option Nat) :
    Settled regs ⟨.checkedI64 op, [.param (l + 1), .param (r + 1)], [d], fb⟩ := by
  refine ⟨[.i64 a, .i64 b], by simp [Operand.read, hl, hr], ?_⟩
  simp only [pureEval]
  split
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

/-- The value a row produces, when it succeeds. -/
def succeeds (regs : RegFile) (body : PrimBlock) : Option FullVal :=
  (body.args.mapM (Operand.read regs)).bind fun args =>
    match pureEval body.op args with
    | .values [v] => some v
    | _ => none

/-- Run two rows at consecutive program points; the second only if the first succeeded. -/
def pairStep (runtime : Runtime World) (s : State World) (b₁ b₂ : PrimBlock) :
    TracedStep (State World) :=
  match succeeds s.frame.regs b₁ with
  | some _ =>
    match execPrim runtime s b₁ with
    | .next tr s' => (execPrim runtime s' b₂).prepend tr
    | other => other
  | none => execPrim runtime s b₁

theorem reads_write {regs : RegFile} {d : Nat} {v : FullVal} :
    ∀ {args : List Operand}, d ∉ readSlots args →
      args.mapM (Operand.read (regs.write d v)) = args.mapM (Operand.read regs)
  | [], _ => rfl
  | o :: rest, h => by
    have hrest : d ∉ readSlots rest := fun m => h (by
      simp only [readSlots, List.flatMap_cons, List.mem_append] at m ⊢
      exact Or.inr m)
    simp only [List.mapM_cons, reads_write hrest]
    cases o with
    | constant _ => rfl
    | param n =>
      cases n with
      | zero => rfl
      | succ k =>
        have hk : d ≠ k := fun e => h (by simp [readSlots, e])
        simp [Operand.read, RegFile.write, hk]

theorem write_comm {r : RegFile} {d₁ d₂ : Nat} {v₁ v₂ : FullVal} (h : d₁ ≠ d₂) :
    (r.write d₁ v₁).write d₂ v₂ = (r.write d₂ v₂).write d₁ v₁ := by
  funext k
  simp only [RegFile.write]
  by_cases h1 : d₁ = k <;> by_cases h2 : d₂ = k
  · exact absurd (h1.trans h2.symm) h
  all_goals simp [h1, h2]

theorem prepend_nil (x : TracedStep (State World)) : x.prepend [] = x := by
  cases x <;> rfl

theorem execPrim_success (runtime : Runtime World) (s : State World) (body : PrimBlock)
    (pure : body.op.valueNumberable = true) {d : Nat} (single : body.replacements = [d])
    {args : List FullVal} {v : FullVal}
    (reads : body.args.mapM (Operand.read s.frame.regs) = some args)
    (ok : pureEval body.op args = .values [v]) :
    execPrim runtime s body = .next [] (s.advance.withRegs (s.frame.regs.write d v)) := by
  rw [execPrim_pure runtime s body pure single, reads]
  dsimp only
  rw [ok]

/-- The failure transition of a row with fail block `fb`. -/
def failTrans (runtime : Runtime World) (s : State World) (fb : Option Nat) (e : Exception) :
    TracedStep (State World) :=
  match fb with
  | some target => jump runtime s target
  | none => s.raise e

theorem execPrim_failure (runtime : Runtime World) (s : State World) (body : PrimBlock)
    (pure : body.op.valueNumberable = true) {d : Nat} (single : body.replacements = [d])
    {args : List FullVal} {e : Exception}
    (reads : body.args.mapM (Operand.read s.frame.regs) = some args)
    (bad : pureEval body.op args = .failed e) :
    execPrim runtime s body = failTrans runtime s body.failBlock e := by
  rw [execPrim_pure runtime s body pure single, reads]
  dsimp only
  rw [bad]
  unfold failTrans
  cases body.failBlock <;> rfl

/-- The failure transitions of two states that differ only in one written register and in
the program counter are related. -/
theorem fail_rel (runtime : Runtime World) (s : State World) (fb : Option Nat) (e : Exception)
    {S : List Nat} {d : Nat} (v : FullVal) (hd : d ∈ S)
    (apart : ∀ t, fb = some t → (t ≤ s.frame.point.pc ↔ t ≤ s.frame.point.pc + 1)) :
    StepRel (StateRel (AgreeOff S)) (failTrans runtime s fb e)
      (failTrans runtime (s.advance.withRegs (s.frame.regs.write d v)) fb e) := by
  have hr : AgreeOff S s.frame.regs (s.frame.regs.write d v) := by
    intro k hk
    simp only [RegFile.write]
    split
    · rename_i h
      subst h
      exact absurd hd hk
    · rfl
  unfold failTrans
  cases fb with
  | none => exact raise_rel (agreeOff_regRel S) e rfl rfl rfl rfl rfl hr
  | some t => exact jump_rel (agreeOff_regRel S) runtime t rfl rfl rfl rfl rfl hr (apart t rfl)

/-- **Commutation of two adjacent floating rows** (Front K, v0). Neither row reads the
other's destination, the destinations differ, neither row's exit is the second row's pc,
both rows are settled, and when *both* fail they leave through the same exit with the same
exception (`failsOp_exception`). A row that never fails, such as a comparison, a tuple read
or a cons projection whose `failBlock` is `none`, may sit next to a checked operation with
an overflow exit. Then both orders reach related results: equal traces, process, handlers
and stacks, and registers equal except possibly on the two destinations. When both rows
succeed, the results are equal.

What callers must supply (review of #965, P2):
* When one row succeeds and the other fails, the result is only `AgreeOff [d₁, d₂]`. The
  extra written destination must be dead at the exit block and at every handler the
  exception can reach. The Rust validators check this: Route B's block-entry contract
  scopes equality to the values that dominate the exit, and V2 validates in lockstep.
* `Settled` is a semantic premise; the validators cannot check it directly. For the rows
  Route B v0 floats (constants and I64 `Add`/`Sub`/`Mul`), `settled_move` and
  `settled_checked` derive it from the operand registers holding `.i64` values. That typing
  invariant of the registers is owed separately. -/
theorem pure_rows_commute (runtime : Runtime World) (s : State World) (b₁ b₂ : PrimBlock)
    {d₁ d₂ : Nat}
    (pure₁ : b₁.op.valueNumberable = true) (pure₂ : b₂.op.valueNumberable = true)
    (out₁ : b₁.replacements = [d₁]) (out₂ : b₂.replacements = [d₂]) (distinct : d₁ ≠ d₂)
    (indep₁ : d₁ ∉ readSlots b₂.args) (indep₂ : d₂ ∉ readSlots b₁.args)
    (settled₁ : Settled s.frame.regs b₁) (settled₂ : Settled s.frame.regs b₂)
    (exitApart₁ : ∀ t, b₁.failBlock = some t →
      (t ≤ s.frame.point.pc ↔ t ≤ s.frame.point.pc + 1))
    (exitApart₂ : ∀ t, b₂.failBlock = some t →
      (t ≤ s.frame.point.pc ↔ t ≤ s.frame.point.pc + 1))
    (bothFail : ∀ a₁ a₂ e₁ e₂, pureEval b₁.op a₁ = .failed e₁ →
      pureEval b₂.op a₂ = .failed e₂ → b₁.failBlock = b₂.failBlock ∧ e₁ = e₂) :
    StepRel (StateRel (AgreeOff [d₁, d₂])) (pairStep runtime s b₁ b₂)
        (pairStep runtime s b₂ b₁) ∧
      ((succeeds s.frame.regs b₁).isSome → (succeeds s.frame.regs b₂).isSome →
        pairStep runtime s b₁ b₂ = pairStep runtime s b₂ b₁) := by
  obtain ⟨a₁, r₁, o₁⟩ := settled₁
  obtain ⟨a₂, r₂, o₂⟩ := settled₂
  have symm : ∀ x y, AgreeOff [d₁, d₂] x y → AgreeOff [d₁, d₂] y x :=
    fun x y h k hk => (h k hk).symm
  rcases o₁ with ⟨v₁, hv₁⟩ | ⟨e₁, he₁⟩ <;> rcases o₂ with ⟨v₂, hv₂⟩ | ⟨e₂, he₂⟩
  · -- both succeed
    have s₁ : succeeds s.frame.regs b₁ = some v₁ := by simp [succeeds, r₁, hv₁]
    have s₂ : succeeds s.frame.regs b₂ = some v₂ := by simp [succeeds, r₂, hv₂]
    have r₂' : b₂.args.mapM (Operand.read (s.advance.withRegs
        (s.frame.regs.write d₁ v₁)).frame.regs) = some a₂ := by
      show b₂.args.mapM (Operand.read (s.frame.regs.write d₁ v₁)) = some a₂
      rw [reads_write indep₁, r₂]
    have r₁' : b₁.args.mapM (Operand.read (s.advance.withRegs
        (s.frame.regs.write d₂ v₂)).frame.regs) = some a₁ := by
      show b₁.args.mapM (Operand.read (s.frame.regs.write d₂ v₂)) = some a₁
      rw [reads_write indep₂, r₁]
    have eq : pairStep runtime s b₁ b₂ = pairStep runtime s b₂ b₁ := by
      unfold pairStep
      rw [s₁, s₂]
      dsimp only
      rw [execPrim_success runtime s b₁ pure₁ out₁ r₁ hv₁,
        execPrim_success runtime s b₂ pure₂ out₂ r₂ hv₂]
      dsimp only
      rw [execPrim_success runtime _ b₂ pure₂ out₂ r₂' hv₂,
        execPrim_success runtime _ b₁ pure₁ out₁ r₁' hv₁]
      simp only [TracedStep.prepend, List.nil_append]
      show TracedStep.next [] (s.advance.advance.withRegs ((s.frame.regs.write d₁ v₁).write d₂ v₂)) =
        TracedStep.next [] (s.advance.advance.withRegs ((s.frame.regs.write d₂ v₂).write d₁ v₁))
      rw [write_comm distinct]
    refine ⟨?_, fun _ _ => eq⟩
    rw [eq]
    exact stepRel_refl (agreeOff_regRel _) _
  · -- the first succeeds, the second fails
    have s₁ : succeeds s.frame.regs b₁ = some v₁ := by simp [succeeds, r₁, hv₁]
    have s₂ : succeeds s.frame.regs b₂ = none := by simp [succeeds, r₂, he₂]
    have r₂' : b₂.args.mapM (Operand.read (s.advance.withRegs
        (s.frame.regs.write d₁ v₁)).frame.regs) = some a₂ := by
      show b₂.args.mapM (Operand.read (s.frame.regs.write d₁ v₁)) = some a₂
      rw [reads_write indep₁, r₂]
    refine ⟨?_, fun _ h => absurd h (by simp [s₂])⟩
    unfold pairStep
    rw [s₁, s₂]
    dsimp only
    rw [execPrim_success runtime s b₁ pure₁ out₁ r₁ hv₁]
    dsimp only
    rw [prepend_nil, execPrim_failure runtime _ b₂ pure₂ out₂ r₂' he₂,
      execPrim_failure runtime s b₂ pure₂ out₂ r₂ he₂]
    exact stepRel_symm symm
      (fail_rel (S := [d₁, d₂]) (d := d₁) runtime s _ e₂ v₁ (by simp) exitApart₂)
  · -- the first fails, the second succeeds
    have s₁ : succeeds s.frame.regs b₁ = none := by simp [succeeds, r₁, he₁]
    have s₂ : succeeds s.frame.regs b₂ = some v₂ := by simp [succeeds, r₂, hv₂]
    have r₁' : b₁.args.mapM (Operand.read (s.advance.withRegs
        (s.frame.regs.write d₂ v₂)).frame.regs) = some a₁ := by
      show b₁.args.mapM (Operand.read (s.frame.regs.write d₂ v₂)) = some a₁
      rw [reads_write indep₂, r₁]
    refine ⟨?_, fun h _ => absurd h (by simp [s₁])⟩
    unfold pairStep
    rw [s₁, s₂]
    dsimp only
    rw [execPrim_success runtime s b₂ pure₂ out₂ r₂ hv₂]
    dsimp only
    rw [prepend_nil, execPrim_failure runtime _ b₁ pure₁ out₁ r₁' he₁,
      execPrim_failure runtime s b₁ pure₁ out₁ r₁ he₁]
    exact fail_rel (S := [d₁, d₂]) (d := d₂) runtime s _ e₁ v₂ (by simp) exitApart₁
  · -- both fail: the same exception through the same exit
    have s₁ : succeeds s.frame.regs b₁ = none := by simp [succeeds, r₁, he₁]
    have s₂ : succeeds s.frame.regs b₂ = none := by simp [succeeds, r₂, he₂]
    refine ⟨?_, fun h _ => absurd h (by simp [s₁])⟩
    unfold pairStep
    rw [s₁, s₂]
    dsimp only
    obtain ⟨hfb, he⟩ := bothFail a₁ a₂ e₁ e₂ he₁ he₂
    rw [execPrim_failure runtime s b₁ pure₁ out₁ r₁ he₁,
      execPrim_failure runtime s b₂ pure₂ out₂ r₂ he₂, hfb, he]
    exact stepRel_refl (agreeOff_regRel _) _

end BeamcProofs.SsaSym
