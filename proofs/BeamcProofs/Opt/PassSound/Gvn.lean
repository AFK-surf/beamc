/-
Global value reuse at a dominated expression. The reference fragment evaluates
two numbered expressions and returns the latter. The optimized fragment keeps
the first definition and substitutes its result in the return.
-/
import BeamcProofs.Spec.MachSpec

namespace BeamcProofs.Opt.PassSound.Gvn

open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (ForwardSim Star ssaLTS)

inductive Expr where
  | small (value : Int)
  | atom (atomId : Nat)
  | nil
  | exactEq (lhs rhs : Ssa.ValId)
  | tupleGet (tuple : Ssa.ValId) (index : Nat)

def Expr.reads : Expr → List Ssa.ValId
  | .small _ | .atom _ | .nil => []
  | .exactEq lhs rhs => [lhs, rhs]
  | .tupleGet tuple _ => [tuple]

def Expr.eval (env : Ssa.Env) : Expr → Option Val
  | .small n => some (.int n)
  | .atom a => some (.atom a)
  | .nil => some .nil
  | .exactEq lhs rhs => do
    let l ← env lhs
    let r ← env rhs
    pure (Val.ofBool (valEqExact l r))
  | .tupleGet tuple index => do
    let .tuple vals ← env tuple | none
    vals[index]?

def Expr.assign (dst : Ssa.ValId) : Expr → Ssa.Instr
  | .small n => .constSmall dst n
  | .atom a => .constAtom dst a
  | .nil => .constNil dst
  | .exactEq lhs rhs => .cmpEq dst lhs rhs
  | .tupleGet tuple index => .tupleGet dst tuple index

theorem Expr.eval_set_other (expr : Expr) (env : Ssa.Env) (dst : Ssa.ValId) (v : Val)
    (hfresh : dst ∉ expr.reads) : expr.eval (Ssa.setV env dst v) = expr.eval env := by
  cases expr with
  | small | atom | nil => rfl
  | exactEq l r =>
    have hl : l ≠ dst := fun h => hfresh (by simp [Expr.reads, h])
    have hr : r ≠ dst := fun h => hfresh (by simp [Expr.reads, h])
    simp [Expr.eval, Ssa.setV, hl, hr]
  | tupleGet t i =>
    have ht : t ≠ dst := fun h => hfresh (by simp [Expr.reads, h])
    simp [Expr.eval, Ssa.setV, ht]

theorem Expr.assign_exec (expr : Expr) (p : Ssa.Program) (s : Ssa.State) (dst : Ssa.ValId)
    {value : Val} (hv : expr.eval s.env = some value) :
    Ssa.stepInstr p s (expr.assign dst) = Ssa.setDst s dst value := by
  cases expr with
  | small n => simpa [Expr.eval, Expr.assign, Ssa.stepInstr] using congrArg (Ssa.setDst s dst) (Option.some.inj hv)
  | atom a => simpa [Expr.eval, Expr.assign, Ssa.stepInstr] using congrArg (Ssa.setDst s dst) (Option.some.inj hv)
  | nil => simpa [Expr.eval, Expr.assign, Ssa.stepInstr] using congrArg (Ssa.setDst s dst) (Option.some.inj hv)
  | exactEq l r =>
    cases hl : s.env l <;> cases hr : s.env r <;> simp [Expr.eval, hl, hr] at hv
    subst value
    simp [Expr.assign, Ssa.stepInstr, hl, hr]
  | tupleGet t index =>
    cases ht : s.env t with
    | none => simp [Expr.eval, ht] at hv
    | some tuple =>
      cases tuple <;> simp [Expr.eval, ht] at hv
      simp [Expr.assign, Ssa.stepInstr, ht, hv]

private def blockProgram (instrs : List Ssa.Instr) (result : Ssa.ValId) : Ssa.Program :=
  ⟨#[⟨#[⟨[], instrs, .ret [result]⟩]⟩], fun _ _ => none⟩

private theorem redundant_steps (expr : Expr) (first duplicate : Ssa.ValId)
    (env : Ssa.Env) (reds : Nat) {value : Val} (hvalue : expr.eval env = some value)
    (hfresh : first ∉ expr.reads) :
    let entry : Ssa.State := ⟨0, 0, 0, env, [], reds⟩
    let after := { entry with env := Ssa.setV env first value, ip := 1 }
    let afterBoth := { after with env := Ssa.setV after.env duplicate value, ip := 2 }
    let p := blockProgram [expr.assign first, expr.assign duplicate] duplicate
    let q := blockProgram [expr.assign first] first
    Ssa.stepSsa p entry = .next none after ∧
    Ssa.stepSsa q entry = .next none after ∧
    Ssa.stepSsa p after = .next none afterBoth ∧
    Ssa.stepSsa q after = .done (.val value) ∧
    Ssa.stepSsa p afterBoth = .done (.val value) := by
  intro entry after afterBoth p q
  have hp₀ : Ssa.stepSsa p entry = .next none after := by
    change Ssa.stepInstr p entry (expr.assign first) = _
    exact expr.assign_exec p entry first hvalue
  have hq₀ : Ssa.stepSsa q entry = .next none after := by
    change Ssa.stepInstr q entry (expr.assign first) = _
    exact expr.assign_exec q entry first hvalue
  have hv : expr.eval after.env = some value :=
    (expr.eval_set_other env first value hfresh).trans hvalue
  have hp₁ : Ssa.stepSsa p after = .next none afterBoth := by
    change Ssa.stepInstr p after (expr.assign duplicate) = _
    exact expr.assign_exec p after duplicate hv
  have hq₁ : Ssa.stepSsa q after = .done (.val value) := by
    change Ssa.stepTerm q after (.ret [first]) = _
    simp [Ssa.stepTerm, Ssa.getVs, after, entry, Ssa.setV]
  have hp₂ : Ssa.stepSsa p afterBoth = .done (.val value) := by
    change Ssa.stepTerm p afterBoth (.ret [duplicate]) = _
    simp [Ssa.stepTerm, Ssa.getVs, afterBoth, after, entry, Ssa.setV]
  exact ⟨hp₀, hq₀, hp₁, hq₁, hp₂⟩

/-- Reuse a dominating definition after showing the equivalent expression reads
unchanged operands. The eliminated write is matched by a silent stutter. -/
theorem redundant_return_sim (expr : Expr) (first duplicate : Ssa.ValId)
    (env : Ssa.Env) (reds : Nat) {value : Val} (hvalue : expr.eval env = some value)
    (hfresh : first ∉ expr.reads) :
    let entry : Ssa.State := ⟨0, 0, 0, env, [], reds⟩
    let p := blockProgram [expr.assign first, expr.assign duplicate] duplicate
    let q := blockProgram [expr.assign first] first
    ∃ rel, ForwardSim (ssaLTS p) (ssaLTS q) rel ∧ rel entry entry := by
  intro entry p q
  let after := { entry with env := Ssa.setV env first value, ip := 1 }
  let afterBoth := { after with env := Ssa.setV after.env duplicate value, ip := 2 }
  obtain ⟨hp₀, hq₀, hp₁, hq₁, hp₂⟩ := redundant_steps expr first duplicate env reds hvalue hfresh
  let rel (s t : Ssa.State) :=
    (s = entry ∧ t = entry) ∨ ((s = after ∨ s = afterBoth) ∧ t = after)
  refine ⟨rel, ⟨?_, ?_⟩, .inl ⟨rfl, rfl⟩⟩
  · rintro s t (⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩) e s' ⟨ev, hs, he⟩
    · rw [hp₀] at hs
      cases hs
      subst e
      exact ⟨after, Star.single ⟨none, hq₀, rfl⟩, .inr ⟨.inl rfl, rfl⟩⟩
    · rw [hp₁] at hs
      cases hs
      subst e
      exact ⟨after, Star.refl _, .inr ⟨.inr rfl, rfl⟩⟩
    · rw [hp₂] at hs
      cases hs
  · rintro s t o (⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩) hfinal
    · change Ssa.stepSsa p entry = .done o at hfinal
      rw [hp₀] at hfinal
      cases hfinal
    · change Ssa.stepSsa p after = .done o at hfinal
      rw [hp₁] at hfinal
      cases hfinal
    · change Ssa.stepSsa p afterBoth = .done o at hfinal
      rw [hp₂] at hfinal
      cases hfinal
      exact ⟨after, Star.refl _, hq₁⟩

end BeamcProofs.Opt.PassSound.Gvn
