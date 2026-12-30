/-
A reference CoreSSA loop hoist. The loop header has one preheader and one back
edge. The proven nonthrowing expression reads loop-invariant values, so moving
it to the preheader leaves the reduction check on the back-edge cycle.
-/
import BeamcProofs.Opt.PassSound.Gvn

namespace BeamcProofs.Opt.PassSound.Licm

open BeamcProofs.Spec
open BeamcProofs.Opt.PassSound.Gvn (Expr)

private def jumpToHeader : Ssa.Term := .jump 1 []

private def loopProgram (before body : List Ssa.Instr) : Ssa.Program :=
  ⟨#[⟨#[⟨[], before, jumpToHeader⟩, ⟨[], body, jumpToHeader⟩]⟩], fun _ _ => none⟩

private def stateAt (b ip : Nat) (env : Ssa.Env) (reds : Nat) : Ssa.State :=
  ⟨0, b, ip, env, [], reds⟩

private theorem setV_idempotent (env : Ssa.Env) (dst : Ssa.ValId) (v : Val) :
    Ssa.setV (Ssa.setV env dst v) dst v = Ssa.setV env dst v := by
  funext x
  by_cases h : x = dst
  <;> simp [Ssa.setV, h]

private def nextBudget (reds cost : Nat) : Nat :=
  if reds < cost then Ssa.stepInstr.contextRedsSsa - cost else reds - cost

private def loopEvent (reds cost : Nat) : Option Ssa.Event :=
  if reds < cost then some .yield else none

private theorem doCheck (p : Ssa.Program) (ip : Nat) (env : Ssa.Env) (reds cost : Nat) :
    Ssa.stepInstr p (stateAt 1 ip env reds) (.redsCheck cost) =
      .next (loopEvent reds cost) (stateAt 1 (ip + 1) env (nextBudget reds cost)) := by
  by_cases h : reds < cost
  <;> simp [Ssa.stepInstr, stateAt, loopEvent, nextBudget, h]

/-- Hoisting preserves the exact annotated trace of each completed cycle, including
every scheduler yield. At the end of the first cycle both states also agree on
the hoisted destination. -/
theorem hoisted_cycle (expr : Expr) (dst : Ssa.ValId) (env : Ssa.Env)
    (reds cost : Nat) {v : Val} (hv : expr.eval env = some v) :
    let p := loopProgram [] [expr.assign dst, .redsCheck cost]
    let q := loopProgram [expr.assign dst] [.redsCheck cost]
    let cached := Ssa.setV env dst v
    let endState := stateAt 1 0 cached (nextBudget reds cost)
    Ssa.runSsa p 3 (stateAt 1 0 env reds) =
      ((loopEvent reds cost).toList, some (.inr endState)) ∧
    Ssa.runSsa q 2 (stateAt 1 0 cached reds) =
      ((loopEvent reds cost).toList, some (.inr endState)) := by
  intro p q cached endState
  have hp₀ : Ssa.stepSsa p (stateAt 1 0 env reds) = .next none (stateAt 1 1 cached reds) := by
    change Ssa.stepInstr p (stateAt 1 0 env reds) (expr.assign dst) = _
    exact expr.assign_exec p _ dst hv
  have hp₁ : Ssa.stepSsa p (stateAt 1 1 cached reds) =
      .next (loopEvent reds cost) (stateAt 1 2 cached (nextBudget reds cost)) :=
    doCheck p 1 cached reds cost
  have hp₂ : Ssa.stepSsa p (stateAt 1 2 cached (nextBudget reds cost)) = .next none endState := rfl
  have hq₀ : Ssa.stepSsa q (stateAt 1 0 cached reds) =
      .next (loopEvent reds cost) (stateAt 1 1 cached (nextBudget reds cost)) :=
    doCheck q 0 cached reds cost
  have hq₁ : Ssa.stepSsa q (stateAt 1 1 cached (nextBudget reds cost)) = .next none endState := rfl
  constructor
  · simp [Ssa.runSsa, hp₀, hp₁, hp₂]
  · simp [Ssa.runSsa, hq₀, hq₁]

/-- The preheader makes the cached value available at the first header. All later
iterations recompute the very same value in the source. -/
theorem hoisted_entry (expr : Expr) (dst : Ssa.ValId) (env : Ssa.Env)
    (reds cost : Nat) {v : Val} (hv : expr.eval env = some v) (hfresh : dst ∉ expr.reads) :
    let p := loopProgram [] [expr.assign dst, .redsCheck cost]
    let q := loopProgram [expr.assign dst] [.redsCheck cost]
    let cached := Ssa.setV env dst v
    Ssa.runSsa p 1 (stateAt 0 0 env reds) = ([], some (.inr (stateAt 1 0 env reds))) ∧
    Ssa.runSsa q 2 (stateAt 0 0 env reds) = ([], some (.inr (stateAt 1 0 cached reds))) ∧
    expr.eval cached = some v ∧ Ssa.setV cached dst v = cached := by
  intro p q cached
  have hp : Ssa.stepSsa p (stateAt 0 0 env reds) = .next none (stateAt 1 0 env reds) := rfl
  have hq₀ : Ssa.stepSsa q (stateAt 0 0 env reds) = .next none (stateAt 0 1 cached reds) := by
    change Ssa.stepInstr q (stateAt 0 0 env reds) (expr.assign dst) = _
    exact expr.assign_exec q _ dst hv
  have hq₁ : Ssa.stepSsa q (stateAt 0 1 cached reds) = .next none (stateAt 1 0 cached reds) := rfl
  exact ⟨by simp [Ssa.runSsa, hp], by simp [Ssa.runSsa, hq₀, hq₁],
    (expr.eval_set_other env dst v hfresh).trans hv, setV_idempotent env dst v⟩

private theorem run_append {p : Ssa.Program} {steps : Nat} {src dst : Ssa.State}
    {trace : List Ssa.Event} (h : Ssa.runSsa p steps src = (trace, some (.inr dst)))
    (fuel : Nat) :
    Ssa.runSsa p (steps + fuel) src =
      (trace ++ (Ssa.runSsa p fuel dst).1, (Ssa.runSsa p fuel dst).2) := by
  induction steps generalizing src dst trace with
  | zero =>
    cases h
    simp
  | succ steps ih =>
    cases hstep : Ssa.stepSsa p src with
    | stuck => simp [Ssa.runSsa, hstep] at h
    | done o => simp [Ssa.runSsa, hstep] at h
    | next ev state =>
      have hl : Ssa.runSsa p steps state =
          ((Ssa.runSsa p steps state).1, some (.inr dst)) := by
        refine Prod.ext ?_ ?_
        · rfl
        · simpa [Ssa.runSsa, hstep] using congrArg Prod.snd h
      have ht : ev.toList ++ (Ssa.runSsa p steps state).1 = trace := by
        simpa [Ssa.runSsa, hstep] using congrArg Prod.fst h
      rw [Nat.succ_add]
      simp only [Ssa.runSsa, hstep, ih hl, ← List.append_assoc, ht]

/-- From the function entry, all completed iterations have identical yield
traces and budgets, even when the loop is infinite. -/
theorem hoisted_loop_trace (expr : Expr) (dst : Ssa.ValId) (env : Ssa.Env)
    (reds cost cycles : Nat) {v : Val} (hv : expr.eval env = some v) (hfresh : dst ∉ expr.reads) :
    let p := loopProgram [] [expr.assign dst, .redsCheck cost]
    let q := loopProgram [expr.assign dst] [.redsCheck cost]
    Ssa.runSsa p (1 + 3 * (cycles + 1)) (stateAt 0 0 env reds) =
    Ssa.runSsa q (2 + 2 * (cycles + 1)) (stateAt 0 0 env reds) := by
  intro p q
  let cached := Ssa.setV env dst v
  obtain ⟨hp, hq, hval, hset⟩ := hoisted_entry expr dst env reds cost hv hfresh
  change expr.eval cached = some v at hval
  change Ssa.setV cached dst v = cached at hset
  have repeat_same (n budget : Nat) :
      Ssa.runSsa p (3 * n) (stateAt 1 0 cached budget) =
      Ssa.runSsa q (2 * n) (stateAt 1 0 cached budget) := by
    induction n generalizing budget with
    | zero => rfl
    | succ n ih =>
      obtain ⟨hs, ht⟩ := hoisted_cycle expr dst cached budget cost hval
      change Ssa.runSsa p 3 (stateAt 1 0 cached budget) =
        ((loopEvent budget cost).toList,
          some (.inr (stateAt 1 0 (Ssa.setV cached dst v) (nextBudget budget cost)))) at hs
      change Ssa.runSsa q 2 (stateAt 1 0 (Ssa.setV cached dst v) budget) =
        ((loopEvent budget cost).toList,
          some (.inr (stateAt 1 0 (Ssa.setV cached dst v) (nextBudget budget cost)))) at ht
      rw [hset] at hs ht
      rw [show 3 * (n + 1) = 3 + 3 * n by omega, show 2 * (n + 1) = 2 + 2 * n by omega]
      rw [run_append hs, run_append ht, ih]
  obtain ⟨hs, ht⟩ := hoisted_cycle expr dst env reds cost hv
  rw [show 3 * (cycles + 1) = 3 + 3 * cycles by omega,
      show 2 * (cycles + 1) = 2 + 2 * cycles by omega]
  rw [run_append hp, run_append hq, run_append hs, run_append ht, repeat_same]

end BeamcProofs.Opt.PassSound.Licm
