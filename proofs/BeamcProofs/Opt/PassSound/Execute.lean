/- Execute the same source effect in environments agreeing on retained values. -/
import BeamcProofs.Opt.PassSound.Env

namespace BeamcProofs.Opt.PassSound

open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (Obs LTS ssaLTS)
open BeamcProofs.Sim.SsaToMach (Action sourceExecute sourceEnter sourceLeave)

def observeEvent (exact : Bool) (e : Option Ssa.Event) : Option Obs :=
  if exact then e.map (fun _ => .yield) else none

def ssaObserved (exact : Bool) (p : Ssa.Program) : LTS where
  St := Ssa.State
  step s e s' := ∃ ev, Ssa.stepSsa p s = .next ev s' ∧ e = observeEvent exact ev
  final s o := Ssa.stepSsa p s = .done o

inductive StackRefines (keep : Keep) : List Ssa.Frame → List Ssa.Frame → Prop where
  | nil : StackRefines keep [] []
  | cons {f : Ssa.Frame} {env : Ssa.Env} {fs gs} :
    EnvRefines (keep f.func) f.env env → StackRefines keep fs gs →
    StackRefines keep (f :: fs) ({ f with env } :: gs)

structure StateRefines (keep : Keep) (exact : Bool) (s t : Ssa.State) : Prop where
  control : t = { s with env := t.env, stack := t.stack, reds := t.reds }
  env : EnvRefines (keep s.func) s.env t.env
  stack : StackRefines keep s.stack t.stack
  reds : exact = true → t.reds = s.reds

theorem StateRefines.refl (keep : Keep) (exact : Bool) (s : Ssa.State) :
    StateRefines keep exact s s := by
  have hs : ∀ fs, StackRefines keep fs fs := by
    intro fs
    induction fs with
    | nil => exact .nil
    | cons f fs ih => exact .cons (EnvRefines.refl _ _) ih
  exact ⟨rfl, EnvRefines.refl _ _, hs s.stack, fun _ => rfl⟩

theorem StateRefines.func_eq {keep exact s t} (h : StateRefines keep exact s t) : t.func = s.func := by
  have he := congrArg Ssa.State.func h.control
  exact he

theorem StateRefines.block_eq {keep exact s t} (h : StateRefines keep exact s t) : t.block = s.block := by
  have he := congrArg Ssa.State.block h.control
  exact he

theorem StateRefines.ip_eq {keep exact s t} (h : StateRefines keep exact s t) : t.ip = s.ip := by
  have he := congrArg Ssa.State.ip h.control
  exact he

inductive ResultRefines (keep : Keep) (exact : Bool) : Ssa.StepRes → Ssa.StepRes → Prop where
  | next {s t e f} : observeEvent exact e = observeEvent exact f → StateRefines keep exact s t →
      ResultRefines keep exact (.next e s) (.next f t)
  | done (o : Outcome) : ResultRefines keep exact (.done o) (.done o)
  | stuck (r : Ssa.StepRes) : ResultRefines keep exact .stuck r

theorem enter_refines {p q : Ssa.Program} (hp : SameParams p q)
    {keep exact s t} (h : StateRefines keep exact s t) (b : Ssa.BlockId) (vs : List Val) :
    ResultRefines keep exact (Ssa.enterBlock p s b vs) (Ssa.enterBlock q t b vs) := by
  rw [← enter_congr hp]
  simp only [Ssa.enterBlock, h.func_eq]
  cases hb : Ssa.blockOf p s.func b with
  | none => exact .stuck _
  | some blk =>
    simp only
    cases hw : Ssa.setVs s.env blk.params vs with
    | none => exact .stuck _
    | some env =>
      obtain ⟨env', he, hh⟩ := h.env.setVs hw
      rw [he]
      exact .next rfl ⟨rfl, hh, h.stack, h.reds⟩

theorem call_refines {p q : Ssa.Program} (hp : SameParams p q)
    {keep exact s t} (h : StateRefines keep exact s t) (f : Ssa.FuncId) (vs : List Val)
    (r : Option (List Ssa.ValId × Option Ssa.BlockId)) :
    ResultRefines keep exact (sourceEnter p s f vs r) (sourceEnter q t f vs r) := by
  rw [← call_congr hp]
  unfold sourceEnter
  cases hb : Ssa.blockOf p f 0 with
  | none => exact .stuck _
  | some blk =>
    simp only [Option.bind_some]
    cases he : Ssa.setVs (fun _ => none) blk.params vs with
    | none => exact .stuck _
    | some env =>
      cases r with
      | none => exact .next rfl ⟨rfl, EnvRefines.refl _ _, h.stack, h.reds⟩
      | some r =>
        obtain ⟨ds, exc⟩ := r
        simp only [h.func_eq, h.block_eq, h.ip_eq]
        exact .next rfl ⟨rfl, EnvRefines.refl _ _, .cons h.env h.stack, h.reds⟩

theorem leave_refines {keep exact s t} (h : StateRefines keep exact s t) (vs : List Val) :
    ResultRefines keep exact (sourceLeave s vs) (sourceLeave t vs) := by
  unfold sourceLeave
  have hstack := h.stack
  generalize hs : s.stack = fs at hstack ⊢
  generalize ht : t.stack = gs at hstack ⊢
  cases hstack with
  | nil =>
    cases vs with
    | nil => exact .stuck _
    | cons v vs => cases vs with
      | nil => exact .done _
      | cons => exact .stuck _
  | @cons f g fs gs hfg hrest =>
    simp only
    cases hs : Ssa.setVs f.env f.dsts vs with
    | none => exact .stuck _
    | some env =>
      obtain ⟨env', he, hh⟩ := hfg.setVs hs
      rw [he]
      exact .next rfl ⟨rfl, hh, hrest, h.reds⟩

private theorem propagate_refines_go {p q : Ssa.Program} (hp : SameParams p q)
    {keep exact s t} (hreds : exact = true → t.reds = s.reds) (cls : ExcClass) (v : Val)
    {fs gs} (h : StackRefines keep fs gs) :
    ResultRefines keep exact (Ssa.propagate.go p s cls v fs) (Ssa.propagate.go q t cls v gs) := by
  induction h with
  | nil => exact .done _
  | @cons f env fs gs henv hstack ih =>
    simp only [Ssa.propagate.go]
    cases he : f.exc with
    | none => exact ih
    | some b =>
      apply enter_refines hp (b := b) (vs := [.atom cls.code, v])
      exact ⟨rfl, henv, hstack, hreds⟩

theorem execute_refines {p q : Ssa.Program} (hp : SameParams p q)
    {keep exact s t} (h : StateRefines keep exact s t) (e : Except Nat (Action Nat)) :
    ResultRefines keep exact (sourceExecute p s e) (sourceExecute q t e) := by
  have hs := h.stack
  cases e with
  | error k =>
    simp only [sourceExecute, Ssa.stepInstr]
    cases hex : exact with
    | false =>
      split <;> split <;> exact .next rfl ⟨by simp [h.func_eq, h.block_eq, h.ip_eq], h.env, hs, by simp⟩
    | true =>
      rw [h.reds hex]
      split <;> exact .next rfl ⟨by simp [h.func_eq, h.block_eq, h.ip_eq], h.env, hs, fun _ => rfl⟩
  | ok act =>
    cases act with
    | stuck => exact .stuck _
    | jump b vs => exact enter_refines hp h b vs
    | call f vs r => exact call_refines hp h f vs r
    | ret vs => exact leave_refines h vs
    | raise cls v => exact propagate_refines_go hp h.reds cls v hs
    | write ds vs =>
      simp only [sourceExecute]
      cases hs : Ssa.setVs s.env ds vs with
      | none => exact .stuck _
      | some env =>
        obtain ⟨env', he, hh⟩ := h.env.setVs hs
        rw [he]
        exact .next rfl ⟨by simp [h.func_eq, h.block_eq, h.ip_eq], hh, h.stack, h.reds⟩

theorem ResultRefines.step {keep exact p q s t e s'} (he : Ssa.stepSsa p s = .next e s')
    (hr : ResultRefines keep exact (Ssa.stepSsa p s) (Ssa.stepSsa q t)) :
    ∃ t', (ssaObserved exact q).step t (observeEvent exact e) t' ∧ StateRefines keep exact s' t' := by
  rw [he] at hr
  generalize hq : Ssa.stepSsa q t = r at hr
  cases hr with
  | next hobs hs => exact ⟨_, ⟨_, hq, hobs⟩, hs⟩

theorem ResultRefines.final {keep exact p q s t o} (he : Ssa.stepSsa p s = .done o)
    (hr : ResultRefines keep exact (Ssa.stepSsa p s) (Ssa.stepSsa q t)) :
    Ssa.stepSsa q t = .done o := by
  rw [he] at hr
  generalize hq : Ssa.stepSsa q t = r at hr
  cases hr
  rfl

end BeamcProofs.Opt.PassSound
