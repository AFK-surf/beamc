/- Shared semantics for pointwise CoreSSA rewrites that keep the block layout. -/
import BeamcProofs.Sim.SsaToMach.SourceTerms

namespace BeamcProofs.Opt.PassSound

open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (ForwardSim ssaLTS Star)
open BeamcProofs.Sim.SsaToMach (Point SsaPoint Action Control eval ofInstr ofTerm sourceExecute instr_exec term_exec)

structure Rewrite where
  instr : Point → Ssa.Instr → Ssa.Instr
  term : Point → Ssa.Term → Ssa.Term

def rewriteBlock (r : Rewrite) (f b : Nat) (blk : Ssa.Block) : Ssa.Block where
  params := blk.params
  instrs := blk.instrs.mapIdx fun i ins => r.instr ⟨f, b, i⟩ ins
  term := r.term ⟨f, b, blk.instrs.length⟩ blk.term

def applyRewrite (p : Ssa.Program) (r : Rewrite) : Ssa.Program where
  primSem := p.primSem
  funcs := p.funcs.mapIdx fun f fn =>
    ⟨fn.blocks.mapIdx (rewriteBlock r f)⟩

theorem rewrite_blockOf (p : Ssa.Program) (r : Rewrite) (f b : Nat) :
    Ssa.blockOf (applyRewrite p r) f b = (Ssa.blockOf p f b).map (rewriteBlock r f b) := by
  simp only [Ssa.blockOf, applyRewrite, Array.getElem?_mapIdx]
  cases hf : p.funcs[f]? <;> simp [hf, Array.getElem?_mapIdx]

def SameParams (p q : Ssa.Program) : Prop :=
  ∀ f b, (Ssa.blockOf p f b).map Ssa.Block.params = (Ssa.blockOf q f b).map Ssa.Block.params

theorem rewrite_sameParams (p : Ssa.Program) (r : Rewrite) : SameParams p (applyRewrite p r) := by
  intro f b
  rw [rewrite_blockOf]
  cases Ssa.blockOf p f b <;> rfl

theorem enter_congr {p q : Ssa.Program} (h : SameParams p q)
    (s : Ssa.State) (b : Ssa.BlockId) (vs : List Val) :
    Ssa.enterBlock p s b vs = Ssa.enterBlock q s b vs := by
  show _ = _
  have he := h s.func b
  unfold Ssa.enterBlock
  cases hp : Ssa.blockOf p s.func b <;> cases hq : Ssa.blockOf q s.func b <;> simp_all

theorem call_congr {p q : Ssa.Program} (h : SameParams p q)
    (s : Ssa.State) (f : Ssa.FuncId) (vs : List Val)
    (r : Option (List Ssa.ValId × Option Ssa.BlockId)) :
    Sim.SsaToMach.sourceEnter p s f vs r = Sim.SsaToMach.sourceEnter q s f vs r := by
  have he := h f 0
  unfold Sim.SsaToMach.sourceEnter
  cases hp : Ssa.blockOf p f 0 <;> cases hq : Ssa.blockOf q f 0 <;> simp_all

private theorem propagate_congr {p q : Ssa.Program} (h : SameParams p q)
    (s : Ssa.State) (cls : ExcClass) (v : Val) (fs : List Ssa.Frame) :
    Ssa.propagate.go p s cls v fs = Ssa.propagate.go q s cls v fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    cases he : f.exc with
    | none => simpa only [Ssa.propagate.go, he] using ih
    | some b =>
      have hh := enter_congr h
        { s with func := f.func, block := f.block, ip := f.ip, env := f.env, stack := fs } b [.atom cls.code, v]
      simpa only [Ssa.propagate.go, he] using hh

theorem execute_congr {p q : Ssa.Program} (h : SameParams p q) (s : Ssa.State)
    (e : Except Nat (Action Nat)) : sourceExecute p s e = sourceExecute q s e := by
  cases e with
  | error k => rfl
  | ok a =>
    cases a with
    | write | ret | stuck => rfl
    | jump b vs => exact enter_congr h s b vs
    | call f vs r => exact call_congr h s f vs r
    | raise cls v => exact propagate_congr h s cls v s.stack

theorem instr_congr {p q : Ssa.Program} (h : SameParams p q) (hp : p.primSem = q.primSem)
    (s : Ssa.State) (i : Ssa.Instr) : Ssa.stepInstr p s i = Ssa.stepInstr q s i := by
  rw [← instr_exec, ← instr_exec, hp]
  exact execute_congr h s _

theorem term_congr {p q : Ssa.Program} (h : SameParams p q)
    (s : Ssa.State) (t : Ssa.Term) : Ssa.stepTerm p s t = Ssa.stepTerm q s t := by
  rw [← term_exec, ← term_exec]
  exact execute_congr h s _

structure Valid (p : Ssa.Program) (r : Rewrite) (inv : Ssa.State → Prop) : Prop where
  instr : ∀ s, inv s → ∀ b i, Ssa.blockOf p s.func s.block = some b → b.instrs[s.ip]? = some i →
    Ssa.stepInstr p s (r.instr (SsaPoint s) i) = Ssa.stepInstr p s i
  term : ∀ s, inv s → ∀ b, Ssa.blockOf p s.func s.block = some b → s.ip = b.instrs.length →
    Ssa.stepTerm p s (r.term (SsaPoint s) b.term) = Ssa.stepTerm p s b.term

def InductiveInv (p : Ssa.Program) (inv : Ssa.State → Prop) : Prop :=
  ∀ s e s', inv s → Ssa.stepSsa p s = .next e s' → inv s'

theorem rewrite_step {p : Ssa.Program} {r : Rewrite} {inv : Ssa.State → Prop}
    (h : Valid p r inv) {s : Ssa.State} (hi : inv s) :
    Ssa.stepSsa (applyRewrite p r) s = Ssa.stepSsa p s := by
  unfold Ssa.stepSsa
  rw [rewrite_blockOf]
  cases hb : Ssa.blockOf p s.func s.block with
  | none => rfl
  | some b =>
    simp only [Option.map_some, rewriteBlock, List.length_mapIdx, List.getElem?_mapIdx]
    cases hin : b.instrs[s.ip]? with
    | none =>
      simp only [Option.map_none]
      by_cases he : s.ip = b.instrs.length
      · have ht := h.term s hi b hb he
        simp only [he, ↓reduceIte]
        rw [← term_congr (rewrite_sameParams p r)]
        simpa [SsaPoint, he] using ht
      · simp [he]
    | some i =>
      simp only [Option.map_some]
      rw [← instr_congr (rewrite_sameParams p r) rfl]
      exact h.instr s hi b i hb hin

def SameState (inv : Ssa.State → Prop) (s t : Ssa.State) : Prop := s = t ∧ inv s

theorem rewrite_sim {p : Ssa.Program} {r : Rewrite} {inv : Ssa.State → Prop}
    (h : Valid p r inv) (hinv : InductiveInv p inv) :
    ForwardSim (ssaLTS p) (ssaLTS (applyRewrite p r)) (SameState inv) := by
  constructor
  · rintro s _ ⟨rfl, hi⟩ _ s' ⟨e, he, rfl⟩
    exact ⟨s', Star.single ⟨e, (rewrite_step h hi).trans he, rfl⟩, rfl, hinv s e s' hi he⟩
  · rintro s _ o ⟨rfl, hi⟩ hf
    exact ⟨s, Star.refl _, (rewrite_step h hi).trans hf⟩

theorem rewrite_init {inv : Ssa.State → Prop} {s : Ssa.State} (h : inv s) : SameState inv s s :=
  ⟨rfl, h⟩

end BeamcProofs.Opt.PassSound
