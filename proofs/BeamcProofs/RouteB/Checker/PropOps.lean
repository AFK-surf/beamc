import BeamcProofs.Sim.MachEv
import BeamcProofs.Sim.MachToIsa

/-!
# A frame's propagation code (EXC-UNWIND-MULTI; LV)

The ops a frame runs once an exception leaves it (`CutUnwind`'s header has where they come from): `PropOp` is one such op
and the op after it, `PropCode` the run of them ending at `Ret`. They are below `CutWhole`, whose `UnwStacked` says of the
frame being left whether its `FrameExit` is behind (`Popped`).

**`Popped`**: the machine is in a propagation code past its `FrameExit`. A code has at most one (`PropCode`'s last part),
so no other is ahead of it (`Popped.step`): `MachEv.frameExit` asks nothing of the frame, and a second one would load the
callee-saved registers from another activation's stack.
-/

namespace BeamcProofs.RouteB.Checker.CutUnwind

open beamc_core
open BeamcProofs.Sim
open Aeneas

/-- **One op of a frame's propagation code** at op `pc` of `ops` (function `g`), and the op `pc'`
the target goes to next. -/
inductive PropOp (arch : MachEv.Arch) (prog : MachEv.Prog) (g : Nat) (ops : List mach.MachOp) :
    Nat → Nat → Prop where
  /-- The folded check after a call: `CmpRI retReg, NV`; after a packed resolver, `CmpRI retReg, 0`. -/
  | cmp {pc a imm} : ops[pc]? = some (.CmpRI a imm) → a.val = arch.retReg →
      (imm.bv.signExtend 64 = MachEv.theNonValue ∨ imm.bv.signExtend 64 = 0) → PropOp arch prog g ops pc (pc + 1)
  /-- Its `Jcc Eq propagate`, taken (the returned word is the one checked). -/
  | jcc {pc l k} : ops[pc]? = some (.Jcc .Eq l) → LabelAt ops l k → (∀ k', LabelAt ops l k' → k' = k) →
      PropOp arch prog g ops pc k
  /-- A label in between. -/
  | label {pc l} : ops[pc]? = some (.Label l) → PropOp arch prog g ops pc (pc + 1)
  /-- After a raise: `Jmp propagate`. -/
  | jmp {pc l k} : ops[pc]? = some (.Jmp l) → LabelAt ops l k → (∀ k', LabelAt ops l k' → k' = k) →
      PropOp arch prog g ops pc k
  /-- `MovRI retReg, NV`. -/
  | movNV {pc d imm} : ops[pc]? = some (.MovRI d imm) → d.val = arch.retReg →
      imm.bv = MachEv.theNonValue → PropOp arch prog g ops pc (pc + 1)
  /-- The frame's `FrameExit` (a framed function). -/
  | frameExit {pc fr} : ops[pc]? = some (.FrameExit fr) → fr.val = prog.frameSize g →
      fr.val ≠ 0 → PropOp arch prog g ops pc (pc + 1)

/-- **A frame's propagation code**: the ops `pcs` it runs through, each to the next by `PropOp`,
the last a `Ret`. -/
def PropCode (arch : MachEv.Arch) (prog : MachEv.Prog) (g : Nat) (ops : List mach.MachOp)
    (pcs : List Nat) : Prop :=
  0 < pcs.length ∧
  (∀ k (hk : k + 1 < pcs.length), PropOp arch prog g ops pcs[k] pcs[k + 1]) ∧
  (∃ last, pcs.getLast? = some last ∧ ops[last]? = some .Ret) ∧
  -- the `Jcc` comes right after its `CmpRI`
  (∀ k (hk : k + 1 < pcs.length) l, ops[pcs[k + 1]]? = some (.Jcc .Eq l) →
    ∃ (a : Std.U8) (imm : Std.I32), ops[pcs[k]]? = some (.CmpRI a imm)) ∧
  -- a check comes first
  (∀ k (hk : k + 1 < pcs.length) (a : Std.U8) (imm : Std.I32), ops[pcs[k + 1]]? ≠ some (.CmpRI a imm)) ∧
  -- the frame is popped once
  ∀ k m (hk : k < pcs.length) (hm : m < pcs.length), k < m → ∀ f f', ops[pcs[k]]? = some (.FrameExit f) →
    ops[pcs[m]]? ≠ some (.FrameExit f')

/-- At most one `FrameExit` from `a` up to `b` (`PropCode`'s last part, of the ops in place). -/
def PopsOnce (ops : List mach.MachOp) (a b : Nat) : Prop :=
  ∀ j j', a ≤ j → j < j' → j' < b → ∀ f f', ops[j]? = some (.FrameExit f) → ops[j']? ≠ some (.FrameExit f')

/-- **The machine is in a propagation code of `g`, at `pc`, past its `FrameExit`.** -/
def Popped (arch : MachEv.Arch) (prog : MachEv.Prog) (g : Nat) (ops : List mach.MachOp) (pc : Nat) : Prop :=
  ∃ (pcs : List Nat) (m j : Nat) (hm : m < pcs.length) (hj : j < pcs.length), PropCode arch prog g ops pcs ∧ m < j ∧
    (∃ f, ops[pcs[m]]? = some (.FrameExit f)) ∧ pcs[j] = pc

section
variable {arch : MachEv.Arch} {prog : MachEv.Prog} {g : Nat} {ops : List mach.MachOp}

/-- An op has one op after it. -/
theorem PropOp.det {a b b' : Nat} (h : PropOp arch prog g ops a b) (h' : PropOp arch prog g ops a b') : b' = b := by
  cases h with
  | cmp e _ _ =>
    cases h' with
    | cmp e' _ _ | label e' | movNV e' _ _ | frameExit e' _ _ => rfl
    | jcc e' _ _ | jmp e' _ _ => rw [e] at e'; cases e'
  | label e =>
    cases h' with
    | cmp e' _ _ | label e' | movNV e' _ _ | frameExit e' _ _ => rfl
    | jcc e' _ _ | jmp e' _ _ => rw [e] at e'; cases e'
  | movNV e _ _ =>
    cases h' with
    | cmp e' _ _ | label e' | movNV e' _ _ | frameExit e' _ _ => rfl
    | jcc e' _ _ | jmp e' _ _ => rw [e] at e'; cases e'
  | frameExit e _ _ =>
    cases h' with
    | cmp e' _ _ | label e' | movNV e' _ _ | frameExit e' _ _ => rfl
    | jcc e' _ _ | jmp e' _ _ => rw [e] at e'; cases e'
  | jcc e _ u =>
    cases h' with
    | jcc e' l' _ => rw [e] at e'; cases e'; exact u _ l'
    | cmp e' _ _ | label e' | jmp e' _ _ | movNV e' _ _ | frameExit e' _ _ => rw [e] at e'; cases e'
  | jmp e _ u =>
    cases h' with
    | jmp e' l' _ => rw [e] at e'; cases e'; exact u _ l'
    | cmp e' _ _ | label e' | jcc e' _ _ | movNV e' _ _ | frameExit e' _ _ => rw [e] at e'; cases e'

/-- An op that goes on is no `Ret`. -/
theorem PropOp.not_ret {a b : Nat} (h : PropOp arch prog g ops a b) : ops[a]? ≠ some .Ret := by
  intro e
  cases h with
  | cmp h _ _ | jcc h _ _ | label h | jmp h _ _ | movNV h _ _ | frameExit h _ _ => rw [h] at e; cases e

/-- Right after the code's `FrameExit`. -/
theorem Popped.of_exit {pcs : List Nat} (h : PropCode arch prog g ops pcs) {j : Nat} (hj : j + 1 < pcs.length)
    {f : Std.U32} (hop : ops[pcs[j]'(Nat.lt_of_succ_lt hj)]? = some (.FrameExit f)) :
    Popped arch prog g ops pcs[j + 1] :=
  ⟨pcs, j, j + 1, Nat.lt_of_succ_lt hj, hj, h, Nat.lt_succ_self j, ⟨f, hop⟩, rfl⟩

/-- **Past the `FrameExit` there is no other**, and the next op is past it too. -/
theorem Popped.step {a b : Nat} (h : Popped arch prog g ops a) (o : PropOp arch prog g ops a b) :
    (∀ f, ops[a]? ≠ some (.FrameExit f)) ∧ Popped arch prog g ops b := by
  obtain ⟨pcs, m, j, hm, hj, hc, hlt, ⟨f, hf⟩, rfl⟩ := h
  have hj1 : j + 1 < pcs.length := by
    by_contra hge
    obtain ⟨last, hl, hr⟩ := hc.2.2.1
    have e : pcs[j] = last := by
      rw [List.getLast?_eq_getElem?, show pcs.length - 1 = j by omega, List.getElem?_eq_getElem hj] at hl
      exact Option.some.inj hl
    exact o.not_ret (by rw [e]; exact hr)
  refine ⟨fun f' h' => hc.2.2.2.2.2 m j hm hj hlt f f' hf h', pcs, m, j + 1, hm, hj1, hc, by omega, ⟨f, hf⟩, ?_⟩
  exact o.det (hc.2.1 j hj1)

end

end BeamcProofs.RouteB.Checker.CutUnwind
