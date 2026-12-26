import BeamcProofs.RouteB.Checker.RunProbe

/-!
# The exception words of `ctx` are no word compiled code writes (EXC-PENDING; P2; x86-64)

`RunProbe`'s lemmas of the stack limit's word, for `exc_class`, `exc_reason` and `exc_trace`: they too lie before the
x registers, apart from the stack, the young generation and the overflow registers. `RunGuard.StoreFacts.exc` and
`KeptStep.silent_mem` say what follows for a step.
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.RouteB.Checker.ExcField

open BeamcProofs.Spec
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0.AbiWitness (abiReal)

variable {W : Type}

/-- The three words of a pending exception. -/
def IsExc (f : CtxField) : Prop := f = .excClass ∨ f = .excReason ∨ f = .excTrace

/-- They are words of `ctx` before its x registers. -/
theorem IsExc.off {f : CtxField} (h : IsExc f) : CtxReal abiReal f ∧ abiReal.ctxOff f + 8 ≤ 0x68 := by
  rcases h with rfl | rfl | rfl <;> exact ⟨trivial, by decide⟩

/-- Such a word reads the memory at its own bytes only. -/
theorem exc_congr {s s' : MachEv.State W} {f : CtxField} (ca : s'.proc.ctxAddr = s.proc.ctxAddr)
    (h : ∀ i < 8, s'.m.mem (s.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f) + BitVec.ofNat 64 i) =
      s.m.mem (s.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f) + BitVec.ofNat 64 i)) :
    ctxWord abiReal s' f = ctxWord abiReal s f := by
  unfold ctxWord
  rw [ca]
  exact BeamcProofs.Sim.MachEv.read64_congr h

/-- Its bytes: no wrap, and outside the process stack. -/
theorem exc_bytes {s : MachEv.State W} (ap : CtxApart abiReal s) {f : CtxField} (hf : IsExc f) :
    ∀ i < 8, (s.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f) + BitVec.ofNat 64 i).toNat =
        (s.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat + i ∧
      ((s.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f) + BitVec.ofNat 64 i).toNat < s.stackLo.toNat ∨
        s.stackTop.toNat ≤ (s.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f) + BitVec.ofNat 64 i).toNat) := by
  intro i hi
  obtain ⟨w, o⟩ := ap f hf.off.1
  generalize s.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f) = b at w o ⊢
  have e : (b + BitVec.ofNat 64 i).toNat = b.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (by omega)]
  exact ⟨e, by omega⟩

/-- Bytes changed only inside the process stack leave it. -/
theorem exc_stack {s s' : MachEv.State W} (ap : CtxApart abiReal s) {f : CtxField} (hf : IsExc f)
    (ca : s'.proc.ctxAddr = s.proc.ctxAddr)
    (h : ∀ p, s'.m.mem p ≠ s.m.mem p → s.stackLo.toNat ≤ p.toNat ∧ p.toNat < s.stackTop.toNat) :
    ctxWord abiReal s' f = ctxWord abiReal s f := by
  refine exc_congr ca fun i hi => ?_
  by_contra hne
  have := h _ hne
  have := (exc_bytes ap hf i hi).2
  omega

/-- **An x register's word is none of them.** `a`: the bytes written, at x register `k`'s word. -/
theorem exc_ne_xReg {s : MachEv.State W} (ap : CtxApart abiReal s) {f : CtxField} (hf : IsExc f) {k : Nat}
    (hk : k < 16) {i j : Nat} (hi : i < 8) (hj : j < 8) :
    s.proc.ctxAddr + BitVec.ofNat 64 (0x68 + 8 * k) + BitVec.ofNat 64 i ≠
      s.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f) + BitVec.ofNat 64 j := by
  intro he
  have w : (s.proc.ctxAddr + BitVec.ofNat 64 (0x68 + 8 * k)).toNat + 8 ≤ 2 ^ 64 := (ap (.xReg k) hk).1
  have w' := (ap f hf.off.1).1
  have ho := hf.off.2
  generalize abiReal.ctxOff f = o at he w' ho
  have hc := s.proc.ctxAddr.isLt
  have e := congrArg BitVec.toNat he
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e w w'
  omega

/-- The x-entry stub's writes leave it. -/
theorem exc_xentry {prog : Prog} {s : MachEv.State W} {n : Nat} {xWords : Nat → BitVec 64} {m : Memory}
    (ap : CtxApart abiReal s) (x : XExtraSep abiReal prog s) (hn : n ≤ abiReal.xMax) {f : CtxField} (hf : IsExc f) :
    ∀ i < 8, (xentryMem Arch.x86 abiReal s.proc.ctxAddr (ctxWord abiReal s .xExtra) xWords n m)
        (s.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f) + BitVec.ofNat 64 i) =
      m (s.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f) + BitVec.ofNat 64 i) := by
  intro i hi
  obtain ⟨eb, -⟩ := exc_bytes ap hf i hi
  have pin : (ctxWord abiReal s .xExtra).toNat + 8 * 240 = s.stackLo.toNat := x.1
  have hlo := s.stackLo.isLt
  have buf := x.2.2.1 f hf.off.1
  have hn' : n ≤ 256 := hn
  have word : ∀ j, j < n - 6 → ∀ v (m : Memory),
      (m.write64 (xAddr abiReal s.proc.ctxAddr (ctxWord abiReal s .xExtra) j) v)
        (s.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f) + BitVec.ofNat 64 i) =
      m (s.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f) + BitVec.ofNat 64 i) := by
    intro j hj v m
    by_contra hne
    obtain ⟨i', hi', e⟩ := write64_changed hne
    unfold xAddr at e
    split at e
    · rename_i hx
      exact exc_ne_xReg ap hf hx hi' hi e.symm
    · rename_i hx
      have hx' : ¬ j < 16 := hx
      have e' := congrArg BitVec.toNat e
      rw [eb] at e'
      have e2 : (ctxWord abiReal s .xExtra + BitVec.ofNat 64 (8 * (j - 16)) + BitVec.ofNat 64 i').toNat =
          (s.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat + i := e'.symm
      have hx2 := (ctxWord abiReal s .xExtra).isLt
      rw [BitVec.toNat_add (_ + _) _, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (a := 8 * (j - 16)) (by omega),
        Nat.mod_eq_of_lt (a := i') (by omega),
        Nat.mod_eq_of_lt (a := _ + 8 * (j - 16)) (by omega), Nat.mod_eq_of_lt (by omega)] at e2
      omega
  have six : Arch.x86.cArgs.length = 6 := rfl
  unfold xentryMem
  rw [six]
  have all : ∀ j ∈ List.range (n - 6), j < n - 6 := fun j hj => List.mem_range.mp hj
  generalize List.range (n - 6) = l at all
  induction l generalizing m with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldl_cons]
    rw [ih fun j' hj' => all j' (List.mem_cons_of_mem _ hj')]
    exact word j (all j (List.mem_cons_self ..)) _ _

end BeamcProofs.RouteB.Checker.ExcField
