import BeamcProofs.RouteB.Checker.CalleeRun

/-!
# The call edge keeps the caller (`CalleeRun.Kept` at a callee's entry; LV)

A call pushes the frame of the op after it and enters the callee with its frame down: every slot root and stack word
of the caller is what the caller had there (`kept_of_edge`; the CSRs are `EntryCsrOf.entryCsr_call`'s). What the edge
changes, the return address below SP and, at an indirect call, the `ctx` x registers, is outside all of them; that is
what the premises on the memory say (`hv`, `stack`, `slots`), left to the frame geometry and the separation of the
machine's areas.
-/

namespace BeamcProofs.RouteB.Checker.CalleeEntry

open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Spec (Runtime Trace)
open BeamcProofs.RouteB.Checker.CallContract
open BeamcProofs.RouteB.Checker.Callee
open BeamcProofs.RouteB.Checker.CalleeRun

variable {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}

theorem wordsKeep_refl (h : HeapView) (a : List (BitVec 64)) : WordsKeep h h a a :=
  ⟨le_rfl, fun _ w _ ha hr => ⟨w, ha, hr⟩⟩

/-- **The callee's entry state has kept its caller.** -/
theorem kept_of_edge {s t : State W} (hfr : t.frames = frameOf arch s :: s.frames) (hproc : t.proc = s.proc)
    (ctx : t.m.regs arch.ctxReg = s.m.regs arch.ctxReg)
    (hv : heapView arch prog t = heapView arch prog s)
    (stack : ∀ a, InStack arch s a → a % 8 = 0 →
      t.m.mem.read64 (BitVec.ofNat 64 a) = s.m.mem.read64 (BitVec.ofNat 64 a))
    (slots : ∀ i x b, i ≤ s.frames.length → x ∈ rowAt prog s i →
      lvlLoc arch prog s 0 i x = .slot b → t.m.mem.read64 b = s.m.mem.read64 b)
    (slim : StackLim abi s t) (lims : t.stackTop = s.stackTop ∧ t.stackLo = s.stackLo) : Kept arch abi prog s t where
  frames := hfr
  ctx := ctx
  ctxAddr := by rw [hproc]
  stack := fun a ha h8 => .inl (stack a ha h8)
  roots := fun i x v b hi hx hl h => by rw [hv, slots i x b hi hx hl]; exact h
  procs := by
    rw [hv, hproc]
    exact ⟨wordsKeep_refl _ _, wordsKeep_refl _ _, wordsKeep_refl _ _, wordsKeep_refl _ _⟩
  slim := slim
  lims := lims

/-- Two words apart, neither wrapping around the address space, are far. -/
theorem far_of_apart {a b : BitVec 64} (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64)
    (h : b.toNat + 8 ≤ a.toNat ∨ a.toNat + 8 ≤ b.toNat) :
    Far b a := by
  unfold Far
  rw [BitVec.toNat_sub]
  have := a.isLt
  have := b.isLt
  constructor <;> omega

/-- **`CallFunc` writes only the return address**, below SP: a word apart from `[SP - 8, SP)` is kept. -/
theorem call_keep {s : State W} {ra : BitVec 64} {env : MachConsts} {m' : MState}
    (push : arch.raReg = none → arch.raPush = 8)
    (room : s.stackLo.toNat + arch.raPush ≤ (s.m.regs arch.spReg).toNat)
    (post : CallPost arch ra s.m env m') : ∀ b : BitVec 64, b.toNat + 8 ≤ 2 ^ 64 →
      (b.toNat + 8 ≤ s.stackLo.toNat ∨ (s.m.regs arch.spReg).toNat ≤ b.toNat) →
      m'.mem.read64 b = s.m.mem.read64 b := by
  obtain ⟨-, hmem, -⟩ := post
  intro b nw hb
  cases hr : arch.raReg with
  | some r => rw [hr] at hmem; rw [hmem.2]
  | none =>
    rw [hr] at hmem
    have h8 := push hr
    simp only at hmem
    rw [hmem]
    have hsub : (s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush).toNat + 8 =
        (s.m.regs arch.spReg).toNat := by
      rw [h8] at room ⊢
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := (s.m.regs arch.spReg).isLt
      omega
    have := (s.m.regs arch.spReg).isLt
    refine read64_write64_far _ _ _ _ (far_of_apart (by omega) nw ?_)
    omega

/-- **`CallFunc` keeps the caller.** The return address goes to the word below SP, apart from the
young generation, the `ctx` words (`sep`) and the caller's live stack; `slotsIn`: every slot root of
the caller's levels lies in that stack (the certificate's frame layout). `regsOk`: `ctx` and the heap register are none
the call changes. -/
theorem kept_callFunc {s : State W} {f : Nat} {m' : MState}
    (sep : Separated arch abi s)
    (push : arch.raReg = none → arch.raPush = 8)
    (room : s.stackLo.toNat + arch.raPush ≤ (s.m.regs arch.spReg).toNat)
    (top : (s.m.regs arch.spReg).toNat ≤ s.stackTop.toNat)
    (post : CallPost arch (prog.retAddr s.func (s.m.pc + 1)) s.m (prog.consts f) m')
    (regsOk : ∀ r, (r = arch.ctxReg ∨ r = arch.heapReg) →
      r ∉ arch.havoc ∧ r ≠ arch.spReg ∧ arch.raReg ≠ some r)
    (slotsIn : ∀ i x b, i ≤ s.frames.length → x ∈ rowAt prog s i →
      lvlLoc arch prog s 0 i x = .slot b → InStack arch s b.toNat) :
    Kept arch abi prog s { s with
      m := m', func := f, entered := false,
      frames := ⟨s.func, s.m.pc + 1, m'.regs arch.spReg⟩ :: s.frames } := by
  have keep := call_keep push room post
  obtain ⟨hsp, hmem, hregs, -⟩ := post
  have hreg : ∀ r, (r = arch.ctxReg ∨ r = arch.heapReg) → m'.regs r = s.m.regs r := fun r h =>
    let ⟨a, b, c⟩ := regsOk r h; hregs r a b c
  obtain ⟨hh, hy, hc, -⟩ := sep
  have hlim : ctxWord abi { s with
      m := m', func := f, entered := false,
      frames := ⟨s.func, s.m.pc + 1, m'.regs arch.spReg⟩ :: s.frames } .stackLimit =
      ctxWord abi s .stackLimit := by
    refine keep _ (hc .stackLimit trivial).1 ?_
    rcases (hc .stackLimit trivial).2.2 with h | h
    · exact .inl h
    · exact .inr (le_trans top h)
  refine kept_of_edge (by simp [frameOf, hsp]) rfl (hreg _ (.inl rfl)) ?_
    (fun a ha _ => ?_) (fun i x b hi hx hl => ?_) (fun h => ?_) ⟨rfl, rfl⟩
  · cases hr : arch.raReg with
    | some r =>
      rw [hr] at hmem
      exact heapView_congr hmem.2 rfl (hreg _ (.inr rfl))
    | none =>
      rw [hr] at hmem
      have h8 := push hr
      have hsub : (s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush).toNat + 8 =
          (s.m.regs arch.spReg).toNat := by
        rw [h8] at room ⊢
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
        have := (s.m.regs arch.spReg).isLt
        omega
      have := (s.m.regs arch.spReg).isLt
      refine heapView_write_outside hmem rfl (hreg _ (.inr rfl)) (by omega) ?_
      rcases hy with h | h
      · exact .inl (by omega)
      · exact .inr (by omega)
  · have hlt : a < 2 ^ 64 := by have := s.stackTop.isLt; have := ha.2; omega
    have e : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have := s.stackTop.isLt
    exact keep _ (by rw [e]; have := ha.2; omega) (.inr (by rw [e]; exact ha.1))
  · have h := slotsIn i x b hi hx hl
    have := s.stackTop.isLt
    exact keep _ (by have := h.2; omega) (.inr h.1)
  · exact ⟨rfl, by rw [hlim]; exact h, by rw [hlim]⟩

end BeamcProofs.RouteB.Checker.CalleeEntry
