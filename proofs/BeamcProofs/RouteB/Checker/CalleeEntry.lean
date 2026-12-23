import BeamcProofs.RouteB.Checker.CalleeRun

/-!
# The call edge keeps the caller (`CalleeRun.Kept` at a callee's entry; LV)

A call pushes the frame of the op after it and enters the callee with its frame down: every root,
CSR and stack word of the caller is where the caller had it (`kept_of_edge`). What the edge changes,
the return address below SP and, at an indirect call, the `ctx` x registers, is outside all of them;
that is what the premises on the memory say (`hv`, `stack`, `slots`), left to the frame geometry and
the separation of the machine's areas.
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
theorem kept_of_edge {s t : State W} (hfr : t.frames = frameOf arch s :: s.frames)
    (ten : t.entered = false)
    (hsp : t.m.regs arch.spReg = s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush)
    (sen : FrameUp arch prog s) (hproc : t.proc = s.proc)
    (regs : ∀ r, (r ∈ arch.csrs ∨ r = arch.ctxReg ∨ ∃ i, FLoc.reg r ∈ rowAt prog s i) →
      t.m.regs r = s.m.regs r)
    (hv : heapView arch prog t = heapView arch prog s)
    (stack : ∀ a, InStack arch s a → a % 8 = 0 →
      t.m.mem.read64 (BitVec.ofNat 64 a) = s.m.mem.read64 (BitVec.ofNat 64 a))
    (slots : ∀ i x b, i ≤ s.frames.length → x ∈ rowAt prog s i →
      lvlLoc arch prog s 0 i x = .slot b → t.m.mem.read64 b = s.m.mem.read64 b)
    (slim : StackLim abi s t) (lims : t.stackTop = s.stackTop ∧ t.stackLo = s.stackLo) : Kept arch abi prog s t := by
  have hup : upOf arch s t = false := by simp [upOf, hsp]
  have hview : frameView (upOf arch s t) t = t := by
    rw [hup]
    cases t
    simp only at ten
    subst ten
    rfl
  refine ⟨hfr, SoFar.kept ?_, lims⟩
  rw [hview]
  have hback : s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush + BitVec.ofNat 64 arch.raPush =
      s.m.regs arch.spReg := BitVec.sub_add_cancel _ _
  have hfr' : t.frames = ⟨s.func, s.m.pc + 1,
      s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush⟩ :: s.frames := hfr
  -- a caller-level root is at the same location seen from the callee
  have loc : ∀ i x, x ∈ rowAt prog s i → i ≤ s.frames.length →
      lvlLoc arch prog t 1 i x = lvlLoc arch prog s 0 i x := by
    intro i x hx hi
    cases i with
    | zero =>
      have hl : lvlLoc arch prog t 1 0 x = frameLoc arch prog t 0
          (s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush + BitVec.ofNat 64 arch.raPush) x := by
        simp [lvlLoc, hfr']
      have hs : lvlLoc arch prog s 0 0 x = FLoc.at (s.m.regs arch.spReg) x := by simp [lvlLoc]
      rw [hl, hs]
      rcases frameLoc_zero (prog := prog) (t := t) hback x with h | ⟨_, _, _, _, he, _⟩
      · exact h
      · rw [ten] at he; cases he
    | succ j =>
      have hlt : j < s.frames.length := by omega
      obtain ⟨fr, hj⟩ : ∃ fr, s.frames[j]? = some fr := ⟨_, List.getElem?_eq_getElem hlt⟩
      have hl : lvlLoc arch prog t 1 (j + 1) x = frameLoc arch prog t (j + 1)
          (fr.sp + BitVec.ofNat 64 arch.raPush) x := by
        simp [lvlLoc, hfr', hj]
      have hs : lvlLoc arch prog s 0 (j + 1) x = frameLoc arch prog s j
          (fr.sp + BitVec.ofNat 64 arch.raPush) x := by
        simp [lvlLoc, hj]
      rw [hl, hs]
      rcases frameLoc_succ (prog := prog) (t := t) hfr' sen hback j
        (fr.sp + BitVec.ofNat 64 arch.raPush) x with h | ⟨_, _, _, _, he, _, _⟩
      · exact h
      · rw [ten] at he; cases he
  -- a register location of a root is that root's register
  have regLoc : ∀ i x r, i ≤ s.frames.length → lvlLoc arch prog s 0 i x = .reg r → x = .reg r := by
    intro i x r hi h
    cases x with
    | slot off =>
      cases i with
      | zero => simp [lvlLoc, FLoc.at] at h
      | succ j => simp [lvlLoc, frameLoc] at h
    | reg q =>
      cases i with
      | zero => simpa [lvlLoc, FLoc.at] using h
      | succ j =>
        rw [lvlLoc, if_neg (by omega)] at h
        simp only [frameLoc] at h
        split at h
        · cases h
        · cases h; rfl
  have rd : ∀ i x, x ∈ rowAt prog s i → i ≤ s.frames.length →
      t.read (lvlLoc arch prog t 1 i x) = s.read (lvlLoc arch prog s 0 i x) := by
    intro i x hx hi
    rw [loc i x hx hi]
    cases hl : lvlLoc arch prog s 0 i x with
    | slot b => simpa [State.read] using slots i x b hi hx hl
    | reg r =>
      have := regLoc i x r hi hl
      subst this
      simpa [State.read] using regs r (.inr (.inr ⟨i, hx⟩))
  refine ⟨regs _ (.inr (.inl rfl)), by rw [hproc], fun a ha h8 => .inl (stack a ha h8),
    fun i x v hi hx h => ?_, ?_, fun r hr _ => ?_, slim⟩
  · rw [hv, rd i x hx hi]; exact h
  · rw [hv, hproc]
    exact ⟨wordsKeep_refl _ _, wordsKeep_refl _ _, wordsKeep_refl _ _, wordsKeep_refl _ _⟩
  · rw [← regs r (.inl hr)]
    simp [homeCsr, frameLoc, youngerFrames, ten, State.read]

/-- Two words apart, neither wrapping around the address space, are far. -/
theorem far_of_apart {a b : BitVec 64} (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64)
    (h : b.toNat + 8 ≤ a.toNat ∨ a.toNat + 8 ≤ b.toNat) :
    Far b a := by
  unfold Far
  rw [BitVec.toNat_sub]
  have := a.isLt
  have := b.isLt
  constructor <;> omega

/-- **`CallFunc` keeps the caller.** The return address goes to the word below SP, apart from the
young generation, the `ctx` words (`sep`) and the caller's live stack; `slotsIn`: every slot root of
the caller's levels lies in that stack (the certificate's frame layout). `regsOk`: the registers
the caller needs back are none the call changes. -/
theorem kept_callFunc {s : State W} {f : Nat} {m' : MState} (sen : FrameUp arch prog s)
    (sep : Separated arch abi s)
    (push : arch.raReg = none → arch.raPush = 8)
    (room : s.stackLo.toNat + arch.raPush ≤ (s.m.regs arch.spReg).toNat)
    (top : (s.m.regs arch.spReg).toNat ≤ s.stackTop.toNat)
    (post : CallPost arch (prog.retAddr s.func (s.m.pc + 1)) s.m (prog.consts f) m')
    (regsOk : ∀ r, (r ∈ arch.csrs ∨ r = arch.ctxReg ∨ r = arch.heapReg ∨
        ∃ i, FLoc.reg r ∈ rowAt prog s i) →
      r ∉ arch.havoc ∧ r ≠ arch.spReg ∧ arch.raReg ≠ some r)
    (slotsIn : ∀ i x b, i ≤ s.frames.length → x ∈ rowAt prog s i →
      lvlLoc arch prog s 0 i x = .slot b → InStack arch s b.toNat) :
    Kept arch abi prog s { s with
      m := m', func := f, entered := false,
      frames := ⟨s.func, s.m.pc + 1, m'.regs arch.spReg⟩ :: s.frames } := by
  obtain ⟨hsp, hmem, hregs, -⟩ := post
  have hreg : ∀ r, (r ∈ arch.csrs ∨ r = arch.ctxReg ∨ r = arch.heapReg ∨
      ∃ i, FLoc.reg r ∈ rowAt prog s i) → m'.regs r = s.m.regs r := fun r h =>
    let ⟨a, b, c⟩ := regsOk r h; hregs r a b c
  obtain ⟨hh, hy, hc, -⟩ := sep
  -- a word apart from `[SP - 8, SP)` is kept
  have keep : ∀ b : BitVec 64, b.toNat + 8 ≤ 2 ^ 64 → (b.toNat + 8 ≤ s.stackLo.toNat ∨
      (s.m.regs arch.spReg).toNat ≤ b.toNat) → m'.mem.read64 b = s.m.mem.read64 b := by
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
  have hlim : ctxWord abi { s with
      m := m', func := f, entered := false,
      frames := ⟨s.func, s.m.pc + 1, m'.regs arch.spReg⟩ :: s.frames } .stackLimit =
      ctxWord abi s .stackLimit := by
    refine keep _ (hc .stackLimit trivial).1 ?_
    rcases (hc .stackLimit trivial).2.2 with h | h
    · exact .inl h
    · exact .inr (le_trans top h)
  refine kept_of_edge (by simp [frameOf, hsp]) rfl hsp sen rfl
    (fun r h => hreg r (h.elim .inl fun h => .inr (h.elim .inl fun h => .inr (.inr h)))) ?_
    (fun a ha _ => ?_) (fun i x b hi hx hl => ?_) (fun h => ?_) ⟨rfl, rfl⟩
  · cases hr : arch.raReg with
    | some r =>
      rw [hr] at hmem
      exact heapView_congr hmem.2 rfl (hreg _ (.inr (.inr (.inl rfl))))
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
      refine heapView_write_outside hmem rfl (hreg _ (.inr (.inr (.inl rfl)))) (by omega) ?_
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
