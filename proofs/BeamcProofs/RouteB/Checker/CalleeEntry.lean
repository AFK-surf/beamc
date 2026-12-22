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
    (sen : s.entered = true) (hproc : t.proc = s.proc)
    (regs : ∀ r, (r ∈ arch.csrs ∨ r = arch.ctxReg ∨ ∃ i, FLoc.reg r ∈ rowAt prog s i) →
      t.m.regs r = s.m.regs r)
    (hv : heapView arch prog t = heapView arch prog s)
    (stack : ∀ a, InStack arch s a → a % 8 = 0 →
      t.m.mem.read64 (BitVec.ofNat 64 a) = s.m.mem.read64 (BitVec.ofNat 64 a))
    (slots : ∀ i x b, i ≤ s.frames.length → x ∈ rowAt prog s i →
      lvlLoc arch prog s 0 i x = .slot b → t.m.mem.read64 b = s.m.mem.read64 b)
    (slim : StackLim abi s t) : Kept arch abi prog s t := by
  have hup : upOf arch s t = false := by simp [upOf, hsp]
  have hview : frameView (upOf arch s t) t = t := by
    rw [hup]
    cases t
    simp only at ten
    subst ten
    rfl
  refine ⟨hfr, ?_⟩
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

end BeamcProofs.RouteB.Checker.CalleeEntry
