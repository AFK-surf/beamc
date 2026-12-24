import BeamcProofs.RouteB.Checker.CalleeEntry

/-!
# A silent step in the callee keeps the caller (`CalleeRun.Kept`; LV)

A silent walk step of the callee writes its own frame, below the entry SP, and its own allocation:
the caller's live stack is as it was, the heap view only grows, and the process is untouched. With
every root of the caller's levels in a stack slot (`noReg`: the certified images' root rows name no
register, P-RA-CSR) that is all `Kept` asks. A runtime call in the callee is an inner call
(`rowSat_callBack` and P1's `kept_call`), not a silent step.
-/

namespace BeamcProofs.RouteB.Checker.CalleeOwn

open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.RouteB.Checker.CallContract
open BeamcProofs.RouteB.Checker.Callee
open BeamcProofs.RouteB.Checker.CalleeRun

variable {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}

/-- **A caller level's slot root is at the same address seen from the callee.** -/
theorem slotLoc {s u : State W} (hfr : u.frames = frameOf arch s :: s.frames) {i off : Nat}
    (hi : i ≤ s.frames.length) :
    ∃ b, lvlLoc arch prog u 1 i (.slot off) = .slot b ∧
      lvlLoc arch prog s 0 i (.slot off) = .slot b := by
  cases i with
  | zero =>
    refine ⟨s.m.regs arch.spReg + BitVec.ofNat 64 off, ?_, ?_⟩
    · simp [lvlLoc, frameLoc, hfr, frameOf]
    · simp [lvlLoc, FLoc.at]
  | succ j =>
    have hlt : j < s.frames.length := by omega
    obtain ⟨fr, hj⟩ : ∃ fr, s.frames[j]? = some fr := ⟨_, List.getElem?_eq_getElem hlt⟩
    refine ⟨fr.sp + BitVec.ofNat 64 arch.raPush + BitVec.ofNat 64 off, ?_, ?_⟩
    · simp [lvlLoc, frameLoc, hfr, hj]
    · simp [lvlLoc, frameLoc, hj]

theorem wordsKeep_le {h h' h'' : HeapView} {a b : List (BitVec 64)} (k : WordsKeep h h' a b)
    (le : h'.Le h'') : WordsKeep h h'' a b :=
  ⟨k.1, fun i w v ha hr => let ⟨w', hb, hr'⟩ := k.2 i w v ha hr; ⟨w', hb, hr'.mono le⟩⟩

/-- **A silent step keeps what the callee has kept of its caller.** -/
theorem kept_silent {s t t' : State W} (k : Kept arch abi prog s t)
    (frames : t'.frames = t.frames) (proc : t'.proc = t.proc)
    (ctx : t'.m.regs arch.ctxReg = t.m.regs arch.ctxReg)
    (view : (heapView arch prog t).Le (heapView arch prog t'))
    (above : ∀ b : BitVec 64, (s.m.regs arch.spReg).toNat ≤ b.toNat →
      b.toNat + 8 ≤ s.stackTop.toNat → t'.m.mem.read64 b = t.m.mem.read64 b)
    (noReg : ∀ i r, FLoc.reg r ∉ rowAt prog s i)
    (slotsIn : ∀ i x b, i ≤ s.frames.length → x ∈ rowAt prog s i →
      lvlLoc arch prog s 0 i x = .slot b → InStack arch s b.toNat)
    (slim : StackLim abi t t') (lims : t'.stackTop = t.stackTop ∧ t'.stackLo = t.stackLo) :
    Kept arch abi prog s t' := by
  obtain ⟨hfr, sf, lm⟩ := k
  have hv : ∀ (b : Bool) (u : State W), heapView arch prog (frameView b u) = heapView arch prog u := by
    intro b u; cases b <;> rfl
  have hm : ∀ (b : Bool) (u : State W), (frameView b u).m = u.m := by
    intro b u; cases b <;> rfl
  have hp : ∀ (b : Bool) (u : State W), (frameView b u).proc = u.proc := by
    intro b u; cases b <;> rfl
  have hf : ∀ (b : Bool) (u : State W), (frameView b u).frames = u.frames := by
    intro b u; cases b <;> rfl
  refine ⟨frames.trans hfr, ⟨?_, ?_, fun a ha h8 => ?_, fun i x v hi hx h => ?_, ?_, ?_⟩,
    lims.1.trans lm.1, lims.2.trans lm.2⟩
  · rw [hm, ctx, ← hm (upOf arch s t)]; exact sf.ctx
  · rw [hp, proc, ← hp (upOf arch s t)]; exact sf.ctxAddr
  · have hlt : a < 2 ^ 64 := by have := s.stackTop.isLt; have := ha.2; omega
    have e : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have keep := above (BitVec.ofNat 64 a) (by rw [e]; exact ha.1) (by rw [e]; exact ha.2)
    have h0 := sf.stack a ha h8
    rw [hm] at h0 ⊢
    rw [keep]; exact h0
  · cases x with
    | reg r => exact absurd hx (noReg i r)
    | slot off =>
      obtain ⟨b, hb, hs⟩ := slotLoc (arch := arch) (prog := prog) (u := frameView (upOf arch s t) t)
        ((hf _ _).trans hfr) (off := off) hi
      obtain ⟨b', hb', hs'⟩ := slotLoc (arch := arch) (prog := prog)
        (u := frameView (upOf arch s t') t') ((hf _ _).trans (frames.trans hfr)) (off := off) hi
      rw [hs] at hs'
      cases hs'
      have h0 := sf.roots i _ v hi hx h
      rw [hb, hv] at h0
      rw [hb', hv]
      have hin := slotsIn i _ b hi hx hs
      simp only [State.read, hm] at h0 ⊢
      rw [above b hin.1 hin.2]
      exact h0.mono view
  · have h0 := sf.procs
    rw [hv, hp] at h0
    rw [hv, hp, proc]
    exact ⟨wordsKeep_le h0.1 view, wordsKeep_le h0.2.1 view, wordsKeep_le h0.2.2.1 view,
      wordsKeep_le h0.2.2.2 view⟩
  · have h1 : StackLim abi s t := by
      have h0 := sf.slim
      unfold StackLim at h0 ⊢
      cases hu : upOf arch s t <;> rw [hu] at h0 <;> exact h0
    have h2 := stackLim_trans h1 slim
    unfold StackLim at h2 ⊢
    cases hu : upOf arch s t' <;> exact h2

end BeamcProofs.RouteB.Checker.CalleeOwn
