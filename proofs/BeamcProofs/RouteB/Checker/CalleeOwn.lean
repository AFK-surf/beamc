import BeamcProofs.RouteB.Checker.CalleeEntry

/-!
# A silent step in the callee keeps the caller (`CalleeRun.Kept`; LV)

A silent walk step of the callee writes its own frame, below the entry SP, and its own allocation:
the caller's live stack is as it was, the heap view only grows, and the process is untouched. That is all `Kept` asks. A
runtime call in the callee is an inner call (`rowSat_callBack` and P1's `kept_call`), not a silent step.
-/

namespace BeamcProofs.RouteB.Checker.CalleeOwn

open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.RouteB.Checker.CallContract
open BeamcProofs.RouteB.Checker.Callee
open BeamcProofs.RouteB.Checker.CalleeRun

variable {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}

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
    (slotsIn : ∀ i x b, i ≤ s.frames.length → x ∈ rowAt prog s i →
      lvlLoc arch prog s 0 i x = .slot b → InStack arch s b.toNat)
    (slim : StackLim abi t t') (lims : t'.stackTop = t.stackTop ∧ t'.stackLo = t.stackLo) :
    Kept arch abi prog s t' := by
  refine ⟨frames.trans k.frames, ctx.trans k.ctx, by rw [proc]; exact k.ctxAddr, fun a ha h8 => ?_,
    fun i x v b hi hx hl h => ?_, ?_, stackLim_trans k.slim slim, lims.1.trans k.lims.1, lims.2.trans k.lims.2⟩
  · have hlt : a < 2 ^ 64 := by have := s.stackTop.isLt; have := ha.2; omega
    have e : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    rw [above (BitVec.ofNat 64 a) (by rw [e]; exact ha.1) (by rw [e]; exact ha.2)]
    exact k.stack a ha h8
  · have hin := slotsIn i x b hi hx hl
    rw [above b hin.1 hin.2]
    exact (k.roots i x v b hi hx hl h).mono view
  · rw [proc]
    exact ⟨wordsKeep_le k.procs.1 view, wordsKeep_le k.procs.2.1 view, wordsKeep_le k.procs.2.2.1 view,
      wordsKeep_le k.procs.2.2.2 view⟩

end BeamcProofs.RouteB.Checker.CalleeOwn
