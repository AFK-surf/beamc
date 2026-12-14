import BeamcProofs.Sim.MachEv

/-!
# A collection that moves nothing is `Relocated` (P1 12-14 01:27, for T6)

The walk's `Gc` step runs whether or not the machine entered the collector stub; on the hot path
that did not enter it the state is unchanged, so the step needs `Relocated s s`: every root keeps
its word and its view, every process part keeps its words. (The walk's own epoch still advances,
with the new epoch's memory equal to the old one; that is the walk's, not `MachEv`'s.)
-/

namespace BeamcProofs.Sim.MachEv

variable {W : Type}

/-- A word list keeps its words under the same view. -/
theorem WordsKeep.refl (h : HeapView) (ws : List (BitVec 64)) : WordsKeep h h ws ws :=
  ⟨le_refl _, fun _ w _ hw hr => ⟨w, hw, hr⟩⟩

/-- A prefix of a word list keeps its words in the list under the same view. -/
theorem WordsKeep.take (h : HeapView) (ws : List (BitVec 64)) (n : Nat) :
    WordsKeep h h (ws.take n) ws := by
  refine ⟨by rw [List.length_take]; omega, fun i w v hw hr => ⟨w, ?_, hr⟩⟩
  rw [List.getElem?_take] at hw
  split at hw
  · exact hw
  · cases hw

/-- **`Relocated s s`**: a collection that moves nothing (roots and heap unchanged). -/
theorem Relocated.refl (arch : Arch) (abi : Abi) (prog : Prog) (k liveX : Nat) (s : State W)
    (written : CtxField → Bool) : Relocated arch abi prog k liveX s s written :=
  ⟨fun _ _ _ hv => hv, WordsKeep.refl _ _, WordsKeep.refl _ _, WordsKeep.refl _ _,
    WordsKeep.refl _ _, WordsKeep.take _ _ _⟩

end BeamcProofs.Sim.MachEv
