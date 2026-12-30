import BeamcProofs.CertCheck.StructProg

/-!
# CUT-STRUCT-UNCHECKED: the program facts, for any program with the selected functions (V1b)

`ProgStruct`'s program facts (`StructProg`) ask for `ProgIn mach P`: ops, frames, masks and rows of
`P` are `mach`'s. The native hop's structure (`Top/SelFactsX86.lean`) states each field from less: only
`P.funcs`, only the frame sizes and masks, or `MfIn` in range. Every field is a property of the parts it
names, so it is proved for `withMach mach P` (which is `ProgIn`) and carried back.
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.CertCheck.StructProg

open beamc_core BeamcProofs.Spec
open BeamcCore.Opt
open BeamcProofs.Sim BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.CertCheck BeamcProofs.Sim.F0.CertBridge
open MachEv MachRel
open BeamcProofs.Top (FrameDepth PinnedSafe)

/-- `P` with the selected functions' ops, frames, masks and rows. -/
def withMach (mach : BeamcCore.Mach.mach.PhysMachProgram) (P : Prog) : Prog :=
  { P with
    funcs := mach.functions.val.map (·.ops.val)
    frameSize := fun g => ((mach.functions.val[g]?).map (·.frame_size.val)).getD 0
    savedCsrMask := fun g => ((mach.functions.val[g]?).map (·.saved_csr_mask.val)).getD 0
    stackRoots := fun g k => (mach.functions.val[g]?).bind fun mf => rootsAfterMf Arch.x86.csrs mf k }

theorem rootsAfterMf_mem {csrs : List Nat} {mf : BeamcCore.Mach.mach.PhysMachFunction} {k : Nat}
    {rs : List FLoc} (h : rootsAfterMf csrs mf k = some rs) :
    rs ∈ mf.safepoints.val.map (fun s => s.roots.val.filterMap (rootAbs csrs)) := by
  unfold rootsAfterMf at h
  by_cases hk : k = 0
  · simp [hk] at h
  · simp only [hk, if_false] at h
    split at h <;> first
      | exact List.mem_of_getElem? h
      | (split at h <;> first | cases h | exact List.mem_of_getElem? h)
      | (simp at h)

theorem progIn_withMach (mach : BeamcCore.Mach.mach.PhysMachProgram) (P : Prog) :
    ProgIn mach (withMach mach P) where
  mfIn g hg := by
    have hf : mach.functions.val[g]? = some mach.functions.val[g] := List.getElem?_eq_getElem hg
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show (mach.functions.val.map (·.ops.val))[g]? = _
      rw [List.getElem?_map, hf]; rfl
    · show ((mach.functions.val[g]?).map (·.frame_size.val)).getD 0 = _
      rw [hf]; rfl
    · show ((mach.functions.val[g]?).map (·.saved_csr_mask.val)).getD 0 = _
      rw [hf]; rfl
    · intro k rs h
      show (mach.functions.val[g]?).bind _ = some rs
      rw [hf]; exact h
    · intro k rs h
      change (mach.functions.val[g]?).bind _ = some rs at h
      rw [hf] at h
      exact rootsAfterMf_mem h
  funcs g ops h := by
    change (mach.functions.val.map (·.ops.val))[g]? = some ops at h
    have := (List.getElem?_eq_some_iff.mp h).1
    rwa [List.length_map] at this
  frame0 g hg := by
    show ((mach.functions.val[g]?).map (·.frame_size.val)).getD 0 = 0
    rw [List.getElem?_eq_none hg]; rfl
  mask0 g hg := by
    show ((mach.functions.val[g]?).map (·.saved_csr_mask.val)).getD 0 = 0
    rw [List.getElem?_eq_none hg]; rfl
  roots0 g k hg := by
    show (mach.functions.val[g]?).bind _ = none
    rw [List.getElem?_eq_none hg]; rfl

theorem opAt_congr {P Q : Prog} (e : P.funcs = Q.funcs) (f k : Nat) : P.opAt f k = Q.opAt f k := by
  unfold Prog.opAt; rw [e]

/-- The depth table reads the ops only. -/
theorem frameDepth_congr {P Q : Prog} (e : P.funcs = Q.funcs) {dep : Nat → Nat → Bool}
    (D : FrameDepth P dep) : FrameDepth Q dep where
  entry := D.entry
  enter f k fr h := D.enter f k fr ((opAt_congr e f k).trans h)
  exit f k fr h := D.exit f k fr ((opAt_congr e f k).trans h)
  next f k op h := D.next f k op ((opAt_congr e f k).trans h)
  jmp f k l j ops h := D.jmp f k l j ops (by rw [e]; exact h)
  jcc f k c l j ops h := D.jcc f k c l j ops (by rw [e]; exact h)
  ret f k h := D.ret f k ((opAt_congr e f k).trans h)
  tailFunc f k g h := D.tailFunc f k g ((opAt_congr e f k).trans h)
  tailInd f k r h := D.tailInd f k r ((opAt_congr e f k).trans h)
  callFunc f k g n h := D.callFunc f k g n ((opAt_congr e f k).trans h)
  callInd f k r n h := D.callInd f k r n ((opAt_congr e f k).trans h)

section

variable {low : BeamcCore.Mach.lower_rt.LowProgram} {mach : BeamcCore.Mach.mach.PhysMachProgram}
  {P : Prog}

/-- `SelStructX86.depth`. -/
theorem ProgStruct.depth_of_funcs (h : ProgStruct low mach)
    (hf : P.funcs = mach.functions.val.map (·.ops.val)) : ∃ dep, FrameDepth P dep := by
  obtain ⟨dep, D, -⟩ := h.depth (progIn_withMach mach P)
  exact ⟨dep, frameDepth_congr (Q := P) hf.symm D⟩

/-- `SelStructX86.pinned`. -/
theorem ProgStruct.pinned_of_funcs (h : ProgStruct low mach)
    (hf : P.funcs = mach.functions.val.map (·.ops.val)) : PinnedSafe [4, 15] P :=
  fun f ops m m' fn st => h.pinnedSafe (progIn_withMach mach P) f ops m m'
    (by rw [hf] at fn; exact fn) st

/-- `SelStructX86.regLt`. -/
theorem ProgStruct.regLt_of_funcs (h : ProgStruct low mach)
    (hf : P.funcs = mach.functions.val.map (·.ops.val)) :
    ∀ f k r, (∃ n, P.opAt f k = some (.CallInd r n)) ∨ P.opAt f k = some (.TailJmpInd r) →
      r.val < 16 := by
  intro f k r hop
  rw [opAt_congr (Q := withMach mach P) hf] at hop
  exact h.regLt (progIn_withMach mach P) f k r hop

/-- `SelStructX86.frameFits`. -/
theorem ProgStruct.frameFits_of_frames (h : ProgStruct low mach)
    (hframe : ∀ g, P.frameSize g = ((mach.functions.val[g]?).map (·.frame_size.val)).getD 0)
    (hmask : ∀ g, P.savedCsrMask g = ((mach.functions.val[g]?).map (·.saved_csr_mask.val)).getD 0) :
    P.FrameFits Arch.x86 := by
  intro g
  have hg := h.frameFits (progIn_withMach mach P) g
  unfold Prog.saved at hg ⊢
  rw [hframe g, hmask g]
  exact hg

/-- The ops of an in-range function, on both programs. -/
theorem funcs_withMach
    (hin : ∀ g (hg : g < mach.functions.val.length), MfIn Arch.x86.csrs P g mach.functions.val[g])
    {f : Nat} (hf : f < mach.functions.val.length) :
    (withMach mach P).funcs[f]? = P.funcs[f]? :=
  ((progIn_withMach mach P).mfIn f hf).hops.trans (hin f hf).hops.symm

/-- `SelStructX86.frameOk`. -/
theorem ProgStruct.frameOk_of_mfIn (h : ProgStruct low mach)
    (hin : ∀ g (hg : g < mach.functions.val.length), MfIn Arch.x86.csrs P g mach.functions.val[g])
    (hP : ∀ g ops, P.funcs[g]? = some ops → g < mach.functions.val.length)
    {f k : Nat} {fr : U32}
    (hop : P.opAt f k = some (.FrameEnter fr) ∨ P.opAt f k = some (.FrameExit fr)) :
    fr.val ≠ 0 ∧ fr.val < 2 ^ 31 ∧
      8 * (savedCsrs Arch.x86.csrs (P.savedCsrMask f)).length ≤ fr.val ∧
      P.frameSize f = fr.val ∧ fr.val % 8 = 0 := by
  have hf : f < mach.functions.val.length := by
    rcases hop with e | e
    · obtain ⟨ops, hf, -⟩ := opAt_ops e; exact hP f ops hf
    · obtain ⟨ops, hf, -⟩ := opAt_ops e; exact hP f ops hf
  have mi := (progIn_withMach mach P).mfIn f hf
  have eo : (withMach mach P).opAt f k = P.opAt f k := by
    unfold Prog.opAt; rw [funcs_withMach hin hf]
  rw [← eo] at hop
  have r := h.frameOk (progIn_withMach mach P) hop
  rw [mi.mask, mi.frame] at r
  rw [(hin f hf).mask, (hin f hf).frame]
  exact r

/-- `SelStructX86.movesJump`. -/
theorem ProgStruct.movesJump_of_mfIn (h : ProgStruct low mach)
    (hin : ∀ g (hg : g < mach.functions.val.length), MfIn Arch.x86.csrs P g mach.functions.val[g])
    (hP : ∀ g ops, P.funcs[g]? = some ops → g < mach.functions.val.length)
    {f : Nat} {ops : List beamc_core.mach.MachOp} {k j : Nat} {l : U32}
    (hf : P.funcs[f]? = some ops)
    (hk : ops[k]? = some (.Jmp l) ∨ ∃ c, ops[k]? = some (.Jcc c l))
    (hj : ops[j]? = some (.Label l)) (hjk : j < k) :
    ∃ i op', j < i ∧ i < k ∧ ops[i]? = some op' ∧ isLabel op' = false :=
  h.movesJump (progIn_withMach mach P) ((funcs_withMach hin (hP f ops hf)).trans hf) hk hj hjk

end

end BeamcProofs.CertCheck.StructProg
