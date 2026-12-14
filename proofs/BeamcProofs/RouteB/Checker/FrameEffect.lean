import BeamcProofs.RouteB.Checker.FrameStep

/-!
# `StepEffect` of `FrameEnter` / `FrameExit` (E2 T5, L1 12-14)

The segment step the producer (`mach_verify::segprod`, V1b `b97c6eb1`) emits for a nonzero frame
op, and what the machine does (`FrameEnterPost` / `FrameExitPost`, LV's `FrameStep`):

* `FrameEnter f`: `Flags := NONE`, then every word `w` of the new frame, from `w = 0`, written at
  `SP' + 8w` (`SP' = SP - f`): a saved CSR's slot holds `in_reg(saved[k])`, any other word
  `NONE`. The machine stores the saved CSRs in their slots and leaves the other frame bytes
  unconstrained, so the step's memory is the frame's words read back from the machine after it.
* `FrameExit f`: `Flags := NONE`, then `saved[k] := in_mem(SP + slot k, 8)`: the machine reloads
  each saved CSR from its slot and keeps the memory.

SP (and `ctx`) are not the step's registers: their words are the walk's `Pins` (P1 12-14 04:54:
`StepEffect.regK` excludes SP and `ctx`). Until V2 moves `regK` there, the conclusion is
`StepEffectPinned`, `StepEffect` with that `regK`; at the rebase it is `StepEffect` itself.

AArch64's link-register slot is not among the producer's writes: the lemmas take `arch.lr = none`
(x86-64).
-/

namespace BeamcProofs.RouteB.Checker.FrameEffect

open Aeneas.Std
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.RouteB.Checker.MachStepEffect
open BeamcProofs.RouteB.Checker.FrameStep

/-- `StepEffect` with `regK` short of SP and `ctx` (P1 12-14 04:54; V2 moves `StepEffect.regK` to
this form, and this structure goes). -/
structure StepEffectPinned (A : WArena) (E : WEnv) (R R' : Reads) (ws : List SegWrite)
    (spR ctxR : Nat) : Prop where
  regW : ∀ r i, LastWrite ws (.Reg r) i → ∀ ρ, PathVal A E ρ → R'.reg r.val = evalW A E ρ R (i + 1) i
  regK : ∀ r, r.val ≠ spR → r.val ≠ ctxR → NoWrite ws (.Reg r) → R'.reg r.val = R.reg r.val
  flagsW : ∀ i, LastWrite ws .Flags i → FlagsW A E R i R'
  flagsK : NoWrite ws .Flags → R'.flagState = R.flagState
  mem : ∀ ρ, PathVal A E ρ → ∃ vs : List (BitVec 64), vs.length = (memW ws).length ∧
    (∀ k (hk : k < (memW ws).length) (hv : k < vs.length), ((memW ws)[k]).2.val ≠ noneIdx →
      vs[k] = evalW A E ρ R (((memW ws)[k]).2.val + 1) ((memW ws)[k]).2.val) ∧
    R'.mem = ((memW ws).zip vs).foldl
      (fun m p => m.write64 (evalW A E ρ R (p.1.1.val + 1) p.1.1.val) p.2) R.mem

/-- The frame words a `FrameEnter` writes: word `w` at node `a w`, value node `v w`. -/
def frameWrites (a v : Nat → U32) (n : Nat) : List SegWrite :=
  (List.range n).map fun w => ⟨.Mem (a w) 8#u8, v w⟩

/-- The CSR reloads a `FrameExit` writes: register `r k` from node `x k`. -/
def reloadWrites (r x : Nat → U32) (n : Nat) : List SegWrite :=
  (List.range n).map fun k => ⟨.Reg (r k), x k⟩

theorem memW_frame (f : U32) (a v : Nat → U32) (n : Nat) :
    memW (⟨.Flags, f⟩ :: frameWrites a v n) = (List.range n).map fun w => (a w, v w) := by
  simp only [memW, frameWrites, List.filterMap_cons, List.filterMap_map]
  rw [← List.filterMap_eq_map]
  rfl

theorem memW_reload (f : U32) (r x : Nat → U32) (n : Nat) :
    memW (⟨.Flags, f⟩ :: reloadWrites r x n) = [] := by
  simp only [memW, reloadWrites, List.filterMap_cons, List.filterMap_map]
  rw [List.filterMap_eq_nil_iff]
  intro _ _
  rfl

/-- A flags write of `NONE` first, and no later flags write: no last flags write. -/
theorem no_lastFlags {f : U32} (hf : f.val = noneIdx) {rest : List SegWrite}
    (noFlags : ∀ w ∈ rest, w.loc ≠ .Flags) {i : Nat} :
    ¬ LastWrite (⟨.Flags, f⟩ :: rest) .Flags i := by
  rintro ⟨k, hk, hl, hv, hn, -⟩
  cases k with
  | zero => exact hn (by simpa [hf] using hv.symm)
  | succ k =>
    simp only [List.getElem_cons_succ] at hl
    exact noFlags _ (List.getElem_mem _) hl

/-- The `NONE` flags write makes `NoWrite … .Flags` false. -/
theorem flags_written {f : U32} {rest : List SegWrite} :
    ¬ NoWrite (⟨.Flags, f⟩ :: rest) .Flags :=
  fun h => h _ (List.mem_cons_self ..) rfl

/-! ## `FrameEnter` -/

/-- **T5, `FrameEnter frame`.** The step's writes are `Flags := NONE` and the frame's words (the
saved CSRs' slots hold their registers before the step, the other words `NONE`), at `SP' + 8w`. -/
theorem frameEnter_effect {A : WArena} {E : WEnv} {arch : Arch} {saved : List Nat} {frame : Nat}
    {m m' : MState} (post : FrameEnterPost arch saved frame m m') (aligned : frame % 8 = 0)
    (fits : frame ≤ 2 ^ 64) {f : U32} (hf : f.val = noneIdx) {a v : Nat → U32}
    (addr : ∀ w, w < frame / 8 → ∀ ρ, PathVal A E ρ →
      evalW A E ρ (Reads.ofState m) ((a w).val + 1) (a w).val =
        m.regs arch.spReg - BitVec.ofNat 64 frame + BitVec.ofNat 64 (8 * w))
    (vals : ∀ w, w < frame / 8 → (v w).val ≠ noneIdx →
      ∃ k, ∃ hk : k < saved.length, arch.csrSaveSlotOffset frame saved.length k = 8 * w ∧
        Writes A E (Reads.ofState m) (v w) (m.regs saved[k]))
    (ctxR : Nat) :
    StepEffectPinned A E (Reads.ofState m) (Reads.ofState m')
      (⟨.Flags, f⟩ :: frameWrites a v (frame / 8)) arch.spReg ctxR where
  regW r i h := by
    obtain ⟨k, hk, hl, -⟩ := h
    cases k with
    | zero => cases hl
    | succ k =>
      simp only [frameWrites, List.getElem_cons_succ, List.getElem_map] at hl
      cases hl
  regK r hsp _ _ := by
    obtain ⟨-, keep, -⟩ := frameEnter_regs post
    exact keep _ hsp
  flagsW i h := absurd h (no_lastFlags hf (by
    intro w hw
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hw
    simp))
  flagsK h := absurd h flags_written
  mem ρ pv := by
    refine ⟨(List.range (frame / 8)).map fun w => m'.mem.read64
      (m.regs arch.spReg - BitVec.ofNat 64 frame + BitVec.ofNat 64 (8 * w)), ?_, ?_, ?_⟩
    · rw [memW_frame, List.length_map, List.length_map]
    · intro k hk hv hne
      simp only [memW_frame, List.length_map, List.length_range] at hk
      simp only [memW_frame, List.getElem_map, List.getElem_range] at hne ⊢
      obtain ⟨j, hj, offset, writes⟩ := vals k hk hne
      rw [writes.eval pv, ← offset, frameEnter_slot post j hj]
    · rw [memW_frame, List.zip_map', List.foldl_map]
      simp only [ofState_mem]
      refine (frameEnter_mem post aligned fits).symm.trans (List.foldl_ext _ _ _ fun X w hw => ?_)
      rw [addr w (List.mem_range.mp hw) ρ pv]

/-! ## `FrameExit` -/

/-- **T5, `FrameExit frame`.** The step's writes are `Flags := NONE` and the saved CSRs' reloads,
`saved[k] := in_mem(SP + slot k, 8)`. -/
theorem frameExit_effect {A : WArena} {E : WEnv} {arch : Arch} {saved : List Nat} {frame : Nat}
    {m m' : MState} (post : FrameExitPost arch saved frame m m') (noLr : arch.lr = none)
    {f : U32} (hf : f.val = noneIdx) {r x : Nat → U32}
    (regs : ∀ k (hk : k < saved.length), (r k).val = saved[k])
    (vals : ∀ k (hk : k < saved.length), Writes A E (Reads.ofState m) (x k)
      (m.mem.read64 (m.regs arch.spReg +
        BitVec.ofNat 64 (arch.csrSaveSlotOffset frame saved.length k))))
    (ctxR : Nat) :
    StepEffectPinned A E (Reads.ofState m) (Reads.ofState m')
      (⟨.Flags, f⟩ :: reloadWrites r x saved.length) arch.spReg ctxR where
  regW r' i h ρ pv := by
    obtain ⟨-, reload, -⟩ := frameExit_regs post
    obtain ⟨k, hk, hl, hv, -, later⟩ := h
    cases k with
    | zero => cases hl
    | succ k =>
      simp only [reloadWrites, List.length_cons, List.length_map, List.length_range] at hk
      have hk' : k < saved.length := by omega
      simp only [reloadWrites, List.getElem_cons_succ, List.getElem_map, List.getElem_range] at hl hv
      cases hl
      rw [ofState_reg, regs k hk', reload k hk', ← hv, (vals k hk').eval pv]
  regK r' hsp _ h := by
    obtain ⟨-, -, -, keep, -⟩ := post
    refine keep _ hsp ?_ (by intro lr slot e; rw [noLr] at e; cases e)
    intro mem
    obtain ⟨k, hk, hkr⟩ := List.getElem_of_mem mem
    apply h ⟨.Reg (r k), x k⟩ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))
    show BeamcCore.CertCheck.opt_verify.seg.Loc.Reg (r k) = .Reg r'
    rw [show r k = r' from UScalar.eq_of_val_eq (by rw [regs k hk, hkr])]
  flagsW i h := absurd h (no_lastFlags hf (by
    intro w hw
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hw
    simp))
  flagsK h := absurd h flags_written
  mem ρ _ := by
    obtain ⟨-, -, -, -, same, -⟩ := post
    refine ⟨[], by simp [memW_reload], by simp [memW_reload], ?_⟩
    simp [memW_reload, same]

/-! ## The pinned registers (`Pins`): SP and `ctx` -/

/-- `FrameEnter frame`: SP drops by `frame`; `ctx` (any register but SP) is kept. -/
theorem frameEnter_pins {arch : Arch} {saved : List Nat} {frame : Nat} {m m' : MState}
    (post : FrameEnterPost arch saved frame m m') (ctxR : Nat) (ctxNotSp : ctxR ≠ arch.spReg) :
    m'.regs arch.spReg = m.regs arch.spReg - BitVec.ofNat 64 frame ∧ m'.regs ctxR = m.regs ctxR :=
  ⟨(frameEnter_regs post).1, (frameEnter_regs post).2.1 _ ctxNotSp⟩

/-- `FrameExit frame`: SP rises by `frame`; `ctx` (not a saved CSR) is kept. -/
theorem frameExit_pins {arch : Arch} {saved : List Nat} {frame : Nat} {m m' : MState}
    (post : FrameExitPost arch saved frame m m') (noLr : arch.lr = none) (ctxR : Nat)
    (ctxNotSp : ctxR ≠ arch.spReg) (ctxNotSaved : ctxR ∉ saved) :
    m'.regs arch.spReg = m.regs arch.spReg + BitVec.ofNat 64 frame ∧ m'.regs ctxR = m.regs ctxR := by
  obtain ⟨sp, -, -, keep, -⟩ := post
  exact ⟨sp, keep _ ctxNotSp ctxNotSaved (by intro lr slot e; rw [noLr] at e; cases e)⟩

end BeamcProofs.RouteB.Checker.FrameEffect
