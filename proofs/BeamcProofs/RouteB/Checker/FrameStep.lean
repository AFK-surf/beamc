import BeamcProofs.RouteB.Checker.FrameWords
import BeamcProofs.RouteB.Checker.MachStepEffect
import BeamcProofs.Sim.MachEv

/-!
# `FrameEnter` / `FrameExit`, the machine side (LV 12-14, E2 T5)

The memory and register facts `FrameEnterPost` / `FrameExitPost` give, in the shape the segment
step's writes need (segprod `b97c6eb1`): `FrameEnter` writes every word of the new frame (the saved
CSRs to their slots, the others `NONE`), `FrameExit` reloads the saved CSRs from their slots. The
`StepEffect` itself is assembled once V2's `pins` (SP / `ctx`) land.
-/

namespace BeamcProofs.RouteB.Checker.FrameStep

open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.RouteB.Checker.FrameWords

/-- **`FrameEnter`'s memory is its frame's words written back**: writing the `frame / 8` words of
the new frame, each read from the memory after the step, onto the memory before it gives the
memory after it. -/
theorem frameEnter_mem {arch : Arch} {saved : List Nat} {frame : Nat} {m m' : MState}
    (post : FrameEnterPost arch saved frame m m') (aligned : frame % 8 = 0) (fits : frame ≤ 2 ^ 64) :
    let sp' := m.regs arch.spReg - BitVec.ofNat 64 frame
    (List.range (frame / 8)).foldl (fun X k => X.write64 (sp' + BitVec.ofNat 64 (8 * k))
        (m'.mem.read64 (sp' + BitVec.ofNat 64 (8 * k)))) m.mem = m'.mem := by
  intro sp'
  obtain ⟨-, -, -, -, outside, -⟩ := post
  have words : 8 * (frame / 8) = frame := by omega
  exact foldl_write_words m.mem m'.mem sp' (frame / 8) (by omega)
    (fun a beyond => outside a (by rw [words] at beyond; exact Nat.not_lt.mpr beyond))

/-- `FrameEnter`'s saved slots hold the saved CSRs' values before the step. -/
theorem frameEnter_slot {arch : Arch} {saved : List Nat} {frame : Nat} {m m' : MState}
    (post : FrameEnterPost arch saved frame m m') (k : Nat) (hk : k < saved.length) :
    m'.mem.read64 (m.regs arch.spReg - BitVec.ofNat 64 frame +
      BitVec.ofNat 64 (arch.csrSaveSlotOffset frame saved.length k)) = m.regs saved[k] :=
  post.2.2.1 k hk

/-- `FrameEnter` keeps every register but SP and forgets the flags. -/
theorem frameEnter_regs {arch : Arch} {saved : List Nat} {frame : Nat} {m m' : MState}
    (post : FrameEnterPost arch saved frame m m') :
    m'.regs arch.spReg = m.regs arch.spReg - BitVec.ofNat 64 frame ∧
      (∀ r, r ≠ arch.spReg → m'.regs r = m.regs r) ∧
      m'.flags = none ∧ m'.mulOverflow = none ∧ m'.xflags = none :=
  ⟨post.1, post.2.1, post.2.2.2.2.2.2.2.1, post.2.2.2.2.2.2.2.2.1, post.2.2.2.2.2.2.2.2.2⟩

/-- `FrameExit` reloads each saved CSR from its slot, keeps the memory, raises SP and forgets the
flags. -/
theorem frameExit_regs {arch : Arch} {saved : List Nat} {frame : Nat} {m m' : MState}
    (post : FrameExitPost arch saved frame m m') :
    m'.regs arch.spReg = m.regs arch.spReg + BitVec.ofNat 64 frame ∧
      (∀ k (h : k < saved.length), m'.regs saved[k] =
        m.mem.read64 (m.regs arch.spReg + BitVec.ofNat 64 (arch.csrSaveSlotOffset frame saved.length k))) ∧
      m'.mem = m.mem ∧ m'.flags = none ∧ m'.mulOverflow = none ∧ m'.xflags = none :=
  ⟨post.1, post.2.1, post.2.2.2.2.1, post.2.2.2.2.2.2.2.1, post.2.2.2.2.2.2.2.2.1,
    post.2.2.2.2.2.2.2.2.2⟩

end BeamcProofs.RouteB.Checker.FrameStep
