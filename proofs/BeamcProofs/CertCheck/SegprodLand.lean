import BeamcProofs.CertCheck.CutHopTgt
import BeamcProofs.Sim.F0.CertPinned

/-!
# `CallLand` for local ops, machine side (SEGPROD, P4)

`CallLand` (`CutHopTgt`) is needed at silent walk steps only (`Hop.tgt`), whose kinds are `Float`,
`Stutter` and `Join`: every call op (`CallFunc`, `CallRt`, `CallInd`) pushes a `Barrier`, an
`End` or a `Gc`, all walk events. So the call `c` of a silent step is a local op (`MachStep`, the
`localOp` edge) or a frame op (`FrameEnter` / `FrameExit`). This file has the local-op half:

* `machStep_pc_succ`: a local step at an op other than `Jmp` / `Jcc` moves the pc to the next op;
* the pinned registers (SP, `ctx`) are kept by `CertPinned.machStep_keeps` (cert check 62).
-/

namespace BeamcProofs.CertCheck.SegprodLand

open BeamcProofs.Sim

/-- **A local step off the jumps moves the pc to the next op.** -/
theorem machStep_pc_succ {ops : List BeamcCore.Mach.mach.MachOp} {m m' : MState}
    (h : MachStep ops m m') (nj : ∀ l, ops[m.pc]? ≠ some (.Jmp l))
    (nc : ∀ c l, ops[m.pc]? ≠ some (.Jcc c l)) : m'.pc = m.pc + 1 := by
  cases h with
  | jmp hop _ => exact absurd hop (nj _)
  | jccTaken hop _ _ => exact absurd hop (nc _ _)
  | jccNot hop _ => exact absurd hop (nc _ _)
  | _ =>
    simp only [MState.adv, MState.alu_pc, MState.shift_pc, MState.floatNeg_pc, MState.fcmp,
      MState.setFlags, MState.set, MState.mulOvf, MState.load64, MState.store64, MState.divRem]

end BeamcProofs.CertCheck.SegprodLand
