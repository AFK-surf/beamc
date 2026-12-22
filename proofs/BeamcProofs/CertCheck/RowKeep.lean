import BeamcProofs.Sim.MachEv
import BeamcProofs.CertCheck.SegprodClobbers

/-!
# What a non-collecting row keeps (BAR-NC-KEEP, part B, P4)

`MachEv.RowSat` for a row that resumes at the next op and does not collect keeps the callee-saved
GPRs (`arch.csrs`), `ctx`, SP and the row's `regsKept` (`rowSat_keeps`). On x86-64 these are
rbx / rbp / r12 (`Arch.x86.csrs = [3, 5, 12]`, the producer's `X86_CSR`, `CsrX86`), r15 and r4:
the role registers `call_clobbers` leaves unwritten (`SegprodClobbers`), so a register the
barrier step does not write keeps its word across the call.
-/

namespace BeamcProofs.CertCheck.RowKeep

open BeamcProofs.Sim BeamcProofs.Sim.MachEv

variable {W : Type}

/-- **A non-collecting row that resumes at the next op keeps** the CSRs, `ctx`, SP and its
`regsKept`. -/
theorem rowSat_keeps {arch : Arch} {abi : Abi} {prog : Prog} {runtime : BeamcProofs.Spec.Runtime W}
    {signals : BeamcProofs.Spec.Runtime W → W → BeamcProofs.Spec.EntityId → List (Bool × BeamcProofs.Spec.FullVal) →
      Option BeamcProofs.Spec.FullVal → W → Prop}
    {row : AbiRow} {s s' : State W} {tr : BeamcProofs.Spec.Trace}
    (h : RowSat arch abi prog runtime signals row s tr s') (hres : row.resumes = .next)
    (hc : row.collects = false) (r : Nat)
    (hr : r ∈ arch.csrs ∨ r = arch.ctxReg ∨ r = arch.spReg ∨ r ∈ row.regsKept) :
    s'.m.regs r = s.m.regs r := by
  unfold RowSat at h
  obtain ⟨hm, -, -, -, -, -, -, -, -, hctx, hkept, -, -, hcol, -⟩ := h
  rw [hc] at hcol
  simp only [Bool.false_eq_true, ↓reduceIte] at hcol
  obtain ⟨hcsr, -⟩ := hcol
  rcases hr with hr | rfl | rfl | hr
  · exact hcsr r hr
  · exact hctx
  · rw [hres] at hm
    exact hm.2.2.2.2
  · exact hkept r hr

/-- x86-64's callee-saved GPRs are the producer's (`X86_CSR`). -/
theorem csr_x86 {r : Aeneas.Std.U32} (h : SegprodClobbers.CsrX86 r) : r.val ∈ Arch.x86.csrs := by
  rcases h with h | h | h <;> simp [Arch.x86, h]

end BeamcProofs.CertCheck.RowKeep
