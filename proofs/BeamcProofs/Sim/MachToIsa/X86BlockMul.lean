import BeamcProofs.Sim.MachToIsa.X86BlockMemory

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs.X86

theorem x86_mul_ovf_block {bs : List Std.U8} {d r : Std.U8} (hd : d.val < 16) (hr : r.val < 16)
    (dec : decodeX86 (bs.map (·.bv)) = some (x86RegAlu .Mul (d.bv.setWidth 4) (r.bv.setWidth 4))) :
    BlockX86 bs (effOp (.MulOvf d r)) := by
  intro code s m hf h _
  refine ⟨_, x86_run_one hf dec ExecX86.aluRR, rfl, ?_, ?_, h.mem, ?_⟩
  · have hreg := x86_write_regs h d (m.regs d.val * m.regs r.val) hd
    simpa only [X86St.adv, X86St.alu, x86_reg4 d hd, x86_reg4 r hr, h.regs _ hd, h.regs _ hr,
      aluVal, effOp, MState.mulOvf] using hreg
  · simp [effOp, MState.mulOvf]
  · intro v hv
    have he : mulOverflow64 (m.regs d.val) (m.regs r.val) = v := Option.some.inj hv
    simpa only [X86St.adv, X86St.alu, x86AluFlags, x86_reg4 d hd, x86_reg4 r hr, h.regs _ hd,
      h.regs _ hr] using he

end BeamcProofs.Sim
