import BeamcProofs.CertCheck.MachSyms
import BeamcProofs.CertCheck.SegprodSound

/-! # `EnvSyms` from the walk's environment (`EFF-ENV-FIXED`; LV, for P4's `OpPrem.syms`) -/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.MachSyms

/-- **`SegprodSound.EnvSyms`** at a state whose function constants are `c` (`m.env = prog.consts f`),
from the walk's constants (`WalkEnv`). -/
theorem envSyms_of_machSyms {c tc} {E : BeamcProofs.SsaSym.W.WEnv} (h : (machSyms c tc).Of E)
    {m : BeamcProofs.Sim.MState} (hc : m.env = c) :
    BeamcProofs.CertCheck.SegprodSound.EnvSyms E m := by
  subst hc
  obtain ⟨-, -, h3, h4, h5, h6⟩ := h
  refine ⟨fun n => ?_, fun n => ?_, h3, fun n => ?_⟩
  · rw [h4]; show some (m.env.syms (.Literal (ofNat32 n.val))) = _; rw [ofNat32_val]
  · rw [h5]; show some (m.env.syms (.XEntry (ofNat32 n.val))) = _; rw [ofNat32_val]
  · rw [h6]; show some (m.env.prims (ofNat32 n.val)) = _; rw [ofNat32_val]

end BeamcProofs.CertCheck.MachSyms
