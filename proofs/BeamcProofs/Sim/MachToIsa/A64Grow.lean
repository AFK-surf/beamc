/-
`EncodedEvA64` (the AArch64 `MachEv` byte-fact markers) and a `CodeAt` helper. `GrowStack` has no
lemma here: production `encode_function` never runs `emit_op`'s `GrowStack` arm
(`aarch64.rs:1306-1318` sends it to a shared setup stub, B2's `grow` row).
-/
import BeamcProofs.Sim.MachToIsa.A64Frame

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec.Mach

/-! ## Single steps relative to a base register -/

theorem codeAt_head1 {code : List Std.U8} {p : Nat} {w : BitVec 32} {ws : List (BitVec 32)}
    (h : CodeAt code p (w :: ws)) : CodeAt code p [w] :=
  (codeAt_append (ws1 := [w]) (ws2 := ws) h).1

/-- `MachEv` (G1) ops whose production bytes have their ISA-level facts here: `a64_emit_frameEnter`, `a64_emit_frameExit`, `a64_emit_ret`, `a64_emit_trap` + `brk0_no_step` (`Trap.lean`).
Read by `top-obligations.sh`; the call ops' lemmas are in `A64Call.lean` / `A64CallEv.lean` (V1.5).
`CallRt` reaches the ISA as a `CallFunc` to its native thunk (`aarch64.rs:1397-1401`,
`native::runtime_call`), so its facts are the `CallFunc` ones; `GrowStack`'s are on its production
path (`A64GrowMachEv`, V1.6b; see the file header). -/
def EncodedEvA64 : beamc_core.mach.MachOp → Prop
  | .FrameEnter _ | .FrameExit _ | .Ret | .Trap | .GrowStack _ => True
  | .CallFunc _ _ | .CallInd _ _ | .TailJmpFunc _ | .TailJmpInd _ | .CallRt _ _ => True
  | _ => False

end BeamcProofs.Sim
