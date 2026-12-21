/-
# R10 witness: `AbiOk` holds for the real `ProcessCtx` layout

`abiReal` (defined in `Sim/MachToIsa/AbiReal.lean`, a module without the F0 dependencies, so that
the top theorems can name it) is `beamc_core::abi`'s frozen `#[repr(C)] ProcessCtx` layout (`crates/beamc-core/src/abi.rs`,
cited per field), and `abiOk_real` shows that the template lemmas' ABI premise `AbiOk` holds of it.
Before `CtxReal` (`MachEv.lean`), `AbiOk` quantified over every `CtxField.xReg i` and no layout
could satisfy it; the x registers from `xRegs` on live in `ctx.x_extra` (`Proc.xExtra`).

Modelled, not the runtime's (not used by `AbiOk`): `traceRepr` (the erased trace only; the trace
decoding is opaque in Lean, R-RT-Raise).
-/
import BeamcProofs.Sim.F0.Moves
import BeamcProofs.Sim.MachToIsa.AbiReal

namespace BeamcProofs.Sim.F0.AbiWitness

open BeamcProofs.Spec MachEv BeamcProofs.Sim.F0

/-- **R10 witness.** The real `ProcessCtx` layout satisfies `AbiOk`. -/
theorem abiOk_real : AbiOk abiReal where
  apart f g hne hf hg := by
    cases f <;> cases g <;> simp_all [abiReal, CtxReal] <;> omega
  small f hf := by
    cases f <;> simp_all [abiReal, CtxReal] <;> omega
  noClassZero := rfl
  xExtraOff := rfl
  xMaxSmall := by simp [abiReal]

end BeamcProofs.Sim.F0.AbiWitness
