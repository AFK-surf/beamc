/-
# R10 witness: `AbiOk` holds for the real `ProcessCtx` layout

`abiReal` is `beamc_core::abi`'s frozen `#[repr(C)] ProcessCtx` layout (`crates/beamc-core/src/abi.rs`,
cited per field), and `abiOk_real` shows that the template lemmas' ABI premise `AbiOk` holds of it.
Before `CtxReal` (`MachEv.lean`), `AbiOk` quantified over every `CtxField.xReg i` and no layout
could satisfy it; the x registers from `xRegs` on live in `ctx.x_extra` (`Proc.xExtra`).

Modelled, not the runtime's (not used by `AbiOk`): `traceRepr` (the erased trace only; the trace
decoding is opaque in Lean, R-RT-Raise).
-/
import BeamcProofs.Sim.F0.Moves

namespace BeamcProofs.Sim.F0.AbiWitness

open BeamcProofs.Spec MachEv BeamcProofs.Sim.F0

/-- The `ProcessCtx` layout of `crates/beamc-core/src/abi.rs`. -/
def abiReal : Abi where
  ctxOff
    | .heapTop => 0x00      -- abi.rs:95  CTX_OFF_HEAP_TOP
    | .heapLimit => 0x08    -- abi.rs:96  CTX_OFF_HEAP_LIMIT
    | .stackLimit => 0x10   -- abi.rs:97  CTX_OFF_STACK_LIMIT
    | .redsLeft => 0x20     -- abi.rs:99  CTX_OFF_REDS_LEFT
    | .excClass => 0x30     -- abi.rs:101 CTX_OFF_EXC_CLASS
    | .excReason => 0x38    -- abi.rs:102 CTX_OFF_EXC_REASON
    | .excTrace => 0x40     -- abi.rs:103 CTX_OFF_EXC_TRACE
    | .savedPc => 0x50      -- abi.rs:105 CTX_OFF_SAVED_PC
    | .savedSp => 0x58      -- abi.rs:106 CTX_OFF_SAVED_SP
    | .xReg i => 0x68 + 8 * i  -- abi.rs:108 CTX_OFF_X_REGS (x register i at 0x68 + 8 i)
  xRegs := 16  -- abi.rs:109 CTX_X_REG_COUNT
  -- abi.rs:122-125 EXC_NONE 0, EXC_THROW 1, EXC_ERROR 2, EXC_EXIT 3
  excClassOf w :=
    if w = 1 then some .throw else if w = 2 then some .error else if w = 3 then some .exit
    else none
  -- Modelled, not the runtime's: the erased trace only.
  traceRepr _ _ _ st := st = .nil
  -- `exit(system_limit)` (exports.rs:897-899); `system_limit` is the fixed atom 17
  -- (abi.rs:63 ATOM_SYSTEM_LIMIT).
  growExit := ⟨.exit, .atom 17, .nil⟩
  -- exports.rs STACK_GUARD = 16384 + 4096 = 20480, less CTX_X_EXTRA_COUNT * 8 = 1920 (abi.rs),
  -- the entry return address and one runtime-call return address (8 each; R-RT-STACK-LIMIT)
  stackGuard := 18544

/-- **R10 witness.** The real `ProcessCtx` layout satisfies `AbiOk`. -/
theorem abiOk_real : AbiOk abiReal where
  apart f g hne hf hg := by
    cases f <;> cases g <;> simp_all [abiReal, CtxReal] <;> omega
  small f hf := by
    cases f <;> simp_all [abiReal, CtxReal] <;> omega
  noClassZero := rfl

end BeamcProofs.Sim.F0.AbiWitness
