/-
# `abiReal`: the real `ProcessCtx` layout as a `MachEv.Abi`

The definition alone, importing only `Sim.MachEv`, so that the top theorems can fix their `abi` to
it (G1, `ExportBoot.entered_isa`). `AbiOk abiReal` (`abiOk_real`) and the F0 facts stay in
`Sim/F0/AbiWitness.lean`. The name keeps its namespace `BeamcProofs.Sim.F0.AbiWitness`.
-/
import BeamcProofs.Sim.MachEv

namespace BeamcProofs.Sim.F0.AbiWitness

open BeamcProofs.Spec BeamcProofs.Sim.MachEv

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
    | .xExtra => 0xe8         -- abi.rs:123 CTX_OFF_X_EXTRA = 0x68 + 16 * 8
  xRegs := 16  -- abi.rs:109 CTX_X_REG_COUNT
  xMax := 256  -- abi.rs:125 CTX_X_MAX_ARGS
  xRegs_le := by decide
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

end BeamcProofs.Sim.F0.AbiWitness
