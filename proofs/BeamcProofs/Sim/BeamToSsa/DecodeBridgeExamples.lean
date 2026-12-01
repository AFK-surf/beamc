import BeamcProofs.Sim.BeamToSsa.DecodeBridge

namespace BeamcProofs.Sim.BeamToSsa

open Aeneas Aeneas.Std Result
open BeamcProofs.Frontend Spec FullMachine

set_option Elab.async false
set_option maxHeartbeats 40000000
set_option cbv.maxSteps 600000
set_option maxRecDepth 4096
attribute [local cbv_opaque] Result.ok Result.fail Aeneas.Std.bind
attribute [local cbv_eval] Aeneas.Std.bind_ok Aeneas.Std.bind_fail
/- Evaluate the extracted decoder's platform-sized arithmetic under either
branch of Lean's 32/64-bit platform theorem. The simplifier returns the
branch equality as its proof. -/
open Lean Meta in
local cbv_simproc ↓ platformBits (System.Platform.numBits) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

open Lean Meta in
local cbv_simproc ↓ platformBitsProjection ((System.Platform.getNumBits ()).val) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

private theorem u32MaxForEvaluation : U32.max = 4294967295 := by
  simp [U32.max, U32.numBits]

private theorem usizeMaxForEvaluation : Usize.max = 2^System.Platform.numBits - 1 := by
  simp [Usize.max, Usize.numBits]

attribute [local cbv_opaque] U32.max Usize.max
attribute [local cbv_eval] u32MaxForEvaluation usizeMaxForEvaluation
attribute [local cbv_opaque] Slice.from
attribute [local cbv_eval] Slice.from_val

private def arithBytes : Slice U8 :=
  Slice.from [
    0x46#u8, 0x4F#u8, 0x52#u8, 0x31#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x8C#u8, 0x42#u8, 0x45#u8, 0x41#u8, 0x4D#u8,
    0x41#u8, 0x74#u8, 0x55#u8, 0x38#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x17#u8, 0xFF#u8, 0xFF#u8, 0xFF#u8, 0xFC#u8,
    0x50#u8, 0x61#u8, 0x72#u8, 0x69#u8, 0x74#u8, 0x68#u8, 0x30#u8, 0x73#u8, 0x75#u8, 0x6D#u8, 0x60#u8, 0x65#u8,
    0x72#u8, 0x6C#u8, 0x61#u8, 0x6E#u8, 0x67#u8, 0x10#u8, 0x2B#u8, 0x00#u8, 0x43#u8, 0x6F#u8, 0x64#u8, 0x65#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x25#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0xBF#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x03#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8,
    0x01#u8, 0x10#u8, 0x02#u8, 0x12#u8, 0x22#u8, 0x20#u8, 0x01#u8, 0x20#u8, 0x7D#u8, 0x05#u8, 0x20#u8, 0x00#u8,
    0x03#u8, 0x13#u8, 0x03#u8, 0x13#u8, 0x03#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x53#u8, 0x74#u8, 0x72#u8, 0x54#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x49#u8, 0x6D#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x03#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x04#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x45#u8, 0x78#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8] (by scalar_tac)

private def recvBytes : Slice U8 :=
  Slice.from [
    0x46#u8, 0x4F#u8, 0x52#u8, 0x31#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x8C#u8, 0x42#u8, 0x45#u8, 0x41#u8, 0x4D#u8,
    0x41#u8, 0x74#u8, 0x55#u8, 0x38#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x14#u8, 0xFF#u8, 0xFF#u8, 0xFF#u8, 0xFD#u8,
    0x40#u8, 0x72#u8, 0x65#u8, 0x63#u8, 0x76#u8, 0x40#u8, 0x74#u8, 0x61#u8, 0x6B#u8, 0x65#u8, 0x50#u8, 0x72#u8,
    0x65#u8, 0x61#u8, 0x64#u8, 0x79#u8, 0x43#u8, 0x6F#u8, 0x64#u8, 0x65#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x38#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0xBF#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x06#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x01#u8, 0x10#u8, 0x02#u8, 0x12#u8,
    0x22#u8, 0x00#u8, 0x01#u8, 0x20#u8, 0x0C#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x30#u8, 0x17#u8, 0x55#u8, 0x03#u8,
    0x2B#u8, 0x45#u8, 0x03#u8, 0x32#u8, 0x15#u8, 0x40#u8, 0x32#u8, 0x03#u8, 0x12#u8, 0x00#u8, 0x13#u8, 0x01#u8,
    0x40#u8, 0x18#u8, 0x35#u8, 0x01#u8, 0x50#u8, 0x19#u8, 0x35#u8, 0x03#u8, 0x53#u8, 0x74#u8, 0x72#u8, 0x54#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x49#u8, 0x6D#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x04#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x45#u8, 0x78#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8] (by scalar_tac)

private def linkage : Linkage where
  names := ["false", "true", "ok", "error", "undefined", "badarg", "badarith",
    "badmatch", "function_clause", "case_clause", "if_clause", "undef", "badarity",
    "badfun", "badmap", "badkey", "badrecord", "system_limit", "normal", "kill",
    "killed", "EXIT", "throw", "nil", "dynamic_code_loading_disabled",
    "arith", "sum", "erlang", "+", "recv", "take", "ready", "ignore",
    "infinity", "load_nif", "try_clause", "timeout_value", "all"]
  builtin := fun _ _ _ => false

private def runtime : Runtime Unit where
  atoms := ⟨27, 34⟩
  tryClauseAtom := 35
  exceptionExitAtom := 21
  infinityAtom := 33
  timeoutValueAtom := 36
  allAtom := 37
  invokeBif := fun world _ => (.raised ⟨.error, .atom atomUndef, .nil⟩, world)
  send := fun world _ _ msg => (.returned msg, world)
  wait := fun world _ _ => (.blocked, world)

private def pid : EntityId := ⟨0, 0, 1, 0⟩

private def runExport (bytes : Slice U8) (modAtom funAtom fuel : Nat)
    (process : Process Unit) (args : List FullVal) :
    Result (Option (Trace × Option (Final ⊕ State Unit))) := do
  let projected ← decodeToFullSsa linkage bytes
  match projected with
  | .Ok (some program) =>
    match program.exports modAtom funAtom args.length with
    | .function pc =>
      let initial := State.initial ⟨modAtom, pc⟩ process args
      ok (some (TracedStep.run (FullSsa.step runtime program) fuel initial))
    | _ => ok none
  | _ => ok none

/-- The 148-byte OTP 29 module exports `arith:sum/2`. Its code contains
`gc_bif2` with `ImpT[0] = erlang:'+'/2`. -/
theorem arithmetic_bytes_end_to_end :
    runExport arithBytes 25 26 3 ⟨pid, 0, #[], {}, ()⟩ [.int 20, .int 22] =
      ok (some ([.evReturn (.int 42)], some (.inl (.returned (.int 42))))) := by
  rcases System.Platform.numBits_eq with platform | platform <;> cbv

/-- The 148-byte OTP 29 module exports `recv:take/0`. Its loop skips the
first message, takes the second, and charges the backward edge. -/
theorem receive_bytes_end_to_end :
    let mailbox := (({} : Mailbox).enqueue false (.atom 32)).enqueue false (.atom 31)
    runExport recvBytes 29 30 16 ⟨pid, 0, #[], mailbox, ()⟩ [] =
      ok (some ([.evYield, .evRecv pid (.atom 31), .evReturn (.atom 31)],
        some (.inl (.returned (.atom 31))))) := by
  rcases System.Platform.numBits_eq with platform | platform <;> cbv

end BeamcProofs.Sim.BeamToSsa
