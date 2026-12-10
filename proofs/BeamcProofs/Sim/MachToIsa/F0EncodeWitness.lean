/-
R10 witnesses for the `ENCODE` premises (`EncodedX86`) on a real program: the x86-64 code the
production selector emits for `module_info/0` (`F0.Witness.ops0`, pinned by the Rust test
`mach_verify::linear::tests::module_info0_selection_is_the_lean_witness`). Every effect op
(`EffectOp`, the ops `encodedOps` quantifies over) of that function meets the premise of the
per-op block lemma `x86_emit_op_block`.

The function's effect ops are `AluRI Sub r14 1` (the reduction check), `MovRI r0 11`,
`Store r0 [r15+104]`, `MovRI rsi <packed MFA>`, `CmpRI r0 0`, `MovRR rdi r15` and `MovRI r0 19`.
Which branch of `encode_function` each one actually takes on this object (the encoder's own
`Step` record from `encode_program_witness` on this function, `STEP_OP` = 0 = `emit_op`,
`STEP_SITES` = 1):
* direct `emit_op` (`STEP_OP`): `AluRI Sub r14 1`, `MovRI r0 11`, `Store r0 [r15+104]`;
* a setup site / fusion (`STEP_SITES`): `MovRI rsi` + `CallFunc` (the `CallImm` site), `CmpRI r0 0`,
  `MovRR rdi r15` + `CallRt Yield` (the `Yield` site), `MovRI r0 19` + `FrameExit` + `Ret`.
Only the first three are on the production path through `emit_op` for this object; the per-row
witnesses below are given for those (`ENCODE x86_64 AluRI / MovRI / Store`). The site cases are
`ENC-STUB-BYTES`.
-/
import BeamcProofs.Sim.F0.Witness
import BeamcProofs.Sim.MachToIsa.X86EmitOp
import BeamcProofs.Top.Obligations

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0EncodeWitness

open beamc_core BeamcProofs BeamcProofs.Sim BeamcProofs.Top

/-- **Every effect op of the real `module_info/0` x86-64 code satisfies `EncodedX86`.** -/
theorem f0_ops0_encodedX86 : ∀ op ∈ F0.Witness.ops0, EffectOp op → EncodedX86 op := by
  intro op hop he
  simp only [F0.Witness.ops0, List.mem_cons, List.mem_nil_iff, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [EffectOp, EncodedX86, X86Tracked] <;> decide

/-- Per row (`EVIDENCE` keys `ENCODE x86_64 <op>`), for the ops this object sends to `emit_op`:
the op occurs in the real code and meets `EncodedX86`. -/
theorem f0_encodedX86_AluRI :
    mach.MachOp.AluRI .Sub 14#u8 1#i32 ∈ F0.Witness.ops0 ∧
      EncodedX86 (.AluRI .Sub 14#u8 1#i32) :=
  ⟨by simp [F0.Witness.ops0], f0_ops0_encodedX86 _ (by simp [F0.Witness.ops0]) trivial⟩

theorem f0_encodedX86_MovRI :
    mach.MachOp.MovRI 0#u8 11#u64 ∈ F0.Witness.ops0 ∧ EncodedX86 (.MovRI 0#u8 11#u64) :=
  ⟨by simp [F0.Witness.ops0], f0_ops0_encodedX86 _ (by simp [F0.Witness.ops0]) trivial⟩

theorem f0_encodedX86_Store :
    mach.MachOp.Store 0#u8 15#u8 104#i32 ∈ F0.Witness.ops0 ∧
      EncodedX86 (.Store 0#u8 15#u8 104#i32) :=
  ⟨by simp [F0.Witness.ops0], f0_ops0_encodedX86 _ (by simp [F0.Witness.ops0]) trivial⟩

end BeamcProofs.Sim.F0EncodeWitness
