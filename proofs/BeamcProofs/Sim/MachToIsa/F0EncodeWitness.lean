/-
R10 witnesses for the `ENCODE` premises (`EncodedX86`, `EncodedA64`) on the F0 instance: the
selected code of the certified build's run on `f0.beam` (`F0-RUN-TRACE`, P3's
`Top/F0/RunData.lean`: `stF0.mach` on x86-64, `stF0A64.mach` on AArch64). Every effect op
(`EffectOp`, the ops `encodedOps` quantifies over) of every function there meets the premise of
the per-op block lemmas `x86_emit_op_block` / `a64_emit_op_block`. For an op the encoder emits
through a site or a pair that premise holds but says nothing about the bytes at its address, and
four AArch64 ops cannot meet `encodedOps` at any address (`ENCODE-FUSED-SHAPE`,
`F0FusedShape`): this file is progress on `encodedOps` only for the direct-branch ops below.

`stF0_ops` / `stF0A64_ops` list the ops of the three functions (`f/0`, `module_info/0`,
`module_info/1`) and hold by `rfl`: they restate `stF0`'s data, they do not add any.

Which branch of `encode_function` each op of `module_info/0` takes (the encoder's own `Step`
record from `encode_program_witness`):
* x86-64: direct `emit_op` for `AluRI Sub r14 1`, `MovRI r0 1995`, `Store r0 [r15+104]`; a setup
  site for `MovRI rsi` + `CallFunc`, `CmpRI r0 0` (`test rax, rax`), `MovRR rdi r15` +
  `CallRt Yield` and `MovRI r0 19` + `FrameExit` + `Ret` (`F0SiteWitness`);
* AArch64: direct `emit_op` for `AluRI Sub x27 1`, `MovRI x0 1995`, `Store x0 [x28+104]` and
  `TailJmpInd x0` (`br`); a pair step (`a64_pairs`) for `FrameEnter 16` (`stp`), `CmpRI x0 0` +
  `Jcc Eq` (`cbz`) and `FrameExit 16` (`ldp`); a setup site for `MovRI x1` + `CallFunc`,
  `MovRR x0 x28` + `CallRt Yield` and `MovRI x0 19` + `FrameExit` + `Ret`
  (`F0SiteWitnessA64Reloc`: `f0_a64_pair_site`, `f0_a64_cbz_site` and the site lemmas).
The per-row witnesses (`EVIDENCE` keys `ENCODE <isa> AluRI / MovRI / Store`) are given for the
direct-branch ops, and `f0_x86_direct_steps` / `f0_a64_direct_steps` check on the encoder's
`Step` records that those ops are each one kind-0 (`STEP_OP`) step; the others are
`ENC-STUB-BYTES`. All of it holds under `F0-RUN-TRACE` (G0a open).
-/
import BeamcProofs.Top.F0.RunDataA64
import BeamcProofs.Sim.MachToIsa.X86EmitOp
import BeamcProofs.Sim.MachToIsa.A64EmitOp
import BeamcProofs.Top.Obligations

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0EncodeWitness

open beamc_core BeamcProofs BeamcProofs.Sim BeamcProofs.Top BeamcProofs.Top.F0.RunData

/-! ## x86-64 (`stF0.mach`) -/

/-- The ops of `stF0.mach`'s functions (`f/0`, `module_info/0`, `module_info/1`). -/
theorem stF0_ops : stF0.mach.functions.val.map (·.ops.val) =
    [[.MovRI 0#u8 687#u64, .Ret, .Trap],
     [.FrameEnter 8#u32, .AluRI .Sub 14#u8 1#i32, .Jcc .Le 5#u32, .Label 6#u32,
      .MovRI 0#u8 1995#u64, .Store 0#u8 15#u8 104#i32, .MovRI 6#u8 4297195545#u64,
      .CallFunc 4294967292#u32 1#u32, .CmpRI 0#u8 0#i32, .Jcc .Eq 2#u32, .FrameExit 8#u32,
      .TailJmpInd 0#u8, .Trap, .Label 5#u32, .MovRR 7#u8 15#u8, .CallRt .Yield 0#u32,
      .Jmp 6#u32, .Label 2#u32, .MovRI 0#u8 19#u64, .FrameExit 8#u32, .Ret],
     [.FrameEnter 8#u32, .MovRR 0#u8 7#u8, .AluRI .Sub 14#u8 1#i32, .Jcc .Le 5#u32,
      .Label 6#u32, .MovRI 1#u8 1995#u64, .Store 1#u8 15#u8 104#i32, .Store 0#u8 15#u8 112#i32,
      .MovRI 6#u8 8592162841#u64, .CallFunc 4294967292#u32 1#u32, .CmpRI 0#u8 0#i32,
      .Jcc .Eq 2#u32, .FrameExit 8#u32, .TailJmpInd 0#u8, .Trap, .Label 5#u32,
      .Store 0#u8 4#u8 0#i32, .MovRR 7#u8 15#u8, .CallRt .Yield 0#u32, .Load 0#u8 4#u8 0#i32,
      .Jmp 6#u32, .Label 2#u32, .MovRI 0#u8 19#u64, .FrameExit 8#u32, .Ret]] := rfl

/-- **Every effect op of `stF0.mach` (x86-64) satisfies `EncodedX86`.** -/
theorem f0_stF0_encodedX86 :
    ∀ f ∈ stF0.mach.functions.val, ∀ op ∈ f.ops.val, EffectOp op → EncodedX86 op := by
  have key : ∀ op ∈ (stF0.mach.functions.val.map (·.ops.val)).flatten,
      EffectOp op → EncodedX86 op := by
    rw [stF0_ops]
    simp [EffectOp, EncodedX86, X86Tracked]
  intro f hf op hop he
  exact key op (List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨f, hf, rfl⟩, hop⟩) he

theorem stF0_mem {op : mach.MachOp}
    (h : op ∈ (stF0.mach.functions.val.map (·.ops.val)).flatten) :
    (∃ f ∈ stF0.mach.functions.val, op ∈ f.ops.val) ∧ (EffectOp op → EncodedX86 op) := by
  obtain ⟨l, hl, hm⟩ := List.mem_flatten.1 h
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hl
  exact ⟨⟨f, hf, hm⟩, f0_stF0_encodedX86 f hf op hm⟩

/-- Per row (`EVIDENCE` keys `ENCODE x86_64 <op>`), for the ops this object sends to `emit_op`:
the op occurs in `stF0.mach` and meets `EncodedX86`. -/
theorem f0_encodedX86_AluRI :
    (∃ f ∈ stF0.mach.functions.val, mach.MachOp.AluRI .Sub 14#u8 1#i32 ∈ f.ops.val) ∧
      EncodedX86 (.AluRI .Sub 14#u8 1#i32) :=
  have h := stF0_mem (op := .AluRI .Sub 14#u8 1#i32) (by rw [stF0_ops]; simp)
  ⟨h.1, h.2 trivial⟩

theorem f0_encodedX86_MovRI :
    (∃ f ∈ stF0.mach.functions.val, mach.MachOp.MovRI 0#u8 1995#u64 ∈ f.ops.val) ∧
      EncodedX86 (.MovRI 0#u8 1995#u64) :=
  have h := stF0_mem (op := .MovRI 0#u8 1995#u64) (by rw [stF0_ops]; simp)
  ⟨h.1, h.2 trivial⟩

theorem f0_encodedX86_Store :
    (∃ f ∈ stF0.mach.functions.val, mach.MachOp.Store 0#u8 15#u8 104#i32 ∈ f.ops.val) ∧
      EncodedX86 (.Store 0#u8 15#u8 104#i32) :=
  have h := stF0_mem (op := .Store 0#u8 15#u8 104#i32) (by rw [stF0_ops]; simp)
  ⟨h.1, h.2 trivial⟩

/-! ## AArch64 (`stF0A64.mach`) -/

/-- The ops of `stF0A64.mach`'s functions. -/
theorem stF0A64_ops : stF0A64.mach.functions.val.map (·.ops.val) =
    [[.MovRI 0#u8 687#u64, .Ret],
     [.FrameEnter 16#u32, .AluRI .Sub 27#u8 1#i32, .Jcc .Le 5#u32, .Label 6#u32,
      .MovRI 0#u8 1995#u64, .Store 0#u8 28#u8 104#i32, .MovRI 1#u8 4297195545#u64,
      .CallFunc 4294967292#u32 1#u32, .CmpRI 0#u8 0#i32, .Jcc .Eq 2#u32, .FrameExit 16#u32,
      .TailJmpInd 0#u8, .Label 5#u32, .MovRR 0#u8 28#u8, .CallRt .Yield 0#u32, .Jmp 6#u32,
      .Label 2#u32, .MovRI 0#u8 19#u64, .FrameExit 16#u32, .Ret],
     [.FrameEnter 32#u32, .AluRI .Sub 27#u8 1#i32, .Jcc .Le 5#u32, .Label 6#u32,
      .MovRI 1#u8 1995#u64, .Store 1#u8 28#u8 104#i32, .Store 0#u8 28#u8 112#i32,
      .MovRI 1#u8 8592162841#u64, .CallFunc 4294967292#u32 1#u32, .CmpRI 0#u8 0#i32,
      .Jcc .Eq 2#u32, .FrameExit 32#u32, .TailJmpInd 0#u8, .Label 5#u32,
      .Store 0#u8 31#u8 0#i32, .MovRR 0#u8 28#u8, .CallRt .Yield 0#u32, .Load 0#u8 31#u8 0#i32,
      .Jmp 6#u32, .Label 2#u32, .MovRI 0#u8 19#u64, .FrameExit 32#u32, .Ret]] := rfl

/-- **Every effect op of `stF0A64.mach` (AArch64) satisfies `EncodedA64`.** -/
theorem f0_stF0A64_encodedA64 :
    ∀ f ∈ stF0A64.mach.functions.val, ∀ op ∈ f.ops.val, EffectOp op → EncodedA64 op := by
  have key : ∀ op ∈ (stF0A64.mach.functions.val.map (·.ops.val)).flatten,
      EffectOp op → EncodedA64 op := by
    rw [stF0A64_ops]
    simp [EffectOp, EncodedA64, A64Tracked, A64Reg, A64Base, A64Fpr]
  intro f hf op hop he
  exact key op (List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨f, hf, rfl⟩, hop⟩) he

theorem stF0A64_mem {op : mach.MachOp}
    (h : op ∈ (stF0A64.mach.functions.val.map (·.ops.val)).flatten) :
    (∃ f ∈ stF0A64.mach.functions.val, op ∈ f.ops.val) ∧ (EffectOp op → EncodedA64 op) := by
  obtain ⟨l, hl, hm⟩ := List.mem_flatten.1 h
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hl
  exact ⟨⟨f, hf, hm⟩, f0_stF0A64_encodedA64 f hf op hm⟩

/-- Per row (`EVIDENCE` keys `ENCODE aarch64 <op>`), for the ops this object sends to `emit_op`:
the op occurs in `stF0A64.mach` and meets `EncodedA64`. -/
theorem f0_encodedA64_AluRI :
    (∃ f ∈ stF0A64.mach.functions.val, mach.MachOp.AluRI .Sub 27#u8 1#i32 ∈ f.ops.val) ∧
      EncodedA64 (.AluRI .Sub 27#u8 1#i32) :=
  have h := stF0A64_mem (op := .AluRI .Sub 27#u8 1#i32) (by rw [stF0A64_ops]; simp)
  ⟨h.1, h.2 trivial⟩

theorem f0_encodedA64_MovRI :
    (∃ f ∈ stF0A64.mach.functions.val, mach.MachOp.MovRI 0#u8 1995#u64 ∈ f.ops.val) ∧
      EncodedA64 (.MovRI 0#u8 1995#u64) :=
  have h := stF0A64_mem (op := .MovRI 0#u8 1995#u64) (by rw [stF0A64_ops]; simp)
  ⟨h.1, h.2 trivial⟩

theorem f0_encodedA64_Store :
    (∃ f ∈ stF0A64.mach.functions.val, mach.MachOp.Store 0#u8 28#u8 104#i32 ∈ f.ops.val) ∧
      EncodedA64 (.Store 0#u8 28#u8 104#i32) :=
  have h := stF0A64_mem (op := .Store 0#u8 28#u8 104#i32) (by rw [stF0A64_ops]; simp)
  ⟨h.1, h.2 trivial⟩

/-! ## The direct-branch ops are `STEP_OP` steps -/

/-- Some step of `steps` covers op `k` alone with `emit_op`'s rule (`kind` 0 = `STEP_OP`,
`count` 1). -/
def directStep (steps : List BeamcCore.Verify.encode.verify.Step) (k : Nat) : Bool :=
  steps.any fun st => st.first.val == k && st.count.val == 1 && st.kind.val == 0

/-- `module_info/0` (function 1) on x86-64: ops 1 (`AluRI`), 4 (`MovRI`), 5 (`Store`) are each a
`STEP_OP` step of `stepsF0`. -/
theorem f0_x86_direct_steps :
    ((stepsF0.val.map (·.val))[1]?.map fun ss => [1, 4, 5].all (directStep ss)) = some true := by
  decide +kernel

/-- The same on AArch64 (`stepsF0A64`). -/
theorem f0_a64_direct_steps :
    ((stepsF0A64.val.map (·.val))[1]?.map fun ss => [1, 4, 5].all (directStep ss)) = some true := by
  decide +kernel

end BeamcProofs.Sim.F0EncodeWitness
