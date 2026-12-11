/-
`ENCODE-FUSED-SHAPE` evidence on the F0 instance (AArch64). `encodedOps`
(`Top/Obligations.lean`) asks, per effect op `k` of function `i`, for words at `opAddr i k`
that implement that op alone (`a64Block`: from any state related by `RegsRel` to the Mach
state, end right after the words, related to `effOp op` of it). `RegsRel` tracks NZCV
(`cmp`) and the whole memory (`mem` is an equation), so:
* `CmpRI x0 0` needs words that set NZCV to `subFlags x0 0` (an empty run cannot: `effCmp`
  changes the Mach flags while the ISA's NZCV stays as it was);
* `Store x1 [x28+104]` (resp. `Store x0 [x28+112]`) needs words that write that one
  doubleword and no other memory.

`a64_pairs` fuses the two `CmpRI x0 0` (with the `Jcc Eq` after them) into `cbz x0`, which
leaves NZCV alone, and `module_info/1`'s two `Store`s into one `stp x1, x0, [x28, #104]`
(`stepsF0A64`: Step kind 8 = `STEP_A64_PAIR`, count 2). `f0A64_scan` lists, at every byte
offset of the AArch64 text, each instruction that decodes there and writes NZCV or memory:
the only NZCV writers are the two `subs x27, x27, #1` (reduction checks), and no store writes
`[x28+104]` from `x1` alone or `[x28+112]` from `x0` alone. So no `opAddr` meets
`encodedOps` for those four ops (op 8 of `module_info/0`, ops 5, 6, 9 of `module_info/1`):
`ENCODE-FUSED-SHAPE` (open).

`f0A64Text` is the `.text` of `compile_program_certified` on `tests/fixtures/f0/f0.beam` for
`LinuxAArch64` (pre-link, relocation fields 0; functions at `funcOffsetsF0A64` = 0, 8, 56):
the same run as `stepsF0A64`. It is a literal copied from that run's f0-trace output: not bound
to RunData and not covered by `f0-rundata.sh --check`. To do: once P3's RunData carries the
AArch64 `.text`, replace it by that field (or tie the two by `rfl`).
-/
import BeamcProofs.Top.F0.RunDataA64
import BeamcProofs.Sim.MachToIsa.A64Isa

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0FusedShape

set_option maxRecDepth 100000

open BeamcProofs BeamcProofs.A64 BeamcProofs.Sim BeamcProofs.Top.F0.RunData

/-- The AArch64 `.text` of the F0 compile (488 bytes, 122 words). -/
def f0A64Text : List Std.U8 := [
  0xe0#u8, 0x55#u8, 0x80#u8, 0xd2#u8, 0xc0#u8, 0x03#u8, 0x5f#u8, 0xd6#u8, 0xff#u8, 0x7b#u8,
  0xbf#u8, 0xa9#u8, 0x7b#u8, 0x07#u8, 0x00#u8, 0xf1#u8, 0xed#u8, 0x00#u8, 0x00#u8, 0x54#u8,
  0x60#u8, 0xf9#u8, 0x80#u8, 0xd2#u8, 0x80#u8, 0x37#u8, 0x00#u8, 0xf9#u8, 0x23#u8, 0x00#u8,
  0x00#u8, 0x94#u8, 0xa0#u8, 0x00#u8, 0x00#u8, 0xb4#u8, 0xff#u8, 0x7b#u8, 0xc1#u8, 0xa8#u8,
  0x00#u8, 0x00#u8, 0x1f#u8, 0xd6#u8, 0x1a#u8, 0x00#u8, 0x00#u8, 0x94#u8, 0xf9#u8, 0xff#u8,
  0xff#u8, 0x17#u8, 0x10#u8, 0x00#u8, 0x00#u8, 0x14#u8, 0xff#u8, 0x83#u8, 0x00#u8, 0xd1#u8,
  0xfe#u8, 0x0f#u8, 0x00#u8, 0xf9#u8, 0x7b#u8, 0x07#u8, 0x00#u8, 0xf1#u8, 0x0d#u8, 0x01#u8,
  0x00#u8, 0x54#u8, 0x61#u8, 0xf9#u8, 0x80#u8, 0xd2#u8, 0x81#u8, 0x83#u8, 0x06#u8, 0xa9#u8,
  0x1a#u8, 0x00#u8, 0x00#u8, 0x94#u8, 0xe0#u8, 0x00#u8, 0x00#u8, 0xb4#u8, 0xfe#u8, 0x0f#u8,
  0x40#u8, 0xf9#u8, 0xff#u8, 0x83#u8, 0x00#u8, 0x91#u8, 0x00#u8, 0x00#u8, 0x1f#u8, 0xd6#u8,
  0x0e#u8, 0x00#u8, 0x00#u8, 0x94#u8, 0xe0#u8, 0x03#u8, 0x40#u8, 0xf9#u8, 0xf7#u8, 0xff#u8,
  0xff#u8, 0x17#u8, 0x05#u8, 0x00#u8, 0x00#u8, 0x14#u8, 0x60#u8, 0x02#u8, 0x80#u8, 0xd2#u8,
  0xfe#u8, 0x07#u8, 0x40#u8, 0xf9#u8, 0xff#u8, 0x43#u8, 0x00#u8, 0x91#u8, 0xc0#u8, 0x03#u8,
  0x5f#u8, 0xd6#u8, 0x60#u8, 0x02#u8, 0x80#u8, 0xd2#u8, 0xfe#u8, 0x0f#u8, 0x40#u8, 0xf9#u8,
  0xff#u8, 0x83#u8, 0x00#u8, 0x91#u8, 0xc0#u8, 0x03#u8, 0x5f#u8, 0xd6#u8, 0xe0#u8, 0x03#u8,
  0x1c#u8, 0xaa#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x14#u8, 0xe0#u8, 0x03#u8, 0x00#u8, 0xf9#u8,
  0xe0#u8, 0x03#u8, 0x1c#u8, 0xaa#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x14#u8, 0x21#u8, 0x03#u8,
  0x80#u8, 0xd2#u8, 0x41#u8, 0x04#u8, 0xa0#u8, 0xf2#u8, 0x21#u8, 0x00#u8, 0xc0#u8, 0xf2#u8,
  0x00#u8, 0x00#u8, 0x00#u8, 0x14#u8, 0x21#u8, 0x03#u8, 0x80#u8, 0xd2#u8, 0x41#u8, 0x04#u8,
  0xa0#u8, 0xf2#u8, 0x41#u8, 0x00#u8, 0xc0#u8, 0xf2#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x14#u8,
  0x00#u8, 0x00#u8, 0x20#u8, 0xd4#u8, 0x00#u8, 0x00#u8, 0x20#u8, 0xd4#u8, 0xfd#u8, 0x7b#u8,
  0xba#u8, 0xa9#u8, 0xfd#u8, 0x03#u8, 0x00#u8, 0x91#u8, 0xf3#u8, 0x53#u8, 0x01#u8, 0xa9#u8,
  0xf5#u8, 0x5b#u8, 0x02#u8, 0xa9#u8, 0xf7#u8, 0x63#u8, 0x03#u8, 0xa9#u8, 0xf9#u8, 0x6b#u8,
  0x04#u8, 0xa9#u8, 0xfb#u8, 0x73#u8, 0x05#u8, 0xa9#u8, 0xfc#u8, 0x03#u8, 0x00#u8, 0xaa#u8,
  0x9b#u8, 0x13#u8, 0x40#u8, 0xf9#u8, 0x9a#u8, 0x03#u8, 0x40#u8, 0xf9#u8, 0xc2#u8, 0xff#u8,
  0xff#u8, 0x97#u8, 0x9b#u8, 0x13#u8, 0x00#u8, 0xf9#u8, 0x9a#u8, 0x03#u8, 0x00#u8, 0xf9#u8,
  0xf3#u8, 0x53#u8, 0x41#u8, 0xa9#u8, 0xf5#u8, 0x5b#u8, 0x42#u8, 0xa9#u8, 0xf7#u8, 0x63#u8,
  0x43#u8, 0xa9#u8, 0xf9#u8, 0x6b#u8, 0x44#u8, 0xa9#u8, 0xfb#u8, 0x73#u8, 0x45#u8, 0xa9#u8,
  0xfd#u8, 0x7b#u8, 0xc6#u8, 0xa8#u8, 0xc0#u8, 0x03#u8, 0x5f#u8, 0xd6#u8, 0xfd#u8, 0x7b#u8,
  0xba#u8, 0xa9#u8, 0xfd#u8, 0x03#u8, 0x00#u8, 0x91#u8, 0xf3#u8, 0x53#u8, 0x01#u8, 0xa9#u8,
  0xf5#u8, 0x5b#u8, 0x02#u8, 0xa9#u8, 0xf7#u8, 0x63#u8, 0x03#u8, 0xa9#u8, 0xf9#u8, 0x6b#u8,
  0x04#u8, 0xa9#u8, 0xfb#u8, 0x73#u8, 0x05#u8, 0xa9#u8, 0xfc#u8, 0x03#u8, 0x00#u8, 0xaa#u8,
  0x9b#u8, 0x13#u8, 0x40#u8, 0xf9#u8, 0x9a#u8, 0x03#u8, 0x40#u8, 0xf9#u8, 0xb0#u8, 0xff#u8,
  0xff#u8, 0x97#u8, 0x9b#u8, 0x13#u8, 0x00#u8, 0xf9#u8, 0x9a#u8, 0x03#u8, 0x00#u8, 0xf9#u8,
  0xf3#u8, 0x53#u8, 0x41#u8, 0xa9#u8, 0xf5#u8, 0x5b#u8, 0x42#u8, 0xa9#u8, 0xf7#u8, 0x63#u8,
  0x43#u8, 0xa9#u8, 0xf9#u8, 0x6b#u8, 0x44#u8, 0xa9#u8, 0xfb#u8, 0x73#u8, 0x45#u8, 0xa9#u8,
  0xfd#u8, 0x7b#u8, 0xc6#u8, 0xa8#u8, 0xc0#u8, 0x03#u8, 0x5f#u8, 0xd6#u8, 0xfd#u8, 0x7b#u8,
  0xba#u8, 0xa9#u8, 0xfd#u8, 0x03#u8, 0x00#u8, 0x91#u8, 0xf3#u8, 0x53#u8, 0x01#u8, 0xa9#u8,
  0xf5#u8, 0x5b#u8, 0x02#u8, 0xa9#u8, 0xf7#u8, 0x63#u8, 0x03#u8, 0xa9#u8, 0xf9#u8, 0x6b#u8,
  0x04#u8, 0xa9#u8, 0xfb#u8, 0x73#u8, 0x05#u8, 0xa9#u8, 0xfc#u8, 0x03#u8, 0x00#u8, 0xaa#u8,
  0x9b#u8, 0x13#u8, 0x40#u8, 0xf9#u8, 0x9a#u8, 0x03#u8, 0x40#u8, 0xf9#u8, 0xe0#u8, 0x03#u8,
  0x01#u8, 0xaa#u8, 0xa7#u8, 0xff#u8, 0xff#u8, 0x97#u8, 0x9b#u8, 0x13#u8, 0x00#u8, 0xf9#u8,
  0x9a#u8, 0x03#u8, 0x00#u8, 0xf9#u8, 0xf3#u8, 0x53#u8, 0x41#u8, 0xa9#u8, 0xf5#u8, 0x5b#u8,
  0x42#u8, 0xa9#u8, 0xf7#u8, 0x63#u8, 0x43#u8, 0xa9#u8, 0xf9#u8, 0x6b#u8, 0x44#u8, 0xa9#u8,
  0xfb#u8, 0x73#u8, 0x45#u8, 0xa9#u8, 0xfd#u8, 0x7b#u8, 0xc6#u8, 0xa8#u8, 0xc0#u8, 0x03#u8,
  0x5f#u8, 0xd6#u8, 0x8f#u8, 0xff#u8, 0xff#u8, 0x17#u8, 0x90#u8, 0xff#u8, 0xff#u8, 0x17#u8,
  0x80#u8, 0x37#u8, 0x40#u8, 0xf9#u8, 0x9a#u8, 0xff#u8, 0xff#u8, 0x17#u8, 0x00#u8, 0x00#u8,
  0x20#u8, 0xd4#u8, 0x00#u8, 0x00#u8, 0x20#u8, 0xd4#u8, 0x00#u8, 0x00#u8, 0x20#u8, 0xd4#u8,
  0x80#u8, 0x37#u8, 0x40#u8, 0xf9#u8, 0xc0#u8, 0x03#u8, 0x5f#u8, 0xd6#u8]

theorem f0A64Text_length : f0A64Text.length = 488 := rfl

/-- Instructions that write NZCV in `ExecA64` (`adds` / `subs` immediate and register,
`ands` register and immediate, `fcmp`). -/
def nzcvWriter : Inst → Bool
  | .addSubImm _ f _ _ _ _ => f
  | .addSubReg _ f _ _ _ _ _ => f
  | .logicReg opc _ _ _ _ _ => opc == 3
  | .logicImm opc _ _ _ => opc == 3
  | .fcmp _ _ => true
  | _ => false

/-- Instructions that write memory (`str` / `stur` / `str` register offset, `stp`). -/
def memWriter : Inst → Bool
  | .ldStImm l _ _ _ _ => !l
  | .ldStUnscaled l _ _ _ _ => !l
  | .ldStReg l _ _ _ _ => !l
  | .pair l _ _ _ _ _ => !l
  | _ => false

/-- Every byte offset of `code` where a word decodes to an NZCV or memory writer. -/
def scanA64 (code : List Std.U8) : List (Nat × Inst) :=
  (List.range code.length).filterMap fun p =>
    match fetch32 code p with
    | some w => match decodeA64 w with
      | some i => if nzcvWriter i || memWriter i then some (p, i) else none
      | none => none
    | none => none

/-- **The exhaustive scan** (decided by the kernel): at every byte offset of the F0 AArch64 text,
the instructions that write NZCV or memory. The NZCV writers are the two `subs x27, x27, #1`
(12, 64: the reduction checks of `module_info/0` and `module_info/1`); the only stores of the
three functions (text 0..116 and their stubs to 200) are `stp xzr, x30, [sp, #-16]!` (8),
`str x0, [x28, #104]` (24), `str x30, [sp, #24]` (60), `stp x1, x0, [x28, #104]` (76) and
`str x0, [sp]` (156); from 200 on are the entry trampolines' saves. None is a `cmp x0, #0`,
a `str x1, [x28, #104]` or a `str x0, [x28, #112]`. -/
theorem f0A64_scan : scanA64 f0A64Text = [
    (8, .pair false 3 31 30 31 0x7e), (12, .addSubImm true true false 27 27 1),
    (24, .ldStImm false false 0 28 13), (60, .ldStImm false false 30 31 3),
    (64, .addSubImm true true false 27 27 1), (76, .pair false 2 1 0 28 13),
    (156, .ldStImm false false 0 31 0),
    (208, .pair false 3 29 30 31 0x74), (216, .pair false 2 19 20 31 2),
    (220, .pair false 2 21 22 31 4), (224, .pair false 2 23 24 31 6),
    (228, .pair false 2 25 26 31 8), (232, .pair false 2 27 28 31 10),
    (252, .ldStImm false false 27 28 4), (256, .ldStImm false false 26 28 0),
    (288, .pair false 3 29 30 31 0x74), (296, .pair false 2 19 20 31 2),
    (300, .pair false 2 21 22 31 4), (304, .pair false 2 23 24 31 6),
    (308, .pair false 2 25 26 31 8), (312, .pair false 2 27 28 31 10),
    (332, .ldStImm false false 27 28 4), (336, .ldStImm false false 26 28 0),
    (368, .pair false 3 29 30 31 0x74), (376, .pair false 2 19 20 31 2),
    (380, .pair false 2 21 22 31 4), (384, .pair false 2 23 24 31 6),
    (388, .pair false 2 25 26 31 8), (392, .pair false 2 27 28 31 10),
    (416, .ldStImm false false 27 28 4), (420, .ldStImm false false 26 28 0)] := by
  decide +kernel

/-- What the scan rules out, as used by `ENCODE-FUSED-SHAPE`: every NZCV writer is
`subs x27, x27, #1` (so none compares `x0` with 0), and no single store writes `x1` to
`[x28 + 104]` or `x0` to `[x28 + 112]` (`str` offsets are in units of 8: 13 and 14). -/
theorem f0A64_scan_noFusedOps : ∀ x ∈ scanA64 f0A64Text,
    x.2 ≠ .addSubImm true true false 31 0 0 ∧ x.2 ≠ .addSubReg true true 0 31 0 31 0 ∧
      x.2 ≠ .ldStImm false false 1 28 13 ∧ x.2 ≠ .ldStImm false false 0 28 14 ∧
      x.2 ≠ .ldStUnscaled false false 1 28 104 ∧ x.2 ≠ .ldStUnscaled false false 0 28 112 ∧
      (nzcvWriter x.2 = true → x.2 = .addSubImm true true false 27 27 1) := by
  rw [f0A64_scan]
  decide +kernel

end BeamcProofs.Sim.F0FusedShape
