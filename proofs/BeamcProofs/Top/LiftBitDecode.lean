import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftBitReadDecode
import BeamcProofs.Top.LiftRecordFamilySites

/-! # How the bit instructions of `lowerBits` decode

`lower_bits_group`: these opcodes reach only their own group of the reference front end. One lemma for each
instruction gives its operand shapes; the failure label may be `0` (the handler edge). `bs_start_match4` (170) is
not here: its `resume` form is in another group.
-/

namespace BeamcProofs.Top.LiftBitDecode

open Aeneas Aeneas.Std beamc_core Spec
open BeamcProofs.Spec.FullMachine hiding callExt callLocal
open BeamcProofs

set_option maxHeartbeats 2000000

open private lowerBits lowerStructured lowerFrameAndTypes lowerFloat lowerBitsExtra lowerRecords lowerComparison
  lowerSingle bitsFlags atomName stringBytes from BeamcProofs.Frontend.DecodeInstructions

/-- The opcodes of `lowerBits`, but 170. -/
def BitsOpcode (op : Nat) : Prop :=
  op = 117 ∨ op = 119 ∨ op = 120 ∨ op = 121 ∨ op = 131 ∨ op = 132 ∨ op = 165 ∨ op = 166 ∨ op = 167 ∨ op = 168 ∨
    op = 177

/-- These opcodes reach only their own group. -/
theorem lower_bits_group {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {l : List FullBeam.Instr}
    (range : BitsOpcode ins.opcode.val) (low : Frontend.lowerInstruction ctx pc ins = some l) :
    ∃ i, lowerBits ctx ins.opcode.val ins.args.val = some i ∧ l = [i] := by
  unfold BitsOpcode at range
  generalize hop : ins.opcode.val = op at range low ⊢
  generalize hargs : ins.args.val = args at low ⊢
  have single : Frontend.lowerInstruction ctx pc ins = (lowerBits ctx op args).map fun i => [i] := by
    have none_right : ∀ x : Option FullBeam.Instr, (x <|> none) = x := fun x => by cases x <;> rfl
    have none_left : ∀ x : Option FullBeam.Instr, (none <|> x) = x := fun x => rfl
    have cmp : lowerComparison ctx op args = none := by
      unfold lowerComparison
      split
      · rcases range with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · rfl
    have structured : lowerStructured ctx op args = none := by
      unfold lowerStructured
      rcases range with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> split <;>
        first | rfl | omega | simp_all
    have float : lowerFloat ctx op args = none := by
      unfold lowerFloat
      rcases range with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> split <;>
        first | rfl | omega | simp_all
    have extra : lowerBitsExtra ctx op args = none := by
      unfold lowerBitsExtra
      rcases range with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> split <;>
        first | rfl | omega | simp_all
    have records : lowerRecords ctx op args = none := by
      unfold lowerRecords
      rcases range with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> split <;>
        first | rfl | omega | simp_all
    have frame : lowerFrameAndTypes ctx op args = none := by
      unfold lowerFrameAndTypes
      rcases range with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> split <;>
        first | rfl | omega | simp_all
    have chain : lowerSingle ctx pc op args = lowerBits ctx op args := by
      have groups : lowerSingle ctx pc op args = (lowerComparison ctx op args <|> lowerBits ctx op args <|>
          lowerStructured ctx op args <|> lowerFloat ctx op args <|> lowerBitsExtra ctx op args <|>
          lowerRecords ctx op args <|> lowerFrameAndTypes ctx op args) := by
        rcases range with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [groups, cmp, structured, float, extra, records, frame, none_left]
      simp only [none_right]
    unfold Frontend.lowerInstruction
    rw [hop, hargs]
    rcases range with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> split <;>
      first | omega | (rw [← chain])
  rw [single] at low
  obtain ⟨i, at_, rfl⟩ := Option.map_eq_some_iff.mp low
  exact ⟨i, at_, rfl⟩

/-- **`bs_start_match3` (166).** -/
theorem lower_start_match {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {l : List FullBeam.Instr}
    (op : ins.opcode.val = 166) (low : Frontend.lowerInstruction ctx pc ins = some l) :
    ∃ (fail src : beam.BeamArg) (live : U64) (dst : beam.BeamArg) (sv : FullBeam.Src) (d : Nat) (fl : Option Nat),
      ins.args.val = [fail, src, .Unsigned live, dst] ∧ ctx.src src = some sv ∧ Frontend.register dst = some d ∧
      ctx.failTarget fail = some fl ∧ l = [.exec .bsStartMatch [sv] [d] fl] := by
  obtain ⟨i, group, rfl⟩ := lower_bits_group (by unfold BitsOpcode; omega) low
  rw [op] at group
  generalize ins.args.val = args at group ⊢
  unfold lowerBits at group
  split at group
  all_goals first
    | omega
    | cases group
    | skip
  rename_i fail src live dst _
  obtain ⟨sv, hs, group⟩ := Option.bind_eq_some_iff.mp group
  obtain ⟨d, hd, group⟩ := Option.bind_eq_some_iff.mp group
  obtain ⟨fl, hf, e⟩ := Option.bind_eq_some_iff.mp group
  obtain rfl := Option.some.inj e
  exact ⟨fail, src, live, dst, sv, d, fl, rfl, hs, hd, hf, rfl⟩

/-- **`bs_get_integer2` (117).** -/
theorem lower_get_integer {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {l : List FullBeam.Instr}
    (op : ins.opcode.val = 117) (low : Frontend.lowerInstruction ctx pc ins = some l) :
    ∃ (fail ms : beam.BeamArg) (live : U64) (size : beam.BeamArg) (unit : U64) (flags dst : beam.BeamArg)
      (sv sizeSrc : FullBeam.Src) (d : Nat) (fl : Option Nat) (endian : Endian) (signed : Bool),
      ins.args.val = [fail, ms, .Unsigned live, size, .Unsigned unit, flags, dst] ∧ ctx.src ms = some sv ∧
      ctx.src size = some sizeSrc ∧ Frontend.register dst = some d ∧ ctx.failTarget fail = some fl ∧
      bitsFlags ctx flags = some (endian, signed) ∧
      l = [.exec (.bsGetInteger unit.val endian signed) [sv, sizeSrc] [d] fl] := by
  obtain ⟨i, group, rfl⟩ := lower_bits_group (by unfold BitsOpcode; omega) low
  rw [op] at group
  generalize ins.args.val = args at group ⊢
  unfold lowerBits at group
  split at group
  all_goals first
    | omega
    | cases group
    | skip
  rename_i fail ms live size unit flags dst _
  obtain ⟨⟨endian, signed⟩, hflags, group⟩ := Option.bind_eq_some_iff.mp group
  obtain ⟨sv, hs, group⟩ := Option.bind_eq_some_iff.mp group
  obtain ⟨sizeSrc, hsize, group⟩ := Option.bind_eq_some_iff.mp group
  obtain ⟨d, hd, group⟩ := Option.bind_eq_some_iff.mp group
  obtain ⟨fl, hf, e⟩ := Option.bind_eq_some_iff.mp group
  obtain rfl := Option.some.inj e
  exact ⟨fail, ms, live, size, unit, flags, dst, sv, sizeSrc, d, fl, endian, signed, rfl, hs, hsize, hd, hf, hflags,
    rfl⟩

/-- **`bs_get_binary2` (119)**: the literal size `all`, or a size operand. -/
theorem lower_get_binary {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {l : List FullBeam.Instr}
    (op : ins.opcode.val = 119) (low : Frontend.lowerInstruction ctx pc ins = some l) :
    ∃ (fail ms : beam.BeamArg) (live : U64) (size : beam.BeamArg) (unit : U64) (flags dst : beam.BeamArg)
      (sv : FullBeam.Src) (d : Nat) (fl : Option Nat),
      ins.args.val = [fail, ms, .Unsigned live, size, .Unsigned unit, flags, dst] ∧ ctx.src ms = some sv ∧
      Frontend.register dst = some d ∧ ctx.failTarget fail = some fl ∧ (bitsFlags ctx flags).isSome ∧
      ((atomName ctx.module size = some "all" ∧ l = [.exec (.bsGetBinaryAll unit.val) [sv] [d] fl]) ∨
        (atomName ctx.module size ≠ some "all" ∧ ∃ sizeSrc, ctx.src size = some sizeSrc ∧
          l = [.exec (.bsGetBinary unit.val) [sv, sizeSrc] [d] fl])) := by
  obtain ⟨i, group, rfl⟩ := lower_bits_group (by unfold BitsOpcode; omega) low
  rw [op] at group
  generalize ins.args.val = args at group ⊢
  unfold lowerBits at group
  split at group
  all_goals first
    | omega
    | cases group
    | skip
  rename_i fail ms live size unit flags dst _
  obtain ⟨decoded, hflags, group⟩ := Option.bind_eq_some_iff.mp group
  try dsimp only at group
  split at group
  · rename_i all
    obtain ⟨sv, hs, group⟩ := Option.bind_eq_some_iff.mp group
    obtain ⟨d, hd, group⟩ := Option.bind_eq_some_iff.mp group
    obtain ⟨fl, hf, e⟩ := Option.bind_eq_some_iff.mp group
    obtain rfl := Option.some.inj e
    exact ⟨fail, ms, live, size, unit, flags, dst, sv, d, fl, rfl, hs, hd, hf, by rw [hflags]; rfl,
      .inl ⟨all, rfl⟩⟩
  · rename_i sized
    obtain ⟨sv, hs, group⟩ := Option.bind_eq_some_iff.mp group
    obtain ⟨sizeSrc, hsize, group⟩ := Option.bind_eq_some_iff.mp group
    obtain ⟨d, hd, group⟩ := Option.bind_eq_some_iff.mp group
    obtain ⟨fl, hf, e⟩ := Option.bind_eq_some_iff.mp group
    obtain rfl := Option.some.inj e
    exact ⟨fail, ms, live, size, unit, flags, dst, sv, d, fl, rfl, hs, hd, hf, by rw [hflags]; rfl,
      .inr ⟨sized, sizeSrc, hsize, rfl⟩⟩

/-- **`bs_skip_bits2` (120).** -/
theorem lower_skip_bits {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {l : List FullBeam.Instr}
    (op : ins.opcode.val = 120) (low : Frontend.lowerInstruction ctx pc ins = some l) :
    ∃ (fail ms size : beam.BeamArg) (unit : U64) (flags : beam.BeamArg) (sv sizeSrc : FullBeam.Src) (fl : Option Nat),
      ins.args.val = [fail, ms, size, .Unsigned unit, flags] ∧ ctx.src ms = some sv ∧ ctx.src size = some sizeSrc ∧
      ctx.failTarget fail = some fl ∧ l = [.exec (.bsSkip unit.val) [sv, sizeSrc] [] fl] := by
  obtain ⟨i, group, rfl⟩ := lower_bits_group (by unfold BitsOpcode; omega) low
  rw [op] at group
  generalize ins.args.val = args at group ⊢
  unfold lowerBits at group
  split at group
  all_goals first
    | omega
    | cases group
    | skip
  rename_i fail ms size unit flags _
  obtain ⟨decoded, hflags, group⟩ := Option.bind_eq_some_iff.mp group
  try dsimp only at group
  obtain ⟨sv, hs, group⟩ := Option.bind_eq_some_iff.mp group
  obtain ⟨sizeSrc, hsize, group⟩ := Option.bind_eq_some_iff.mp group
  obtain ⟨fl, hf, e⟩ := Option.bind_eq_some_iff.mp group
  obtain rfl := Option.some.inj e
  exact ⟨fail, ms, size, unit, flags, sv, sizeSrc, fl, rfl, hs, hsize, hf, rfl⟩

/-- **`bs_test_tail2` (121).** -/
theorem lower_test_tail {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {l : List FullBeam.Instr}
    (op : ins.opcode.val = 121) (low : Frontend.lowerInstruction ctx pc ins = some l) :
    ∃ (fail ms : beam.BeamArg) (width : U64) (sv : FullBeam.Src) (fl : Option Nat),
      ins.args.val = [fail, ms, .Unsigned width] ∧ ctx.src ms = some sv ∧ ctx.failTarget fail = some fl ∧
      l = [.exec (.bsEnsure width.val none) [sv] [] fl] := by
  obtain ⟨i, group, rfl⟩ := lower_bits_group (by unfold BitsOpcode; omega) low
  rw [op] at group
  generalize ins.args.val = args at group ⊢
  unfold lowerBits at group
  split at group
  all_goals first
    | omega
    | cases group
    | skip
  rename_i fail ms width _
  obtain ⟨sv, hs, group⟩ := Option.bind_eq_some_iff.mp group
  obtain ⟨fl, hf, e⟩ := Option.bind_eq_some_iff.mp group
  obtain rfl := Option.some.inj e
  exact ⟨fail, ms, width, sv, fl, rfl, hs, hf, rfl⟩

/-- **`bs_match_string` (132)**: the expected bits come from the module's string table. -/
theorem lower_match_string {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {l : List FullBeam.Instr}
    (op : ins.opcode.val = 132) (low : Frontend.lowerInstruction ctx pc ins = some l) :
    ∃ (fail ms : beam.BeamArg) (width offset : U64) (bytes : List UInt8) (sv : FullBeam.Src) (fl : Option Nat),
      ins.args.val = [fail, ms, .Unsigned width, .Unsigned offset] ∧
      stringBytes ctx offset.val ((width.val + 7) / 8) = some bytes ∧ ctx.src ms = some sv ∧
      ctx.failTarget fail = some fl ∧
      l = [.exec (.bsMatchBits ⟨(BitSlice.ofBytes bytes).bits.take width.val⟩) [sv] [] fl] := by
  obtain ⟨i, group, rfl⟩ := lower_bits_group (by unfold BitsOpcode; omega) low
  rw [op] at group
  generalize ins.args.val = args at group ⊢
  unfold lowerBits at group
  split at group
  all_goals first
    | omega
    | cases group
    | skip
  rename_i fail ms width offset _
  obtain ⟨bytes, hb, group⟩ := Option.bind_eq_some_iff.mp group
  obtain ⟨sv, hs, group⟩ := Option.bind_eq_some_iff.mp group
  obtain ⟨fl, hf, e⟩ := Option.bind_eq_some_iff.mp group
  obtain rfl := Option.some.inj e
  exact ⟨fail, ms, width, offset, bytes, sv, fl, rfl, hb, hs, hf, rfl⟩

end BeamcProofs.Top.LiftBitDecode
