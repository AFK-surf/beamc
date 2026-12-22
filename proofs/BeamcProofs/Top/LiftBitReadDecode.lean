import Batteries.Tactic.OpenPrivate
import BeamcProofs.Sim.BeamToSsa.LiftRelocBitstring
import BeamcProofs.Top.LiftOpcodeOrigin

/-! # How the F5 bit reads decode (`bs_get_utf*` / `bs_skip_utf*` 138–143, `bs_get_float2` 118)

The operand shapes are results, not premises: the reference front end refuses every other shape. It asks
for a nonzero failure label and a match context in an X or Y register.
-/

namespace BeamcProofs.Top.LiftBitReadDecode

open Aeneas Aeneas.Std beamc_core Spec
open BeamcProofs.Spec.FullMachine hiding callExt callLocal
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftLiteral (UtfBitKind)
open BeamcProofs

set_option maxHeartbeats 2000000

open private lowerBits lowerStructured lowerFrameAndTypes lowerFloat floatOp lowerBitsExtra lowerRecords
  lowerComparison lowerSingle bitsFlags from BeamcProofs.Frontend.DecodeInstructions

/-- The opcode of a UTF read (`get`) or skip. -/
def utfOpcode : Bool → UtfBitKind → Nat
  | true, .utf8 => 138
  | false, .utf8 => 139
  | true, .utf16 => 140
  | false, .utf16 => 141
  | true, .utf32 => 142
  | false, .utf32 => 143

/-- The encoding the source reads from the flags operand. `utf8` ignores its value. -/
def EncodingOf (ctx : Frontend.Context) (flags : beam.BeamArg) : UtfBitKind → UtfEncoding → Prop
  | .utf8, enc => enc = .utf8 ∧ ∃ v, flags = .Unsigned v
  | .utf16, enc => ∃ endian signed, bitsFlags ctx flags = some (endian, signed) ∧ enc = .utf16 endian
  | .utf32, enc => ∃ endian signed, bitsFlags ctx flags = some (endian, signed) ∧ enc = .utf32 endian

/-- A decoded real failure label. -/
theorem jumpTarget_some {ctx : Frontend.Context} {fail : beam.BeamArg} {pc : Nat}
    (h : ctx.jumpTarget fail = some pc) :
    ∃ label : U32, fail = .Label label ∧ label ≠ 0#u32 ∧ ctx.pc label.val = some pc := by
  cases fail with
  | Label v =>
    simp only [Frontend.Context.jumpTarget] at h
    split at h
    · cases h
    · rename_i nonzero
      exact ⟨v, rfl, fun e => nonzero (by rw [e]; rfl), h⟩
  | _ => cases h

/-- The F5 bit-read opcodes and `bs_init_writable` reach only their own group. -/
theorem lower_bits_extra_group {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr}
    {l : List FullBeam.Instr}
    (range : ins.opcode.val = 118 ∨ ins.opcode.val = 133 ∨ (138 ≤ ins.opcode.val ∧ ins.opcode.val ≤ 143))
    (low : Frontend.lowerInstruction ctx pc ins = some l) :
    ∃ i, lowerBitsExtra ctx ins.opcode.val ins.args.val = some i ∧ l = [i] := by
  generalize hop : ins.opcode.val = op at range low ⊢
  generalize hargs : ins.args.val = args at low ⊢
  have cases8 : op = 118 ∨ op = 133 ∨ op = 138 ∨ op = 139 ∨ op = 140 ∨ op = 141 ∨ op = 142 ∨ op = 143 := by omega
  have single : Frontend.lowerInstruction ctx pc ins = (lowerBitsExtra ctx op args).map fun i => [i] := by
    have none_right : ∀ x : Option FullBeam.Instr, (x <|> none) = x := fun x => by cases x <;> rfl
    have none_left : ∀ x : Option FullBeam.Instr, (none <|> x) = x := fun x => rfl
    have cmp : lowerComparison ctx op args = none := by
      unfold lowerComparison
      split
      · rcases cases8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · rfl
    have bits : lowerBits ctx op args = none := by
      unfold lowerBits
      rcases cases8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> split <;> first | rfl | omega | simp_all
    have structured : lowerStructured ctx op args = none := by
      unfold lowerStructured
      rcases cases8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> split <;> first | rfl | omega | simp_all
    have float : lowerFloat ctx op args = none := by
      unfold lowerFloat
      rcases cases8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> split <;> first | rfl | omega | simp_all
    have records : lowerRecords ctx op args = none := by
      unfold lowerRecords
      rcases cases8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> split <;> first | rfl | omega | simp_all
    have frame : lowerFrameAndTypes ctx op args = none := by
      unfold lowerFrameAndTypes
      rcases cases8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> split <;> first | rfl | omega | simp_all
    have chain : lowerSingle ctx pc op args = lowerBitsExtra ctx op args := by
      have groups : lowerSingle ctx pc op args = (lowerComparison ctx op args <|> lowerBits ctx op args <|>
          lowerStructured ctx op args <|> lowerFloat ctx op args <|> lowerBitsExtra ctx op args <|>
          lowerRecords ctx op args <|> lowerFrameAndTypes ctx op args) := by
        rcases cases8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [groups, cmp, bits, structured, float, records, frame, none_left, none_left, none_left, none_left,
        none_right, none_right]
    unfold Frontend.lowerInstruction
    rw [hop, hargs]
    rcases cases8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> split <;>
      first | omega | (rw [← chain])
  rw [single] at low
  obtain ⟨i, at_, rfl⟩ := Option.map_eq_some_iff.mp low
  exact ⟨i, at_, rfl⟩

/-- A match context operand. -/
private theorem context_some {ms : beam.BeamArg} {src : FullBeam.Src}
    (h : (Frontend.register ms).map FullBeam.Src.reg = some src) :
    ∃ n, Frontend.register ms = some n ∧ src = .reg n := by
  obtain ⟨n, at_, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨n, at_, rfl⟩

private theorem realFail_some {ctx : Frontend.Context} {fail : beam.BeamArg} {fl : Option Nat}
    (h : (ctx.jumpTarget fail).map some = some fl) :
    ∃ (label : U32) (pc : Nat), fail = .Label label ∧ label ≠ 0#u32 ∧ ctx.pc label.val = some pc ∧ fl = some pc := by
  obtain ⟨pc, at_, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨label, rfl, nonzero, pcAt⟩ := jumpTarget_some at_
  exact ⟨label, pc, rfl, nonzero, pcAt, rfl⟩

/-- **`bs_get_utf8/16/32` (138, 140, 142).** -/
theorem lower_get_utf {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {l : List FullBeam.Instr}
    (kind : UtfBitKind) (op : ins.opcode.val = utfOpcode true kind)
    (low : Frontend.lowerInstruction ctx pc ins = some l) :
    ∃ (label : U32) (ms : beam.BeamArg) (live : U64) (flags dst : beam.BeamArg) (n d failPc : Nat) (enc : UtfEncoding),
      ins.args.val = [.Label label, ms, .Unsigned live, flags, dst] ∧ label ≠ 0#u32 ∧
      ctx.pc label.val = some failPc ∧ Frontend.register ms = some n ∧ Frontend.register dst = some d ∧
      EncodingOf ctx flags kind enc ∧ l = [.exec (.bsGetUtf enc false) [.reg n] [d] (some failPc)] := by
  obtain ⟨i, group, rfl⟩ := lower_bits_extra_group (by rw [op]; cases kind <;> decide) low
  rw [op] at group
  generalize ins.args.val = args at group ⊢
  unfold lowerBitsExtra at group
  dsimp only at group
  cases kind
  all_goals
    simp only [utfOpcode] at group
    split at group
    all_goals first
      | omega
      | cases group
      | skip
  · rename_i fail ms live flags dst _
    obtain ⟨src, hs, group⟩ := Option.bind_eq_some_iff.mp group
    obtain ⟨d, hd, group⟩ := Option.bind_eq_some_iff.mp group
    obtain ⟨fl, hf, e⟩ := Option.bind_eq_some_iff.mp group
    obtain rfl := Option.some.inj e
    obtain ⟨n, hn, rfl⟩ := context_some hs
    obtain ⟨label, failPc, rfl, nonzero, pcAt, rfl⟩ := realFail_some hf
    exact ⟨label, ms, live, _, dst, n, d, failPc, .utf8, rfl, nonzero, pcAt, hn, hd, ⟨rfl, _, rfl⟩, rfl⟩
  all_goals
    rename_i fail ms live flags dst _
    obtain ⟨⟨endian, signed⟩, hflags, group⟩ := Option.bind_eq_some_iff.mp group
    obtain ⟨src, hs, group⟩ := Option.bind_eq_some_iff.mp group
    obtain ⟨d, hd, group⟩ := Option.bind_eq_some_iff.mp group
    obtain ⟨fl, hf, e⟩ := Option.bind_eq_some_iff.mp group
    obtain rfl := Option.some.inj e
    obtain ⟨n, hn, rfl⟩ := context_some hs
    obtain ⟨label, failPc, rfl, nonzero, pcAt, rfl⟩ := realFail_some hf
    exact ⟨label, ms, live, flags, dst, n, d, failPc, _, rfl, nonzero, pcAt, hn, hd,
      ⟨endian, signed, hflags, rfl⟩, rfl⟩

/-- **`bs_skip_utf8/16/32` (139, 141, 143).** -/
theorem lower_skip_utf {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {l : List FullBeam.Instr}
    (kind : UtfBitKind) (op : ins.opcode.val = utfOpcode false kind)
    (low : Frontend.lowerInstruction ctx pc ins = some l) :
    ∃ (label : U32) (ms : beam.BeamArg) (live : U64) (flags : beam.BeamArg) (n failPc : Nat) (enc : UtfEncoding),
      ins.args.val = [.Label label, ms, .Unsigned live, flags] ∧ label ≠ 0#u32 ∧
      ctx.pc label.val = some failPc ∧ Frontend.register ms = some n ∧
      EncodingOf ctx flags kind enc ∧ l = [.exec (.bsGetUtf enc true) [.reg n] [] (some failPc)] := by
  obtain ⟨i, group, rfl⟩ := lower_bits_extra_group (by rw [op]; cases kind <;> decide) low
  rw [op] at group
  generalize ins.args.val = args at group ⊢
  unfold lowerBitsExtra at group
  dsimp only at group
  cases kind
  all_goals
    simp only [utfOpcode] at group
    split at group
    all_goals first
      | omega
      | cases group
      | skip
  · rename_i fail ms live flags _
    obtain ⟨src, hs, group⟩ := Option.bind_eq_some_iff.mp group
    obtain ⟨fl, hf, e⟩ := Option.bind_eq_some_iff.mp group
    obtain rfl := Option.some.inj e
    obtain ⟨n, hn, rfl⟩ := context_some hs
    obtain ⟨label, failPc, rfl, nonzero, pcAt, rfl⟩ := realFail_some hf
    exact ⟨label, ms, live, _, n, failPc, .utf8, rfl, nonzero, pcAt, hn, ⟨rfl, _, rfl⟩, rfl⟩
  all_goals
    rename_i fail ms live flags _
    obtain ⟨⟨endian, signed⟩, hflags, group⟩ := Option.bind_eq_some_iff.mp group
    obtain ⟨src, hs, group⟩ := Option.bind_eq_some_iff.mp group
    obtain ⟨fl, hf, e⟩ := Option.bind_eq_some_iff.mp group
    obtain rfl := Option.some.inj e
    obtain ⟨n, hn, rfl⟩ := context_some hs
    obtain ⟨label, failPc, rfl, nonzero, pcAt, rfl⟩ := realFail_some hf
    exact ⟨label, ms, live, flags, n, failPc, _, rfl, nonzero, pcAt, hn, ⟨endian, signed, hflags, rfl⟩, rfl⟩

/-- **`bs_get_float2` (118).** -/
theorem lower_get_float {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {l : List FullBeam.Instr}
    (op : ins.opcode.val = 118) (low : Frontend.lowerInstruction ctx pc ins = some l) :
    ∃ (label : U32) (ms : beam.BeamArg) (live : U64) (size : beam.BeamArg) (unit : U64) (flags dst : beam.BeamArg)
      (n d failPc : Nat) (sizeSrc : FullBeam.Src) (endian : Endian) (signed : Bool),
      ins.args.val = [.Label label, ms, .Unsigned live, size, .Unsigned unit, flags, dst] ∧ label ≠ 0#u32 ∧
      ctx.pc label.val = some failPc ∧ Frontend.register ms = some n ∧ ctx.src size = some sizeSrc ∧
      Frontend.register dst = some d ∧ bitsFlags ctx flags = some (endian, signed) ∧
      l = [.exec (.bsGetFloat unit.val endian) [.reg n, sizeSrc] [d] (some failPc)] := by
  obtain ⟨i, group, rfl⟩ := lower_bits_extra_group (.inl op) low
  rw [op] at group
  generalize ins.args.val = args at group ⊢
  unfold lowerBitsExtra at group
  dsimp only at group
  split at group
  all_goals first
    | omega
    | cases group
    | skip
  rename_i fail ms live size unit flags dst _
  obtain ⟨⟨endian, signed⟩, hflags, group⟩ := Option.bind_eq_some_iff.mp group
  obtain ⟨src, hs, group⟩ := Option.bind_eq_some_iff.mp group
  obtain ⟨sizeSrc, hsize, group⟩ := Option.bind_eq_some_iff.mp group
  obtain ⟨d, hd, group⟩ := Option.bind_eq_some_iff.mp group
  obtain ⟨fl, hf, e⟩ := Option.bind_eq_some_iff.mp group
  obtain rfl := Option.some.inj e
  obtain ⟨n, hn, rfl⟩ := context_some hs
  obtain ⟨label, failPc, rfl, nonzero, pcAt, rfl⟩ := realFail_some hf
  exact ⟨label, ms, live, size, unit, flags, dst, n, d, failPc, sizeSrc, endian, signed, rfl, nonzero, pcAt, hn,
    hsize, hd, hflags, rfl⟩

/-- **`bs_init_writable` (133)**: `x0` becomes an empty bitstring. -/
theorem lower_init_writable {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr}
    {l : List FullBeam.Instr} (op : ins.opcode.val = 133)
    (low : Frontend.lowerInstruction ctx pc ins = some l) :
    ins.args.val = [] ∧ l = [.exec .move [.lit (.bitstring ⟨[]⟩)] [0] none] := by
  obtain ⟨i, group, rfl⟩ := lower_bits_extra_group (.inr (.inl op)) low
  rw [op] at group
  generalize ins.args.val = args at group ⊢
  unfold lowerBitsExtra at group
  dsimp only at group
  split at group
  all_goals first
    | omega
    | (obtain rfl := Option.some.inj group; exact ⟨rfl, rfl⟩)
    | cases group

end BeamcProofs.Top.LiftBitReadDecode
