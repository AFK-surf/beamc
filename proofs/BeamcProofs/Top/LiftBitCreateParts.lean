import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftBitCreateRows
import BeamcProofs.Top.LiftBitGetSites
import BeamcProofs.Top.LiftBitStringSite

/-! # The segment list of a `bs_create_bin`, decoded and lifted

Both the reference front end (`lowerBinSegments`) and the lifter (`lift_bs_segments`) walk the operand list six at a
time. `Segments` relates the two walks: a string copies the same bytes on both sides; every other segment reads its
value, and a size the source decodes too (`SegLink.both`) or not (an appended binary, a UTF segment).
`segments_of_loop` gives it for every list the front end decodes. The lifter keeps 32 bits of a unit; the decoder
refuses a wider one (`decoded_units`).
-/

namespace BeamcProofs.Top.LiftBitCreateParts

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result ControlFlow Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Extracted.CoreToFullSsa (createBinSegment utfBinSegment createBinWithUtf)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftBitCreatePairs (SegPair)
open BeamcProofs.Top.LiftBitDecode
open BeamcProofs.Top.LiftBitStringSite (byte_range cast_within)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

open private bitsFlags atomName stringBytes nonnegativeImmediate lowerBinSegment lowerBinSegments lowerBits
  from BeamcProofs.Frontend.DecodeInstructions
open private offsetArg continueSegment continue_segment_success segmentKind segmentBytes readSegmentString
  readSegmentValues readSegmentKind segmentDefault readSegment liftSegment lift_segment_eq checked_step_value
  segmentLoopBody segment_loop_step
  from BeamcProofs.Sim.BeamToSsa.LiftRelocBitLoops

set_option maxHeartbeats 2000000

/-! ## The source decode -/

/-- **`bs_create_bin` (177).** -/
theorem lower_create_bin {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {l : List FullBeam.Instr}
    (op : ins.opcode.val = 177) (low : Frontend.lowerInstruction ctx pc ins = some l) :
    ∃ (fail heap : beam.BeamArg) (live unit : U64) (dst : beam.BeamArg) (items : alloc.vec.Vec beam.BeamArg)
      (segs : List BinSegment) (srcs : List FullBeam.Src) (d : Nat) (fl : Option Nat),
      ins.args.val = [fail, heap, .Unsigned live, .Unsigned unit, dst, .List items] ∧
      lowerBinSegments ctx items.val = some (segs, srcs) ∧ Frontend.register dst = some d ∧
      ctx.failTarget fail = some fl ∧ l = [.exec (.bsCreateBin segs) srcs [d] fl] := by
  obtain ⟨i, group, rfl⟩ := lower_bits_group (by unfold BitsOpcode; omega) low
  rw [op] at group
  generalize ins.args.val = args at group ⊢
  unfold lowerBits at group
  split at group
  all_goals first
    | omega
    | cases group
    | skip
  rename_i fail heap live unit dst items _
  obtain ⟨⟨segs, srcs⟩, hsegs, group⟩ := Option.bind_eq_some_iff.mp group
  obtain ⟨d, hd, group⟩ := Option.bind_eq_some_iff.mp group
  obtain ⟨fl, hf, e⟩ := Option.bind_eq_some_iff.mp group
  obtain rfl := Option.some.inj e
  exact ⟨fail, heap, live, unit, dst, items, segs, srcs, d, fl, rfl, hsegs, hd, hf, rfl⟩

/-- One group of six in the decoded list. -/
theorem lower_segments_cons {ctx : Frontend.Context} {kind segment unitArg flags value size : beam.BeamArg}
    {rest : List beam.BeamArg} {segs : List BinSegment} {srcs : List FullBeam.Src}
    (low : lowerBinSegments ctx (kind :: segment :: unitArg :: flags :: value :: size :: rest) =
      some (segs, srcs)) :
    ∃ (unit : Nat) (called : String) (a : BinSegment) (own : List FullBeam.Src) (tail : List BinSegment)
      (restSrcs : List FullBeam.Src),
      nonnegativeImmediate unitArg = some unit ∧ atomName ctx.module kind = some called ∧
      lowerBinSegment ctx called unit flags value size = some (a, own) ∧
      lowerBinSegments ctx rest = some (tail, restSrcs) ∧ segs = a :: tail ∧ srcs = own ++ restSrcs := by
  rw [lowerBinSegments] at low
  obtain ⟨_, _, low⟩ := Option.bind_eq_some_iff.mp low
  obtain ⟨unit, hunit, low⟩ := Option.bind_eq_some_iff.mp low
  obtain ⟨called, hname, low⟩ := Option.bind_eq_some_iff.mp low
  obtain ⟨⟨a, own⟩, hseg, low⟩ := Option.bind_eq_some_iff.mp low
  obtain ⟨⟨tail, restSrcs⟩, htail, low⟩ := Option.bind_eq_some_iff.mp low
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj low)
  exact ⟨unit, called, a, own, tail, restSrcs, hunit, hname, hseg, htail, rfl, rfl⟩

/-- The atom that names a segment kind. -/
def kindName : ssa.BsKind → String
  | .Integer => "integer"
  | .Float => "float"
  | .Binary => "binary"
  | .Utf8 => "utf8"
  | .Utf16 => "utf16"
  | .Utf32 => "utf32"
  | .String => "string"
  | .Append => "append"
  | .PrivateAppend => "private_append"

/-- The source segment of a kind, with the operands it reads. -/
inductive SegSource (ctx : Frontend.Context) (unit : Nat) (value size : beam.BeamArg) (endian : Endian) :
    ssa.BsKind → BinSegment → List FullBeam.Src → Prop
  | string {off len : Nat} {bytes : List UInt8} : nonnegativeImmediate value = some off →
      nonnegativeImmediate size = some len → stringBytes ctx off len = some bytes →
      SegSource ctx unit value size endian .String (.string bytes) []
  | append {sv : FullBeam.Src} : ctx.src value = some sv →
      SegSource ctx unit value size endian .Append (.bits (.defaultSize unit)) [sv]
  | privateAppend {sv : FullBeam.Src} : ctx.src value = some sv →
      SegSource ctx unit value size endian .PrivateAppend (.bits (.defaultSize unit)) [sv]
  | utf8 {sv : FullBeam.Src} : ctx.src value = some sv →
      SegSource ctx unit value size endian .Utf8 .utf8 [sv]
  | utf16 {sv : FullBeam.Src} : ctx.src value = some sv →
      SegSource ctx unit value size endian .Utf16 (.utf16 endian) [sv]
  | utf32 {sv : FullBeam.Src} : ctx.src value = some sv →
      SegSource ctx unit value size endian .Utf32 (.utf32 endian) [sv]
  | integer {sv ss : FullBeam.Src} : ctx.src value = some sv → ctx.src size = some ss →
      SegSource ctx unit value size endian .Integer (.integer (.fromOperand unit) endian) [sv, ss]
  | whole {sv ss : FullBeam.Src} : atomName ctx.module size = some "all" → ctx.src value = some sv →
      ctx.src size = some ss → SegSource ctx unit value size endian .Binary (.bits (.wholeFromOperand unit)) [sv, ss]
  | binary {sv ss : FullBeam.Src} : atomName ctx.module size ≠ some "all" → ctx.src value = some sv →
      ctx.src size = some ss → SegSource ctx unit value size endian .Binary (.bits (.fromOperand unit)) [sv, ss]
  | float {sv ss : FullBeam.Src} : ctx.src value = some sv → ctx.src size = some ss →
      SegSource ctx unit value size endian .Float (.float (.fromOperand unit) endian) [sv, ss]

theorem segment_source {ctx : Frontend.Context} {bk : ssa.BsKind} {unit : Nat} {flags value size : beam.BeamArg}
    {a : BinSegment} {own : List FullBeam.Src}
    (low : lowerBinSegment ctx (kindName bk) unit flags value size = some (a, own)) :
    ∃ endian signed, bitsFlags ctx flags = some (endian, signed) ∧ SegSource ctx unit value size endian bk a own := by
  generalize hk : kindName bk = called at low
  unfold lowerBinSegment at low
  obtain ⟨⟨endian, signed⟩, hflags, low⟩ := Option.bind_eq_some_iff.mp low
  refine ⟨endian, signed, hflags, ?_⟩
  dsimp only at low
  split at low
  all_goals first
    | (cases low; done)
    | (cases bk <;> first
        | (exfalso; simp [kindName] at hk; done)
        | skip)
  all_goals first
    | -- a value and a size
      (obtain ⟨sv, hv, low⟩ := Option.bind_eq_some_iff.mp low
       obtain ⟨ss, hs, low⟩ := Option.bind_eq_some_iff.mp low
       have e := Option.some.inj low
       first
         | (obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
            first | exact .integer hv hs | exact .float hv hs)
         | (by_cases all : atomName ctx.module size = some "all"
            · rw [if_pos all] at e
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
              exact .whole all hv hs
            · rw [if_neg all] at e
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
              exact .binary all hv hs))
    | -- a value alone
      (obtain ⟨sv, hv, low⟩ := Option.bind_eq_some_iff.mp low
       obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj low)
       first
         | exact .append hv
         | exact .privateAppend hv
         | exact .utf8 hv
         | exact .utf16 hv
         | exact .utf32 hv)
    | -- a string
      (obtain ⟨off, ho, low⟩ := Option.bind_eq_some_iff.mp low
       obtain ⟨len, hl, low⟩ := Option.bind_eq_some_iff.mp low
       obtain ⟨bytes, hb, low⟩ := Option.bind_eq_some_iff.mp low
       obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj low)
       exact .string ho hl hb)

/-! ## Names -/

theorem str_eq_bytes {a b : Str} {same : Bool} (run : Str.Insts.CoreCmpPartialEqStr.eq a b = ok same) :
    same = true ↔ a.val = b.val := by
  unfold Str.Insts.CoreCmpPartialEqStr.eq at run
  rw [← Result.ok_injective run]
  simp

/-- The lifter's name of an atom operand has the bytes of the source's. -/
theorem atom_name_bytes {ctx : Frontend.Context} {input : LiftInput} (sameModule : ctx.module = input.m)
    {st : FnLift} {arg : beam.BeamArg} {nm : Str} {called : String} (named : FnLift.atom_name st input arg = ok nm)
    (source : atomName ctx.module arg = some called) : nm.val = beamc_core.utf8Bytes called := by
  cases arg
  case Atom i =>
    simp only [FnLift.atom_name, lift, bind_ok] at named
    obtain ⟨str, sAt, named⟩ := (bind_eq_ok _ _ _).mp named
    obtain ⟨inside, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ sAt
    have at' : ctx.module.atoms.val[i.val]? = some input.m.atoms.val[(UScalar.cast .Usize i).val] := by
      rw [sameModule, ← BeamcProofs.Lift.AtomTable.cast_u32_usize i]; exact List.getElem?_eq_getElem inside
    simp only [atomName, at'] at source
    rw [← Option.some.inj source]
    unfold alloc.string.String.Insts.CoreOpsDerefDerefStr.deref at named
    split at named
    · obtain rfl := (Result.ok_injective named).symm
      rw [Slice.from_val]
    · simp at named
  all_goals simp [atomName] at source

/-- One comparison of the lifter's kind test. -/
theorem kind_test {nm l : Str} {called literal : String} {bk k : ssa.BsKind} {rest : Result (Option ssa.BsKind)}
    (bytes : nm.val = beamc_core.utf8Bytes called) (known : beamc_core.utf8Bytes literal = l.val)
    (run : (do let same ← Str.Insts.CoreCmpPartialEqStr.eq nm l; if same then ok (some k) else rest) =
      ok (some bk)) : (called = literal ∧ bk = k) ∨ rest = ok (some bk) := by
  obtain ⟨same, compared, run⟩ := (bind_eq_ok _ _ _).mp run
  have iff := str_eq_bytes compared
  cases same with
  | true =>
    refine .inl ⟨BeamcProofs.Lift.AtomTable.utf8Bytes_inj ?_, ?_⟩
    · rw [← bytes, known]; exact iff.mp rfl
    · simp only [if_true] at run
      exact (Option.some.inj (Result.ok_injective run)).symm
  | false => exact .inr (by simpa using run)

/-- The lifter's kind is the one the source names. -/
theorem segment_kind_name {nm : Str} {called : String} {bk : ssa.BsKind} (bytes : nm.val = beamc_core.utf8Bytes called)
    (run : segmentKind nm = ok (some bk)) : called = kindName bk := by
  unfold segmentKind at run
  rcases kind_test (literal := "integer") bytes (by first | rfl | decide +kernel) run with ⟨rfl, rfl⟩ | run
  · rfl
  rcases kind_test (literal := "binary") bytes (by first | rfl | decide +kernel) run with ⟨rfl, rfl⟩ | run
  · rfl
  rcases kind_test (literal := "float") bytes (by first | rfl | decide +kernel) run with ⟨rfl, rfl⟩ | run
  · rfl
  rcases kind_test (literal := "string") bytes (by first | rfl | decide +kernel) run with ⟨rfl, rfl⟩ | run
  · rfl
  rcases kind_test (literal := "utf8") bytes (by first | rfl | decide +kernel) run with ⟨rfl, rfl⟩ | run
  · rfl
  rcases kind_test (literal := "utf16") bytes (by first | rfl | decide +kernel) run with ⟨rfl, rfl⟩ | run
  · rfl
  rcases kind_test (literal := "utf32") bytes (by first | rfl | decide +kernel) run with ⟨rfl, rfl⟩ | run
  · rfl
  rcases kind_test (literal := "append") bytes (by first | rfl | decide +kernel) run with ⟨rfl, rfl⟩ | run
  · rfl
  rcases kind_test (literal := "private_append") bytes (by first | rfl | decide +kernel) run with ⟨rfl, rfl⟩ | run
  · rfl
  cases Result.ok_injective run

/-! ## Comparisons of kinds -/

theorem kind_eq {a b : ssa.BsKind} {same : Bool}
    (run : BeamcCore.Lift.ssa.BsKind.Insts.CoreCmpPartialEqBsKind.eq a b = ok same) : same = true ↔ a = b := by
  unfold BeamcCore.Lift.ssa.BsKind.Insts.CoreCmpPartialEqBsKind.eq at run
  rw [← Result.ok_injective run]
  cases a <;> cases b <;> first
    | (simp [read_discriminant, ssa.BsKind.read_discriminant]; done)
    | (simp [read_discriminant, ssa.BsKind.read_discriminant] <;> first | decide | scalar_tac)

theorem kind_ne {a b : ssa.BsKind} {differ : Bool}
    (run : core.cmp.PartialEq.ne.trait_default BeamcCore.Lift.ssa.BsKind.Insts.CoreCmpPartialEqBsKind a b =
      ok differ) : differ = true ↔ a ≠ b := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at run
  obtain ⟨same, compared, run⟩ := (bind_eq_ok _ _ _).mp run
  have iff := kind_eq compared
  rw [← Result.ok_injective run]
  cases same <;> simp_all

/-- The default size of a binary segment is the literal `all`. -/
theorem default_binary {default : Option Str} (run : segmentDefault .Binary = ok default) :
    default = some (toStr "all") := by
  unfold segmentDefault at run
  obtain ⟨same, compared, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := (kind_eq compared).mpr rfl
  simp only [if_true] at run
  exact (Result.ok_injective run).symm

/-! ## Flags -/

theorem default_flag_val : ssa.BS_FLAG_DEFAULT_SIZE.val = 256 := by
  unfold ssa.BS_FLAG_DEFAULT_SIZE; rfl

/-- The size flag is `0` or the default-size bit. -/
theorem size_flag_range {st : FnLift} {input : LiftInput} {arg : beam.BeamArg} {default : Option Str} {idx : Usize}
    {sf : U32} (run : FnLift.bs_default_size_flag st input arg default idx = ok (.Ok sf)) :
    sf.val = 0 ∨ sf.val = 256 := by
  cases default with
  | none => exact .inl (by rw [size_flag_none run]; rfl)
  | some d =>
    unfold FnLift.bs_default_size_flag at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run
    · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      dsimp only at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      split at run
      · rw [← core.result.Result.Ok.inj (Result.ok_injective run)]
        exact .inr default_flag_val
      · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        split at run
        · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          cases Result.ok_injective run
        · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          split at run
          · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
            cases Result.ok_injective run
          · rw [← core.result.Result.Ok.inj (Result.ok_injective run)]
            exact .inl rfl
    · rw [← core.result.Result.Ok.inj (Result.ok_injective run)]
      exact .inl rfl

/-- The size flag of a binary segment marks exactly the literal size `all`. -/
theorem size_flag_all {ctx : Frontend.Context} {input : LiftInput} (sameModule : ctx.module = input.m)
    {st : FnLift} {arg : beam.BeamArg} {idx : Usize} {sf : U32}
    (run : FnLift.bs_default_size_flag st input arg (some (toStr "all")) idx = ok (.Ok sf)) :
    sf.val.testBit 8 = true ↔ atomName ctx.module arg = some "all" := by
  unfold FnLift.bs_default_size_flag at run
  obtain ⟨isAtom, decided, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · obtain ⟨nm, named, run⟩ := (bind_eq_ok _ _ _).mp run
    dsimp only at run
    obtain ⟨same, compared, run⟩ := (bind_eq_ok _ _ _).mp run
    cases same with
    | true =>
      simp only [if_true] at run
      rw [← core.result.Result.Ok.inj (Result.ok_injective run), default_flag_val]
      exact ⟨fun _ => LiftBitGetSites.atom_name_all sameModule named compared, fun _ => by decide⟩
    | false =>
      have other : atomName ctx.module arg ≠ some "all" := fun all => by
        have bytes := atom_name_bytes sameModule named all
        have := (str_eq_bytes compared).mpr (bytes.trans LiftBitGetSites.all_bytes)
        cases this
      simp only [Bool.false_eq_true, if_false] at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      split at run
      · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        cases Result.ok_injective run
      · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        split at run
        · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          cases Result.ok_injective run
        · rw [← core.result.Result.Ok.inj (Result.ok_injective run)]
          exact ⟨fun bit => by simp at bit, fun all => absurd all other⟩
  · rename_i notAtom
    have other : atomName ctx.module arg ≠ some "all" := by
      cases arg
      case Atom i => exact absurd (Result.ok_injective decided).symm notAtom
      all_goals simp [atomName]
    rw [← core.result.Result.Ok.inj (Result.ok_injective run)]
    exact ⟨fun bit => by simp at bit, fun all => absurd all other⟩

/-- The three flags of a literal list are below bit 8. -/
theorem literal_flag_high {st : FnLift} {input : LiftInput} {node flag : U32}
    (run : FnLift.literal_flag st input node = ok (some flag)) : flag.val.testBit 8 = false := by
  unfold FnLift.literal_flag at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · rw [← Option.some.inj (Result.ok_injective run)]
    unfold BeamcCore.Lift.ssa.BS_FLAG_LITTLE; decide
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · rw [← Option.some.inj (Result.ok_injective run)]
    unfold ssa.BS_FLAG_SIGNED; decide
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · rw [← Option.some.inj (Result.ok_injective run)]
    unfold BeamcCore.Lift.ssa.BS_FLAG_NATIVE; decide
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · rw [← Option.some.inj (Result.ok_injective run)]
    decide
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · rw [← Option.some.inj (Result.ok_injective run)]
    decide
  cases Result.ok_injective run

/-- **A decoded flag word leaves the default-size bit clear.** -/
theorem flags_high {ctx : Frontend.Context} {input : LiftInput} {st : FnLift} {flagsArg : beam.BeamArg} {idx : Usize}
    {decoded : Endian × Bool} {flags : U32} (source : bitsFlags ctx flagsArg = some decoded)
    (run : FnLift.bs_flags st input flagsArg idx = ok (.Ok flags)) : flags.val.testBit 8 = false := by
  cases flagsArg with
  | Unsigned v =>
    have masked : v.val &&& 22 = v.val := by
      unfold bitsFlags at source
      dsimp only at source
      split at source
      · assumption
      · cases source
    simp only [FnLift.bs_flags] at run
    split at run
    · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
    · simp only [lift, bind_ok] at run
      rw [← core.result.Result.Ok.inj (Result.ok_injective run), UScalar.cast_val_eq]
      have small : v.val ≤ 22 := by rw [← masked]; exact Nat.and_le_right
      rw [Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)]
      exact Nat.testBit_lt_two_pow (by omega)
  | Nil =>
    simp only [FnLift.bs_flags] at run
    rw [← core.result.Result.Ok.inj (Result.ok_injective run)]
    decide
  | LiteralRef i =>
    simp only [FnLift.bs_flags] at run
    obtain ⟨root, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨word, closed⟩, looped, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [uncurry_apply_pair] at run
    split at run
    · obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
      unfold FnLift.bs_flags_loop at looped
      refine BeamcProofs.Opt.Escape.loop_success _ (fun x => x.1.val.testBit 8 = false)
        (fun y => y.1.val.testBit 8 = false) ?_ ?_ _ _ (by first | rfl | decide | simp) looped
      · rintro ⟨fw, cur, guard, cl⟩ ⟨fw', cur', guard', cl'⟩ held step
        simp only [uncurry_apply_pair, FnLift.bs_flags_loop.body] at step
        split at step
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨o, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases o with
          | none =>
            obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨rfl, _⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
            exact held
          | some p =>
            obtain ⟨head, tail⟩ := p
            simp only [uncurry_apply_pair] at step
            obtain ⟨o1, flagRun, step⟩ := (bind_eq_ok _ _ _).mp step
            cases o1 with
            | none =>
              obtain ⟨rfl, _⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
              exact held
            | some flag =>
              simp only [lift, bind_ok] at step
              obtain ⟨rfl, _⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
              show (fw ||| flag).val.testBit 8 = false
              have kept : fw.val.testBit 8 = false := held
              rw [UScalar.val_or, Nat.testBit_or, literal_flag_high flagRun, kept, Bool.or_false]
        · cases Result.ok_injective step
      · rintro ⟨fw, cur, guard, cl⟩ ⟨fw', cl'⟩ held step
        simp only [uncurry_apply_pair, FnLift.bs_flags_loop.body] at step
        split at step
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨o, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases o with
          | none =>
            obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
            cases Result.ok_injective step
          | some p =>
            obtain ⟨head, tail⟩ := p
            simp only [uncurry_apply_pair] at step
            obtain ⟨o1, _, step⟩ := (bind_eq_ok _ _ _).mp step
            cases o1 with
            | none => cases Result.ok_injective step
            | some flag =>
              simp only [lift, bind_ok] at step
              cases Result.ok_injective step
        · obtain ⟨rfl, _⟩ := Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective step))
          exact held
    · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
  | _ => simp [bitsFlags] at source

/-! ## Immediates -/

/-- The lifter's nonnegative immediate is the source's. -/
theorem uarg_value {st : FnLift} {input : LiftInput} {arg : beam.BeamArg} {idx : Usize} {n : Nat} {w : U64}
    (source : nonnegativeImmediate arg = some n) (run : FnLift.uarg st input arg idx = ok (.Ok w)) : w.val = n := by
  cases arg
  case Unsigned v =>
    simp only [nonnegativeImmediate, Option.some.injEq] at source
    simp only [FnLift.uarg] at run
    rw [← core.result.Result.Ok.inj (Result.ok_injective run)]
    exact source
  case LiteralInt v =>
    simp only [nonnegativeImmediate] at source
    split at source
    · rename_i nonneg
      simp only [FnLift.uarg] at run
      split at run
      · simp only [lift, bind_ok] at run
        rw [← core.result.Result.Ok.inj (Result.ok_injective run), ← Option.some.inj source, IScalar.hcast_val_eq]
        have hb : v.val < 2 ^ 63 := by scalar_tac
        simp only [UScalarTy.numBits]
        omega
      · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        cases Result.ok_injective run
    · cases source
  all_goals simp [nonnegativeImmediate] at source

/-- An operand that passed the decoder's 32-bit test. -/
theorem fits_value {items : Slice beam.BeamArg} {pos : Usize} {arg : beam.BeamArg} {n : Nat}
    (run : beam.validate.fits_u32_at items pos = ok true) (found : items.val[pos.val]? = some arg)
    (source : nonnegativeImmediate arg = some n) : n ≤ U32.max := by
  have most : (core.num.U32.MAX : U32).val = 4294967295 := by
    simp [core.num.U32.MAX, U32.max, U32.rMax, U32.numBits]
  have limit : (U32.max : Nat) = 4294967295 := by simp [U32.max, U32.rMax, U32.numBits]
  have inside : pos.val < items.val.length := (List.getElem?_eq_some_iff.mp found).1
  unfold beam.validate.fits_u32_at at run
  dsimp only at run
  split at run
  · rename_i past
    exfalso
    have : (Slice.len items).val ≤ pos.val := past
    rw [Slice.len_val] at this
    simp only [Slice.length] at this
    omega
  · rw [LiftB0Tuple.index_usize_of_getElem _ pos arg found, bind_ok] at run
    cases arg
    case Unsigned v =>
      simp only [lift, bind_ok] at run
      have le : v.val ≤ (UScalar.cast .U64 core.num.U32.MAX : U64).val := by
        simpa using Result.ok_injective run
      rw [UScalar.cast_val_eq, most] at le
      simp only [nonnegativeImmediate, Option.some.injEq] at source
      have := Nat.mod_le 4294967295 (2 ^ UScalarTy.U64.numBits)
      omega
    case LiteralInt v =>
      simp only [lift, bind_ok] at run
      have le : v.val ≤ (UScalar.hcast .I64 core.num.U32.MAX : I64).val := by
        simpa using Result.ok_injective run
      have cast : (UScalar.hcast .I64 core.num.U32.MAX : I64).val = 4294967295 := by
        first
          | (rw [UScalar.hcast_val_eq, most]; rfl)
          | (rw [UScalar.hcast_val_eq, most]; simp [IScalarTy.numBits]; done)
          | (simp [UScalar.hcast_val_eq, most, IScalarTy.numBits, Int.bmod]; done)
      rw [cast] at le
      simp only [nonnegativeImmediate] at source
      split at source
      · have := Option.some.inj source
        omega
      · cases source
    all_goals simp [nonnegativeImmediate] at source

/-- The units of a list of groups of six fit in 32 bits. -/
def UnitsFit (items : List beam.BeamArg) : Prop :=
  ∀ (k : Nat) (arg : beam.BeamArg) (n : Nat), k % 6 = 0 → items[k + 2]? = some arg →
    nonnegativeImmediate arg = some n → n ≤ U32.max

theorem groups_fit_units {items : Slice beam.BeamArg} : ∀ (n : Nat) (k : Usize), items.val.length - k.val = n →
    beam.validate.groups_fit_u32_loop items 6#usize 2#usize 3#usize true k = ok true →
    ∀ (j : Nat) (arg : beam.BeamArg) (v : Nat), k.val ≤ j → (j - k.val) % 6 = 0 →
      items.val[j + 2]? = some arg → nonnegativeImmediate arg = some v → v ≤ U32.max := by
  intro n
  -- a list refused once stays refused
  have refused : ∀ k : Usize, items.val.length ≤ k.val →
      beam.validate.groups_fit_u32_loop items 6#usize 2#usize 3#usize false k = ok false := by
    intro k past
    rw [beam.validate.groups_fit_u32_loop]
    have : ¬ k < Slice.len items := by
      intro inside
      have : k.val < (Slice.len items).val := inside
      rw [Slice.len_val] at this
      simp only [Slice.length] at this
      omega
    simp only [this, if_false]
  have lenVal : (Slice.len items).val = items.val.length := Slice.len_val items
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k rem run j arg v after steps found source
    have jInside : j + 2 < items.val.length := (List.getElem?_eq_some_iff.mp found).1
    rw [beam.validate.groups_fit_u32_loop] at run
    have inside : k < Slice.len items := by
      show k.val < (Slice.len items).val
      omega
    simp only [inside, if_true] at run
    obtain ⟨p, pAt, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨b, fits, run⟩ := (bind_eq_ok _ _ _).mp run
    have pVal := LiftLiteral.usize_add_val pAt
    cases b with
    | false =>
      simp only [Bool.false_eq_true, if_false] at run
      rw [refused (Slice.len items) (by omega)] at run
      cases Result.ok_injective run
    | true =>
      simp only [if_true] at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨b1, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases b1 with
      | false =>
        simp only [Bool.false_eq_true, if_false] at run
        rw [refused (Slice.len items) (by omega)] at run
        cases Result.ok_injective run
      | true =>
        simp only [if_true] at run
        obtain ⟨next, nextAt, run⟩ := (bind_eq_ok _ _ _).mp run
        have nextVal := LiftLiteral.usize_add_val nextAt
        have two : (2#usize : Usize).val = 2 := by simp
        have six : (6#usize : Usize).val = 6 := by simp
        by_cases here : j = k.val
        · subst here
          exact fits_value fits (by rw [pVal, two]; exact found) source
        · exact ih (items.val.length - next.val) (by omega) next rfl run j arg v (by omega) (by omega) found source

/-- **The units of a decoded `bs_create_bin` fit in 32 bits** (`check_narrowed`). -/
theorem decoded_units {core : ssa.SsaProgram} (real : RealLift core) {m : beam.BeamModule}
    (member : m ∈ real.beam.modules.val) {ins : beam.BeamInstr} (inCode : ins ∈ m.code.val)
    (opcode : ins.opcode = 177#u16) {items : alloc.vec.Vec beam.BeamArg}
    (found : ins.args.val[5]? = some (.List items)) : UnitsFit items.val := by
  obtain ⟨decoded, dv, checked⟩ := DecoderFacts.decoded_checked real member inCode
  have narrowed := DecoderFacts.checked_narrowed checked
  unfold beam.validate.check_narrowed at narrowed
  obtain ⟨⟨p, q⟩, _, narrowed⟩ := (bind_eq_ok _ _ _).mp narrowed
  dsimp only at narrowed
  obtain ⟨b, _, narrowed⟩ := (bind_eq_ok _ _ _).mp narrowed
  split at narrowed
  swap
  · obtain ⟨_, _, narrowed⟩ := (bind_eq_ok _ _ _).mp narrowed
    obtain ⟨_, _, narrowed⟩ := (bind_eq_ok _ _ _).mp narrowed
    cases Result.ok_injective narrowed
  obtain ⟨b1, _, narrowed⟩ := (bind_eq_ok _ _ _).mp narrowed
  split at narrowed
  swap
  · obtain ⟨_, _, narrowed⟩ := (bind_eq_ok _ _ _).mp narrowed
    obtain ⟨_, _, narrowed⟩ := (bind_eq_ok _ _ _).mp narrowed
    cases Result.ok_injective narrowed
  obtain ⟨b2, lists, narrowed⟩ := (bind_eq_ok _ _ _).mp narrowed
  split at narrowed
  swap
  · obtain ⟨_, _, narrowed⟩ := (bind_eq_ok _ _ _).mp narrowed
    obtain ⟨_, _, narrowed⟩ := (bind_eq_ok _ _ _).mp narrowed
    cases Result.ok_injective narrowed
  rename_i accepted
  subst accepted
  have create : beam.opcodes.OP_BS_CREATE_BIN = 177#u16 := by unfold beam.opcodes.OP_BS_CREATE_BIN; rfl
  have notMatch : ¬ (177#u16 = beam.opcodes.OP_BS_MATCH) := by unfold beam.opcodes.OP_BS_MATCH; first | decide | simp
  have notFun : ¬ (177#u16 = beam.opcodes.OP_MAKE_FUN3) := by unfold beam.opcodes.OP_MAKE_FUN3; first | decide | simp
  have inside : 5 < ins.args.val.length := (List.getElem?_eq_some_iff.mp found).1
  have short : ¬ (5#usize ≥ alloc.vec.Vec.len ins.args) := by
    intro past
    have : (alloc.vec.Vec.len ins.args).val ≤ (5#usize : Usize).val := past
    simp at this
    omega
  unfold beam.validate.lists_fit_u32 at lists
  rw [opcode, create, if_pos rfl] at lists
  dsimp only at lists
  rw [if_neg short, LiftRegisters.indexed_of_getElem? ins.args 5#usize (.List items) found, bind_ok] at lists
  simp only [notMatch, notFun, if_false] at lists
  intro k arg n groups at' source
  refine groups_fit_units _ 0#usize rfl lists k arg n (by simp) (by simpa using groups) ?_ source
  rw [LiftB0Tuple.deref_val]
  exact at'

/-! ## The relation of the two walks -/

/-- How a segment that reads its operands is linked: the target segment `b`, and the source of the size when the
source reads it. -/
inductive SegLink (ctx : Frontend.Context) (size : beam.BeamArg) (d : ssa.BsSegment) (a : BinSegment) :
    BinSegment → List FullBeam.Src → Prop
  | both {b : BinSegment} {ss : FullBeam.Src} : ctx.src size = some ss → utfBinSegment d = none →
      createBinSegment d = some b → (∀ x y, SegPair a [x, y] b [x, y]) → SegLink ctx size d a b [ss]
  | extra {b : BinSegment} : utfBinSegment d = none → createBinSegment d = some b →
      (∀ x y, SegPair a [x] b [x, y]) → SegLink ctx size d a b []
  | point {b : BinSegment} : utfBinSegment d = some b → (∀ x, SegPair a [x] b [x]) → SegLink ctx size d a b []

/-- The decoded segments and their sources, against the lifter's descriptors, the SSA values it read for them and
its state before and after. `items` is the whole operand list. -/
inductive Segments (ctx : Frontend.Context) (input : LiftInput) (idx : Usize) (items : List beam.BeamArg) :
    List BinSegment → List FullBeam.Src → FnLift → List ssa.BsSegment → List ssa.ValId → FnLift → Prop
  | nil (st : FnLift) : Segments ctx input idx items [] [] st [] [] st
  | string {bytes : List UInt8} {d : ssa.BsSegment} {segs : List BinSegment} {srcs : List FullBeam.Src}
      {st final : FnLift} {ds : List ssa.BsSegment} {ids : List ssa.ValId} (kind : d.kind = .String)
      (translated : ∀ b, createBinSegment d = some b → b = .string bytes)
      (rest : Segments ctx input idx items segs srcs st ds ids final) :
      Segments ctx input idx items (.string bytes :: segs) srcs st (d :: ds) ids final
  | read {a b : BinSegment} {d : ssa.BsSegment} {value size : beam.BeamArg} {v n : ssa.ValId}
      {st mid ready final : FnLift} {sv : FullBeam.Src} {own : List FullBeam.Src} {segs : List BinSegment}
      {srcs : List FullBeam.Src} {ds : List ssa.BsSegment} {ids : List ssa.ValId} (kind : d.kind ≠ .String)
      (valueIn : value ∈ items) (sizeIn : size ∈ items)
      (valueRun : FnLift.read st input value idx = ok (.Ok v, mid))
      (sizeRun : FnLift.read mid input size idx = ok (.Ok n, ready))
      (source : ctx.src value = some sv) (link : SegLink ctx size d a b own)
      (rest : Segments ctx input idx items segs srcs ready ds ids final) :
      Segments ctx input idx items (a :: segs) ((sv :: own) ++ srcs) st (d :: ds) (v :: n :: ids) final

/-- If the walk refuses the list, a string has no translation, so the list has no ordinary one either. -/
theorem Segments.no_walk {ctx : Frontend.Context} {input : LiftInput} {idx : Usize} {items : List beam.BeamArg}
    {segs : List BinSegment} {srcs : List FullBeam.Src} {st final : FnLift} {ds : List ssa.BsSegment}
    {ids : List ssa.ValId} (walk : Segments ctx input idx items segs srcs st ds ids final) {α : Type}
    (f : ssa.ValId → α) (refused : createBinWithUtf ds (ids.map f) = none) : ds.mapM createBinSegment = none := by
  induction walk with
  | nil st => simp [createBinWithUtf] at refused
  | @string bytes d segs srcs st final ds ids kind translated _ ih =>
    rw [LiftBitCreateRows.with_utf_string kind] at refused
    rw [List.mapM_cons]
    cases made : createBinSegment d with
    | none => rfl
    | some b =>
      rw [made] at refused
      have tail : createBinWithUtf ds (ids.map f) = none := by
        cases tail : createBinWithUtf ds (ids.map f) with
        | none => rfl
        | some r => rw [tail] at refused; cases refused
      rw [ih tail]
      rfl
  | @read a b d value size v n st mid ready final sv own segs srcs ds ids kind _ _ _ _ _ link _ ih =>
    rw [List.mapM_cons]
    rw [List.map_cons, List.map_cons] at refused
    have next : utfBinSegment d = none → createBinSegment d = some b →
        createBinWithUtf ds (ids.map f) = none := by
      intro notUtf made
      rw [LiftBitCreateRows.with_utf_sized kind notUtf made] at refused
      cases tail : createBinWithUtf ds (ids.map f) with
      | none => rfl
      | some r => rw [tail] at refused; cases refused
    cases link with
    | both _ notUtf made _ => rw [ih (next notUtf made), made]; rfl
    | extra notUtf made _ => rw [ih (next notUtf made), made]; rfl
    | point utf _ => rw [LiftBitCreateRows.utf_no_segment utf]; rfl

/-! ## One segment of the lifter -/

/-- An operand at a known position of the list. -/
theorem offset_item {items : Slice beam.BeamArg} {k off : Usize} {arg x : beam.BeamArg} {n : Nat}
    (run : offsetArg items k off = ok arg) (offVal : off.val = n) (found : items.val[k.val + n]? = some x) :
    arg = x := by
  unfold offsetArg at run
  obtain ⟨slot, slotAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inside, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ run
  have slotVal := LiftLiteral.usize_add_val slotAt
  rw [offVal] at slotVal
  rw [← slotVal, List.getElem?_eq_getElem inside] at found
  exact Option.some.inj found

/-- What a segment that is no string leaves: its value and size read in turn, and its descriptor. -/
def ReadsPair (st : FnLift) (input : LiftInput) (idx : Usize) (value size : beam.BeamArg)
    (args : alloc.vec.Vec ssa.ValId) (out : FnLift) (outArgs : alloc.vec.Vec ssa.ValId) : Prop :=
  ∃ (v n : ssa.ValId) (mid : FnLift), FnLift.read st input value idx = ok (.Ok v, mid) ∧
    FnLift.read mid input size idx = ok (.Ok n, out) ∧ outArgs.val = args.val ++ [v, n]

theorem read_values_parts {st out : FnLift} {input : LiftInput} {items : Slice beam.BeamArg} {k idx : Usize}
    {desc d : ssa.BsSegment} {sizeSlot : Result Usize} {args outArgs : alloc.vec.Vec ssa.ValId}
    {value size : beam.BeamArg} (valueAt : items.val[k.val + 4]? = some value)
    (sizeAt : items.val[k.val + 5]? = some size) (slot : sizeSlot = (k + 5#usize : Result Usize) ∨
      ∃ i, k + 5#usize = ok i ∧ sizeSlot = ok i)
    (run : readSegmentValues st input items k desc sizeSlot args idx = ok (.Ok d, out, outArgs)) :
    d = desc ∧ ReadsPair st input idx value size args out outArgs := by
  unfold readSegmentValues at run
  obtain ⟨valueArg, vAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := offset_item vAt (by simp) valueAt
  obtain ⟨v, mid, valueRun, run⟩ := continue_segment_success run
  obtain ⟨args1, push1, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨i, iAt, run⟩ := (bind_eq_ok _ _ _).mp run
  have iRun : k + 5#usize = ok i := by
    rcases slot with rfl | ⟨j, jRun, rfl⟩
    · exact iAt
    · rw [← Result.ok_injective iAt]; exact jRun
  obtain ⟨sizeArg, sAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl : sizeArg = size := offset_item (k := k) (off := 5#usize)
    (by unfold offsetArg; rw [iRun, bind_ok]; exact sAt) (by simp) sizeAt
  obtain ⟨n, ready, sizeRun, run⟩ := continue_segment_success run
  obtain ⟨args2, push2, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨e, rest⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
  refine ⟨(core.result.Result.Ok.inj e).symm, v, n, mid, valueRun, sizeRun, ?_⟩
  rw [BeamcProofs.Ssa.push_ok _ _ _ push2, BeamcProofs.Ssa.push_ok _ _ _ push1, List.append_assoc]
  rfl

/-- A string segment reads no operand; it copies bytes of the string table. -/
theorem read_string_parts {st out : FnLift} {input : LiftInput} {items : Slice beam.BeamArg} {k idx : Usize}
    {desc d : ssa.BsSegment} {sizeSlot : Result Usize} {args outArgs : alloc.vec.Vec ssa.ValId}
    {value size : beam.BeamArg} (valueAt : items.val[k.val + 4]? = some value)
    (sizeAt : items.val[k.val + 5]? = some size) (slot : sizeSlot = (k + 5#usize : Result Usize))
    (run : readSegmentString st input items k desc sizeSlot args idx = ok (.Ok d, out, outArgs)) :
    ∃ (off len : U64) (bytes : alloc.vec.Vec U8), FnLift.uarg st input value idx = ok (.Ok off) ∧
      FnLift.uarg st input size idx = ok (.Ok len) ∧ d = { desc with bytes := bytes } ∧ out = st ∧ outArgs = args ∧
      bytes.val = (input.m.strings.val.drop (UScalar.cast .Usize off : Usize).val).take
        (UScalar.cast .Usize len : Usize).val := by
  subst slot
  unfold readSegmentString at run
  obtain ⟨offArg, oAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := offset_item oAt (by simp) valueAt
  obtain ⟨off, _, offRun, run⟩ := continue_segment_success run
  obtain ⟨i, iAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨lenArg, lAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl : lenArg = size := offset_item (k := k) (off := 5#usize)
    (by unfold offsetArg; rw [iAt, bind_ok]; exact lAt) (by simp) sizeAt
  obtain ⟨len, _, lenRun, run⟩ := continue_segment_success run
  unfold segmentBytes at run
  split at run
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases (Prod.mk.inj (Result.ok_injective run)).1
  obtain ⟨available, _, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases (Prod.mk.inj (Result.ok_injective run)).1
  obtain ⟨stop, limit, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨part, sliced, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨bytes, copied, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨e, rest⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
  have bytesVal : bytes.val = part.val := by
    have spec := alloc.slice.Slice.to_vec_spec core.clone.CloneU8 part (fun _ _ => rfl)
    rw [copied] at spec
    have same : part = bytes.slice := by simpa only [WP.spec_ok] using spec
    rw [same]
    rfl
  rw [byte_range sliced, LiftLiteral.usize_add_val limit, Nat.add_sub_cancel_left] at bytesVal
  exact ⟨off, len, bytes, checked_step_value offRun, checked_step_value lenRun,
    (core.result.Result.Ok.inj e).symm, rfl, rfl, bytesVal⟩

/-- **The parts of one segment.** -/
theorem segment_parts {st out : FnLift} {input : LiftInput} {items : Slice beam.BeamArg} {k idx : Usize}
    {d : ssa.BsSegment} {args outArgs : alloc.vec.Vec ssa.ValId} {kind unitArg flagsArg value size : beam.BeamArg}
    (kindAt : items.val[k.val]? = some kind) (unitAt : items.val[k.val + 2]? = some unitArg)
    (flagsAt : items.val[k.val + 3]? = some flagsArg) (valueAt : items.val[k.val + 4]? = some value)
    (sizeAt : items.val[k.val + 5]? = some size)
    (run : FnLift.lift_bs_segment st input items k args idx = ok (.Ok d, out, outArgs)) :
    ∃ (nm : Str) (bk : ssa.BsKind) (unit : U64) (flags word : U32),
      FnLift.atom_name st input kind = ok nm ∧ segmentKind nm = ok (some bk) ∧
      FnLift.uarg st input unitArg idx = ok (.Ok unit) ∧ FnLift.bs_flags st input flagsArg idx = ok (.Ok flags) ∧
      d.kind = bk ∧ d.unit = UScalar.cast .U32 unit ∧ d.flags = word ∧
      (bk = .Binary → ∃ sf, FnLift.bs_default_size_flag st input size (some (toStr "all")) idx = ok (.Ok sf) ∧
        word = flags ||| sf) ∧
      (word = flags ∨ ∃ sf : U32, (sf.val = 0 ∨ sf.val = 256) ∧ word = flags ||| sf) ∧
      ((bk = .String ∧ out = st ∧ outArgs = args ∧ ∃ off len : U64, FnLift.uarg st input value idx = ok (.Ok off) ∧
          FnLift.uarg st input size idx = ok (.Ok len) ∧
          d.bytes.val = (input.m.strings.val.drop (UScalar.cast .Usize off : Usize).val).take
            (UScalar.cast .Usize len : Usize).val) ∨
        (bk ≠ .String ∧ ReadsPair st input idx value size args out outArgs)) := by
  rw [lift_segment_eq] at run
  unfold liftSegment at run
  obtain ⟨tag, tagAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl : tag = kind := Result.ok_injective
    (tagAt.symm.trans (LiftB0Tuple.index_usize_of_getElem _ _ _ kindAt))
  obtain ⟨nm, named, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨found, classified, run⟩ := (bind_eq_ok _ _ _).mp run
  cases found with
  | none =>
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases (Prod.mk.inj (Result.ok_injective run)).1
  | some bk =>
    change readSegment st input items k bk args idx = _ at run
    unfold readSegment at run
    obtain ⟨unitRead, uAt, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := offset_item uAt (by simp) unitAt
    obtain ⟨unit, _, unitRun, run⟩ := continue_segment_success run
    obtain ⟨flagsRead, fAt, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := offset_item fAt (by simp) flagsAt
    obtain ⟨flags, _, flagsRun, run⟩ := continue_segment_success run
    have unitRun := checked_step_value unitRun
    have flagsRun := checked_step_value flagsRun
    -- what the last step leaves, for every way to the size slot
    have finish : ∀ (word : U32) (slot : Result Usize), (slot = (k + 5#usize : Result Usize) ∨
        (bk ≠ .String ∧ ∃ i, k + 5#usize = ok i ∧ slot = ok i)) →
        readSegmentKind st input items k bk unit word slot args idx = ok (.Ok d, out, outArgs) →
        d.kind = bk ∧ d.unit = UScalar.cast .U32 unit ∧ d.flags = word ∧
        ((bk = .String ∧ out = st ∧ outArgs = args ∧ ∃ off len : U64,
            FnLift.uarg st input value idx = ok (.Ok off) ∧ FnLift.uarg st input size idx = ok (.Ok len) ∧
            d.bytes.val = (input.m.strings.val.drop (UScalar.cast .Usize off : Usize).val).take
              (UScalar.cast .Usize len : Usize).val) ∨
          (bk ≠ .String ∧ ReadsPair st input idx value size args out outArgs)) := by
      intro word slot slots last
      unfold readSegmentKind at last
      obtain ⟨isString, decided, last⟩ := (bind_eq_ok _ _ _).mp last
      by_cases string : bk = .String
      · subst string
        obtain rfl := (kind_eq decided).mpr rfl
        simp only [if_true] at last
        have slotEq : slot = (k + 5#usize : Result Usize) := by
          rcases slots with h | ⟨h, _⟩
          · exact h
          · exact absurd rfl h
        obtain ⟨off, len, bytes, offRun, lenRun, rfl, rfl, rfl, copied⟩ :=
          read_string_parts valueAt sizeAt slotEq last
        exact ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl, off, len, offRun, lenRun, copied⟩⟩
      · obtain rfl : isString = false := Bool.eq_false_iff.mpr fun yes => string ((kind_eq decided).mp yes)
        simp only [Bool.false_eq_true, if_false] at last
        obtain ⟨rfl, pair⟩ := read_values_parts valueAt sizeAt
          (by
            rcases slots with h | ⟨_, h⟩
            · exact .inl h
            · exact .inr h) last
        exact ⟨rfl, rfl, rfl, .inr ⟨string, pair⟩⟩
    have plain : bk ≠ .Binary → readSegmentKind st input items k bk unit flags (k + 5#usize) args idx =
        ok (.Ok d, out, outArgs) → ∃ (nm : Str) (bk : ssa.BsKind) (unit : U64) (flags word : U32),
        FnLift.atom_name st input tag = ok nm ∧ segmentKind nm = ok (some bk) ∧
        FnLift.uarg st input unitRead idx = ok (.Ok unit) ∧ FnLift.bs_flags st input flagsRead idx = ok (.Ok flags) ∧
        d.kind = bk ∧ d.unit = UScalar.cast .U32 unit ∧ d.flags = word ∧
        (bk = .Binary → ∃ sf, FnLift.bs_default_size_flag st input size (some (toStr "all")) idx = ok (.Ok sf) ∧
          word = flags ||| sf) ∧
        (word = flags ∨ ∃ sf : U32, (sf.val = 0 ∨ sf.val = 256) ∧ word = flags ||| sf) ∧
        ((bk = .String ∧ out = st ∧ outArgs = args ∧ ∃ off len : U64,
            FnLift.uarg st input value idx = ok (.Ok off) ∧ FnLift.uarg st input size idx = ok (.Ok len) ∧
            d.bytes.val = (input.m.strings.val.drop (UScalar.cast .Usize off : Usize).val).take
              (UScalar.cast .Usize len : Usize).val) ∨
          (bk ≠ .String ∧ ReadsPair st input idx value size args out outArgs)) := by
      intro notBinary last
      obtain ⟨h1, h2, h3, h4⟩ := finish flags _ (.inl rfl) last
      exact ⟨nm, bk, unit, flags, flags, named, classified, unitRun, flagsRun, h1, h2, h3,
        fun binary => absurd binary notBinary, .inl rfl, h4⟩
    obtain ⟨notString, c1, run⟩ := (bind_eq_ok _ _ _).mp run
    cases notString
    · rw [if_neg Bool.false_ne_true] at run
      refine plain ?_ run
      rintro rfl
      exact absurd ((kind_ne c1).mpr (by simp)) Bool.false_ne_true
    rw [if_pos rfl] at run
    obtain ⟨notAppend, c2, run⟩ := (bind_eq_ok _ _ _).mp run
    cases notAppend
    · rw [if_neg Bool.false_ne_true] at run
      refine plain ?_ run
      rintro rfl
      exact absurd ((kind_ne c2).mpr (by simp)) Bool.false_ne_true
    rw [if_pos rfl] at run
    obtain ⟨notPrivate, c3, run⟩ := (bind_eq_ok _ _ _).mp run
    cases notPrivate
    · rw [if_neg Bool.false_ne_true] at run
      refine plain ?_ run
      rintro rfl
      exact absurd ((kind_ne c3).mpr (by simp)) Bool.false_ne_true
    rw [if_pos rfl] at run
    obtain ⟨default, defaulted, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨sizeSlot, slotAt, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨sizeArg, sAt, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl : sizeArg = size := offset_item (k := k) (off := 5#usize)
      (by unfold offsetArg; rw [slotAt, bind_ok]; exact sAt) (by simp) sizeAt
    obtain ⟨sf, _, sizeRun, run⟩ := continue_segment_success run
    have sizeRun := checked_step_value sizeRun
    have notString : bk ≠ .String := (kind_ne c1).mp rfl
    obtain ⟨h1, h2, h3, h4⟩ := finish (flags ||| sf) _ (.inr ⟨notString, sizeSlot, slotAt, rfl⟩) run
    refine ⟨nm, bk, unit, flags, flags ||| sf, named, classified, unitRun, flagsRun, h1, h2, h3, ?_,
      .inr ⟨sf, size_flag_range sizeRun, rfl⟩, h4⟩
    rintro rfl
    obtain rfl := default_binary defaulted
    exact ⟨sf, sizeRun, rfl⟩

/-! ## One step of both walks -/

/-- The descriptor of a kind that reads two operands, and its target segment. -/
theorem link_of_source {ctx : Frontend.Context} {unit : Nat} {value size : beam.BeamArg} {endian : Endian}
    {a : BinSegment} {own : List FullBeam.Src} {d : ssa.BsSegment}
    (source : SegSource ctx unit value size endian d.kind a own) (notString : d.kind ≠ .String)
    (unitVal : d.unit.val = unit) (order : CoreToFullSsa.flagEndian d.flags = endian)
    (whole : d.kind = .Binary → (d.flags.val.testBit 8 = true ↔ atomName ctx.module size = some "all")) :
    ∃ (sv : FullBeam.Src) (sizes : List FullBeam.Src) (b : BinSegment), own = sv :: sizes ∧
      ctx.src value = some sv ∧ SegLink ctx size d a b sizes := by
  obtain ⟨k, u, w, bytes⟩ := d
  dsimp only at source notString unitVal order whole
  subst unitVal
  subst order
  cases source with
  | string _ _ _ => exact absurd rfl notString
  | append hv => exact ⟨_, _, _, rfl, hv, .extra rfl rfl fun x y => .appended _ x y⟩
  | privateAppend hv => exact ⟨_, _, _, rfl, hv, .extra rfl rfl fun x y => .appended _ x y⟩
  | utf8 hv => exact ⟨_, _, _, rfl, hv, .point rfl fun x => .utf8 x⟩
  | utf16 hv => exact ⟨_, _, _, rfl, hv, .point rfl fun x => .utf16 _ x⟩
  | utf32 hv => exact ⟨_, _, _, rfl, hv, .point rfl fun x => .utf32 _ x⟩
  | integer hv hs => exact ⟨_, _, _, rfl, hv, .both hs rfl rfl fun x y => .integer _ _ x y⟩
  | float hv hs => exact ⟨_, _, _, rfl, hv, .both hs rfl rfl fun x y => .float _ _ x y⟩
  | whole all hv hs =>
    have marked : CoreToFullSsa.wholeBinary w = true := by
      rw [CoreToFullSsa.wholeBinary_eq]; exact (whole rfl).mpr all
    refine ⟨_, _, .bits (.wholeFromOperand u.val), rfl, hv, .both hs rfl ?_ fun x y => .whole _ x y⟩
    simp only [createBinSegment, marked]
  | binary other hv hs =>
    have marked : CoreToFullSsa.wholeBinary w = false := by
      rw [CoreToFullSsa.wholeBinary_eq]
      exact Bool.eq_false_iff.mpr fun bit => other ((whole rfl).mp bit)
    refine ⟨_, _, .bits (.fromOperand u.val), rfl, hv, .both hs rfl ?_ fun x y => .sized _ x y⟩
    simp only [createBinSegment, marked]

/-- The string both sides copy. -/
theorem string_translated {ctx : Frontend.Context} {input : LiftInput} (sameModule : ctx.module = input.m)
    {off len : Nat} {bytes : List UInt8} {d : ssa.BsSegment} {offW lenW : U64} (kind : d.kind = .String)
    (source : stringBytes ctx off len = some bytes) (offVal : offW.val = off) (lenVal : lenW.val = len)
    (copied : d.bytes.val = (input.m.strings.val.drop (UScalar.cast .Usize offW : Usize).val).take
      (UScalar.cast .Usize lenW : Usize).val) : ∀ b, createBinSegment d = some b → b = .string bytes := by
  subst offVal
  subst lenVal
  unfold stringBytes at source
  split at source
  swap
  · cases source
  rename_i bound
  have bound' : offW.val + lenW.val ≤ input.m.strings.val.length := by
    rw [sameModule] at bound
    simpa using bound
  rw [cast_within input.m.strings (by omega), cast_within input.m.strings (by omega)] at copied
  intro b made
  unfold createBinSegment at made
  rw [kind] at made
  dsimp only at made
  split at made
  · rw [← Option.some.inj made, ← Option.some.inj source, copied, sameModule]
  · cases made

/-- **One step of both walks.** -/
theorem segment_step {ctx : Frontend.Context} {input : LiftInput} (sameModule : ctx.module = input.m)
    {st out : FnLift} {items : Slice beam.BeamArg} {k idx : Usize}
    {d : ssa.BsSegment} {args outArgs : alloc.vec.Vec ssa.ValId} {kind unitArg flagsArg value size : beam.BeamArg}
    (kindAt : items.val[k.val]? = some kind) (unitAt : items.val[k.val + 2]? = some unitArg)
    (flagsAt : items.val[k.val + 3]? = some flagsArg) (valueAt : items.val[k.val + 4]? = some value)
    (sizeAt : items.val[k.val + 5]? = some size)
    (order : ∀ (fa : beam.BeamArg) (endian : Endian) (signed : Bool) (fw : U32),
      bitsFlags ctx fa = some (endian, signed) → FnLift.bs_flags st input fa idx = ok (.Ok fw) →
      CoreToFullSsa.flagEndian fw = endian)
    {unit : Nat} {called : String} {a : BinSegment} {own : List FullBeam.Src}
    (unitSource : nonnegativeImmediate unitArg = some unit) (unitFits : unit ≤ U32.max)
    (named : atomName ctx.module kind = some called)
    (low : lowerBinSegment ctx called unit flagsArg value size = some (a, own))
    (run : FnLift.lift_bs_segment st input items k args idx = ok (.Ok d, out, outArgs)) :
    (∃ bytes, a = .string bytes ∧ own = [] ∧ out = st ∧ outArgs = args ∧ d.kind = .String ∧
      ∀ b, createBinSegment d = some b → b = .string bytes) ∨
    (∃ (sv : FullBeam.Src) (sizes : List FullBeam.Src) (b : BinSegment) (v n : ssa.ValId) (mid : FnLift),
      own = sv :: sizes ∧ d.kind ≠ .String ∧ FnLift.read st input value idx = ok (.Ok v, mid) ∧
      FnLift.read mid input size idx = ok (.Ok n, out) ∧ outArgs.val = args.val ++ [v, n] ∧
      ctx.src value = some sv ∧ SegLink ctx size d a b sizes) := by
  obtain ⟨nm, bk, unitW, flags, word, nameRun, classified, unitRun, flagsRun, kindEq, unitEq, flagsEq, binary, range,
    reads⟩ := segment_parts kindAt unitAt flagsAt valueAt sizeAt run
  obtain rfl := segment_kind_name (atom_name_bytes sameModule nameRun named) classified
  obtain ⟨endian, signed, flagsSource, source⟩ := segment_source low
  have endianW := order flagsArg endian signed flags flagsSource flagsRun
  have high := flags_high flagsSource flagsRun
  subst kindEq
  rcases reads with ⟨string, rfl, rfl, off, len, offRun, lenRun, copied⟩ | ⟨notString, v, n, mid, valueRun, sizeRun,
    pushed⟩
  · left
    rw [string] at source
    cases source with
    | string hoff hlen hbytes =>
      exact ⟨_, rfl, rfl, rfl, rfl, string, string_translated sameModule string hbytes (uarg_value hoff offRun)
        (uarg_value hlen lenRun) copied⟩
  · right
    have wordEndian : CoreToFullSsa.flagEndian d.flags = endian := by
      rw [flagsEq]
      rcases range with rfl | ⟨sf, small, rfl⟩
      · exact endianW
      · rw [LiftBinaryEvalAgree.flagEndian_eq] at endianW ⊢
        rw [or_size_low small (by omega : 1 < 8), or_size_low small (by omega : 4 < 8)]
        exact endianW
    have unitVal : d.unit.val = unit := by
      rw [unitEq, UScalar.cast_val_eq, uarg_value unitSource unitRun]
      have limit : (U32.max : Nat) = 4294967295 := by simp [U32.max, U32.rMax, U32.numBits]
      exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
    have whole : d.kind = .Binary → (d.flags.val.testBit 8 = true ↔ atomName ctx.module size = some "all") := by
      intro isBinary
      obtain ⟨sf, sizeFlag, rfl⟩ := binary isBinary
      rw [flagsEq, UScalar.val_or, Nat.testBit_or, high, Bool.false_or]
      exact size_flag_all sameModule sizeFlag
    obtain ⟨sv, sizes, b, rfl, hv, link⟩ := link_of_source source notString unitVal wordEndian whole
    exact ⟨sv, sizes, b, v, n, mid, rfl, notString, valueRun, sizeRun, pushed, hv, link⟩

/-! ## The loop -/

/-- Six items of a list, and what is left. -/
theorem drop_six {α : Type} (l : List α) (k : Nat) (room : k + 6 ≤ l.length) :
    ∃ a b c d e f, l.drop k = a :: b :: c :: d :: e :: f :: l.drop (k + 6) ∧ l[k]? = some a ∧
      l[k + 2]? = some c ∧ l[k + 3]? = some d ∧ l[k + 4]? = some e ∧ l[k + 5]? = some f := by
  refine ⟨l[k], l[k + 1], l[k + 2], l[k + 3], l[k + 4], l[k + 5], ?_, List.getElem?_eq_getElem (by omega),
    List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
    List.getElem?_eq_getElem (by omega)⟩
  rw [List.drop_eq_getElem_cons (show k < l.length by omega),
    List.drop_eq_getElem_cons (show k + 1 < l.length by omega),
    List.drop_eq_getElem_cons (show k + 1 + 1 < l.length by omega),
    List.drop_eq_getElem_cons (show k + 1 + 1 + 1 < l.length by omega),
    List.drop_eq_getElem_cons (show k + 1 + 1 + 1 + 1 < l.length by omega),
    List.drop_eq_getElem_cons (show k + 1 + 1 + 1 + 1 + 1 < l.length by omega)]

/-- **The lifter's loop follows the decoded list.** -/
theorem segments_of_loop {ctx : Frontend.Context} {input : LiftInput} (sameModule : ctx.module = input.m)
    {items : Slice beam.BeamArg} {idx : Usize} (units : UnitsFit items.val)
    (order : ∀ (st : FnLift) (fa : beam.BeamArg) (endian : Endian) (signed : Bool) (fw : U32),
      bitsFlags ctx fa = some (endian, signed) → FnLift.bs_flags st input fa idx = ok (.Ok fw) →
      CoreToFullSsa.flagEndian fw = endian) :
    ∀ (n : Nat) (st : FnLift) (acc : alloc.vec.Vec ssa.BsSegment) (args : alloc.vec.Vec ssa.ValId) (k : Usize)
      {segs : List BinSegment} {srcs : List FullBeam.Src} {out : alloc.vec.Vec ssa.BsSegment × alloc.vec.Vec ssa.ValId}
      {final : FnLift}, items.val.length = k.val + 6 * n → k.val % 6 = 0 →
      lowerBinSegments ctx (items.val.drop k.val) = some (segs, srcs) →
      loop (segmentLoopBody input items idx) (st, acc, args, k) = ok (.Ok out, final) →
      ∃ ds ids, out.1.val = acc.val ++ ds ∧ out.2.val = args.val ++ ids ∧
        Segments ctx input idx items.val segs srcs st ds ids final := by
  have lenVal : (Slice.len items).val = items.val.length := Slice.len_val items
  intro n
  induction n with
  | zero =>
    intro st acc args k segs srcs out final len _ low run
    have outside : ¬ k < Slice.len items := by
      intro inside
      have : k.val < (Slice.len items).val := inside
      omega
    rw [loop.eq_1] at run
    obtain ⟨flow, step, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [segmentLoopBody, FnLift.lift_bs_segments_loop.body, if_neg outside] at step
    obtain rfl := (Result.ok_injective step).symm
    obtain ⟨e, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    obtain rfl := (core.result.Result.Ok.inj e).symm
    rw [List.drop_eq_nil_of_le (by omega), lowerBinSegments] at low
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj low)
    exact ⟨[], [], by simp, by simp, .nil _⟩
  | succ n ih =>
    intro st acc args k segs srcs out final len groups low run
    have inside : k < Slice.len items := by
      show k.val < (Slice.len items).val
      omega
    obtain ⟨kind, segment, unitArg, flagsArg, value, size, dropped, kindAt, unitAt, flagsAt, valueAt, sizeAt⟩ :=
      drop_six items.val k.val (by omega)
    rw [dropped] at low
    obtain ⟨unit, called, a, own, tail, restSrcs, unitSource, named, lowSegment, lowTail, rfl, rfl⟩ :=
      lower_segments_cons low
    rw [loop.eq_1] at run
    obtain ⟨flow, step, run⟩ := (bind_eq_ok _ _ _).mp run
    rcases segment_loop_step inside step with
      ⟨mid, midArgs, d, pushed, next, segmentRun, push, advance, rfl⟩ | ⟨error, bad, rfl⟩
    swap
    · cases (Prod.mk.inj (Result.ok_injective run)).1
    have nextVal : next.val = k.val + 6 := by
      have := LiftLiteral.usize_add_val advance
      simpa using this
    obtain ⟨ds, ids, outSegments, outArgs, rest⟩ := ih mid pushed midArgs next (by omega) (by omega)
      (by rw [nextVal]; exact lowTail) run
    rw [BeamcProofs.Ssa.push_ok _ _ _ push, List.append_assoc] at outSegments
    rcases segment_step sameModule kindAt unitAt flagsAt valueAt sizeAt (order st) unitSource
        (units k.val unitArg unit groups unitAt unitSource) named lowSegment segmentRun with
      ⟨bytes, rfl, rfl, rfl, rfl, isString, translated⟩ |
      ⟨sv, sizes, b, v, w, readMid, rfl, notString, valueRun, sizeRun, both, source, link⟩
    · exact ⟨d :: ds, ids, outSegments, outArgs, .string isString translated rest⟩
    · rw [both, List.append_assoc] at outArgs
      exact ⟨d :: ds, v :: w :: ids, outSegments, outArgs,
        .read notString (List.mem_of_getElem? valueAt) (List.mem_of_getElem? sizeAt) valueRun sizeRun source link
          rest⟩

end BeamcProofs.Top.LiftBitCreateParts
