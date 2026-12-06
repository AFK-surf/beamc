import BeamcProofs.Mach.SelectFragments
import BeamcProofs.Sim.SsaToMach.Fixnum

namespace BeamcProofs.Mach.SelectRefinement

open Aeneas Aeneas.Std Result
open BeamcCore.Mach BeamcCore.Opt beamc_core
open BeamcProofs.Sim (MState machLTS effOp)
open BeamcProofs.Sim.SsaToMach (taggedSmall tagged_small_shift_right)
open BeamcProofs.Spec.Mach (Star)
open BeamcProofs.Ssa (bind_eq_ok push_ok)

def unboxGuard (known : Bool) (word scratch : U8) (fail : U32) : List mach.MachOp :=
  if known then [] else
    [.MovRR scratch word, .AluRI .And scratch 15#i32, .CmpRI scratch 15#i32, .Jcc .Ne fail]

private theorem unbox_check_hot_append
    {s checked : mach.Sel} {known : Bool} {word scratch : U8} {fail : U32}
    (hot : s.in_cold = false)
    (run : mach.emit_unbox_check s (!known) word scratch fail = ok checked) :
    checked.in_cold = false ∧ checked.ops.val = s.ops.val ++ unboxGuard known word scratch fail := by
  simp only [mach.emit_unbox_check, hot, Bool.false_eq_true, ite_false] at run
  obtain ⟨ops, check, finish⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective finish
  refine ⟨rfl, ?_⟩
  cases known
  · simp only [mach.check_small_before_unbox, Bool.not_false, ite_true, mach.tag_check_into] at check
    obtain ⟨ops1, h1, check⟩ := (bind_eq_ok _ _ _).mp check
    obtain ⟨ops2, h2, check⟩ := (bind_eq_ok _ _ _).mp check
    obtain ⟨ops3, h3, h4⟩ := (bind_eq_ok _ _ _).mp check
    rw [push_ok _ _ _ h4, push_ok _ _ _ h3, push_ok _ _ _ h2, push_ok _ _ _ h1]
    simp [unboxGuard, List.append_assoc]
  · simp only [mach.check_small_before_unbox, Bool.not_true, Bool.false_eq_true, ite_false] at check
    cases Result.ok_injective check
    simp [unboxGuard]

/-- The no-op unbox plan emits nothing when the source is already unboxed. -/
theorem sel_instr_unbox_noop {s : mach.Sel} {dst src : ssa.ValId} {fail : U32}
    (elided : s.plan.unbox_noop.index_usize
      (UScalar.cast .Usize dst) = ok true) :
    mach.sel_instr s (.UnboxI64 dst src fail) = ok (.Ok (), s) := by
  simp [mach.sel_instr, lift, bind_ok, elided]

/-- The production unbox emits a conditional tag check, SAR, and the actual
    destination writeback. On the successful guard path every selected op steps. -/
theorem sel_instr_unbox_i64
    {s read checked shifted out : mach.Sel} {dst src : ssa.ValId} {fail : U32}
    {known : Bool} {place : mach.MLoc}
    (input : mach.vtype s src = ok .Term) (output : mach.vtype s dst = ok .I64)
    (elided : s.plan.unbox_noop.index_usize
      (UScalar.cast .Usize dst) = ok false)
    (get : mach.get_into s src s.ri.s0 = ok (.Ok (), read))
    (small : read.plan.small.index_usize
      (UScalar.cast .Usize src) = ok known)
    (guard : mach.emit_unbox_check read (!known) s.ri.s0 s.ri.s1 fail = ok checked)
    (shift : mach.emit checked (.Shift .Sar s.ri.s0 4#u8) = ok shifted)
    (loc : mach.vloc shifted dst = ok (.Ok place))
    (put : mach.put shifted dst s.ri.s0 = ok (.Ok (), out)) (hot : read.in_cold = false) :
    let ops := unboxGuard known s.ri.s0 s.ri.s1 fail ++
      [.Shift .Sar s.ri.s0 4#u8] ++ putOps place shifted.ri.sp s.ri.s0
    mach.sel_instr s (.UnboxI64 dst src fail) = ok (.Ok (), out) ∧
      out.ops.val = read.ops.val ++ ops ∧
      ∀ m : MState, m.pc = read.ops.val.length → FragmentFallsThrough m ops →
        Star (machLTS out.ops.val) m [] (fragmentState m ops) := by
  obtain ⟨guardHot, guardOps⟩ := unbox_check_hot_append hot guard
  obtain ⟨shiftOps, shiftedHot, _⟩ := emit_hot_append guardHot shift
  have rows := put_hot_append shiftedHot loc put
  rw [shiftOps, guardOps] at rows
  simp only [List.append_assoc] at rows
  refine ⟨?_, by simpa only [List.append_assoc] using rows, fun _ pc valid =>
    (fallthrough_fragment (rest := []) (by simpa only [List.append_nil, List.append_assoc] using rows) pc valid).1⟩
  simp [mach.sel_instr, mach.sel_unbox, lift, bind_ok, elided, input, output, get,
    small, guard, shift, put, mach.require, ssa.ValType.Insts.CoreCmpPartialEqValType.eq,
    core.result.Result.Insts.CoreOpsTry.branch]

/-- The arithmetic shift in the fast unbox recovers the signed payload. -/
theorem unbox_small_payload (word : U8) (m : MState) (x : BitVec 60)
    (input : m.regs word.val = taggedSmall x) :
    ((effOp (.Shift .Sar word 4#u8) m).regs word.val).toInt = x.toInt := by
  simp only [effOp, MState.shift, MState.set, MState.setFlags, BeamcProofs.Sim.shiftVal]
  rw [Function.update_self, input]
  simpa using tagged_small_shift_right x 0

private theorem new_label_hot {s out : mach.Sel} {label : U32}
    (run : mach.new_label s = ok (label, out)) : out.ops.val = s.ops.val := by
  unfold mach.new_label at run
  obtain ⟨_, _, done⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective done
  rfl

private theorem emit_cold_preserves_hot {s out : mach.Sel} {op : mach.MachOp}
    (cold : s.in_cold = true) (run : mach.emit s op = ok out) :
    out.in_cold = true ∧ out.ops.val = s.ops.val := by
  simp only [mach.emit, cold, ite_true] at run
  obtain ⟨_, _, finish⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective finish
  exact ⟨rfl, rfl⟩

def boxSmallOps (word scratch : U8) (big done : U32) : List mach.MachOp :=
  [.MovRR scratch word, .Shift .Shl scratch 4#u8, .Shift .Sar scratch 4#u8,
    .CmpRR scratch word, .Jcc .Ne big, .Shift .Shl word 4#u8,
    .AluRI .Or word 15#i32, .Label done]

/-- Successful production boxing retains the checked small-integer path in the
    hot stream. Emitting the bignum path changes only the cold stream. -/
theorem sel_instr_box_i64
    {s fresh labels read out : mach.Sel} {dst src : ssa.ValId} {big join : U32}
    (input : mach.vtype s src = ok .I64) (output : mach.vtype s dst = ok .Term)
    (bigLabel : mach.new_label s = ok (big, fresh))
    (joinLabel : mach.new_label fresh = ok (join, labels))
    (get : mach.get_into labels src s.ri.s0 = ok (.Ok (), read))
    (hot : read.in_cold = false)
    (run : mach.sel_instr s (.BoxI64 dst src) = ok (.Ok (), out)) :
    ∃ (place : mach.MLoc) (written : mach.Sel),
      let ops := boxSmallOps s.ri.s0 s.ri.s1 big join ++ putOps place written.ri.sp s.ri.s0
      out.ops.val = read.ops.val ++ ops ∧
      ∀ m : MState, m.pc = read.ops.val.length → FragmentFallsThrough m ops →
        Star (machLTS out.ops.val) m [] (fragmentState m ops) := by
  simp [mach.sel_instr, mach.sel_box, input, output, bigLabel, joinLabel, get,
    mach.require, ssa.ValType.Insts.CoreCmpPartialEqValType.eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch, lift] at run
  obtain ⟨hot1, emit1, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨hot2, emit2, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨hot3, emit3, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨hot4, emit4, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨hot5, emit5, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨hot6, emit6, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨hot7, emit7, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨hot8, emit8, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨result, written⟩, put, run⟩ := (bind_eq_ok _ _ _).mp run
  cases result with
  | Err err =>
    simp [bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok done =>
    simp [bind_ok] at run
    obtain ⟨⟨negative, labels1⟩, label1, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨store, labels2⟩, label2, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cold1, coldEmit1, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cold2, coldEmit2, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cold3, coldEmit3, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cold4, coldEmit4, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cold5, coldEmit5, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cold6, coldEmit6, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cold7, coldEmit7, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cold8, coldEmit8, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cold9, coldEmit9, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cold10, coldEmit10, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cold11, coldEmit11, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cold12, coldEmit12, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cold13, coldEmit13, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cold14, coldEmit14, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cold15, coldEmit15, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cold16, coldEmit16, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    obtain ⟨cold1Flag, cold1Rows⟩ := emit_cold_preserves_hot rfl coldEmit1
    obtain ⟨cold2Flag, cold2Rows⟩ := emit_cold_preserves_hot cold1Flag coldEmit2
    obtain ⟨cold3Flag, cold3Rows⟩ := emit_cold_preserves_hot cold2Flag coldEmit3
    obtain ⟨cold4Flag, cold4Rows⟩ := emit_cold_preserves_hot cold3Flag coldEmit4
    obtain ⟨cold5Flag, cold5Rows⟩ := emit_cold_preserves_hot cold4Flag coldEmit5
    obtain ⟨cold6Flag, cold6Rows⟩ := emit_cold_preserves_hot cold5Flag coldEmit6
    obtain ⟨cold7Flag, cold7Rows⟩ := emit_cold_preserves_hot cold6Flag coldEmit7
    obtain ⟨cold8Flag, cold8Rows⟩ := emit_cold_preserves_hot cold7Flag coldEmit8
    obtain ⟨cold9Flag, cold9Rows⟩ := emit_cold_preserves_hot cold8Flag coldEmit9
    obtain ⟨cold10Flag, cold10Rows⟩ := emit_cold_preserves_hot cold9Flag coldEmit10
    obtain ⟨cold11Flag, cold11Rows⟩ := emit_cold_preserves_hot cold10Flag coldEmit11
    obtain ⟨cold12Flag, cold12Rows⟩ := emit_cold_preserves_hot cold11Flag coldEmit12
    obtain ⟨cold13Flag, cold13Rows⟩ := emit_cold_preserves_hot cold12Flag coldEmit13
    obtain ⟨cold14Flag, cold14Rows⟩ := emit_cold_preserves_hot cold13Flag coldEmit14
    obtain ⟨cold15Flag, cold15Rows⟩ := emit_cold_preserves_hot cold14Flag coldEmit15
    obtain ⟨_, cold16Rows⟩ := emit_cold_preserves_hot cold15Flag coldEmit16
    obtain ⟨hot1Rows, hot1Flag, _⟩ := emit_hot_append hot emit1
    obtain ⟨hot2Rows, hot2Flag, _⟩ := emit_hot_append hot1Flag emit2
    obtain ⟨hot3Rows, hot3Flag, _⟩ := emit_hot_append hot2Flag emit3
    obtain ⟨hot4Rows, hot4Flag, _⟩ := emit_hot_append hot3Flag emit4
    obtain ⟨hot5Rows, hot5Flag, _⟩ := emit_hot_append hot4Flag emit5
    obtain ⟨hot6Rows, hot6Flag, _⟩ := emit_hot_append hot5Flag emit6
    obtain ⟨hot7Rows, hot7Flag, _⟩ := emit_hot_append hot6Flag emit7
    obtain ⟨hot8Rows, hot8Flag, _⟩ := emit_hot_append hot7Flag emit8
    rw [mach.put] at put
    obtain ⟨location, loc, write⟩ := (bind_eq_ok _ _ _).mp put
    cases location with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at write
    | Ok place =>
      have put : mach.put hot8 dst s.ri.s0 = ok (.Ok (), written) := by
        rw [mach.put, loc, bind_ok]
        exact write
      have rows := put_hot_append hot8Flag loc put
      rw [hot8Rows, hot7Rows, hot6Rows, hot5Rows, hot4Rows, hot3Rows, hot2Rows, hot1Rows] at rows
      have final : cold16.ops.val = read.ops.val ++
          (boxSmallOps s.ri.s0 s.ri.s1 big join ++ putOps place hot8.ri.sp s.ri.s0) := by
        rw [cold16Rows, cold15Rows, cold14Rows, cold13Rows, cold12Rows, cold11Rows, cold10Rows,
          cold9Rows, cold8Rows, cold7Rows, cold6Rows, cold5Rows, cold4Rows, cold3Rows, cold2Rows,
          cold1Rows, new_label_hot label2, new_label_hot label1]
        simpa [boxSmallOps, List.append_assoc] using rows
      exact ⟨place, hot8, final, fun _ pc valid =>
        (fallthrough_fragment (rest := []) (by simpa using final) pc valid).1⟩

/-- The boxing fast path compares the sign-restored word with the original
    word before installing the small-integer tag. -/
theorem box_small_guard (word scratch : U8) (big done : U32) (m : MState)
    (separate : word.val ≠ scratch.val) :
    (fragmentState m ((boxSmallOps word scratch big done).take 4)).condition .Ne =
      some (decide (((m.regs word.val <<< 4).sshiftRight 4) ≠ m.regs word.val)) := by
  simp [boxSmallOps, fragmentState, effOp, MState.shift, MState.condition, MState.set,
    MState.setFlags, MState.adv, BeamcProofs.Sim.effCmp, BeamcProofs.Sim.shiftVal,
    BeamcProofs.Sim.cmpCond, Function.update, separate]

/-- After the small-word guard falls through, the hot encoding is the original
    word shifted by four bits with the low tag set to 15. -/
theorem box_small_register_value (word scratch : U8) (big done : U32) (m : MState)
    (separate : word.val ≠ scratch.val) :
    (fragmentState m (boxSmallOps word scratch big done)).regs word.val =
      (m.regs word.val <<< 4) ||| 15#64 := by
  simp [boxSmallOps, fragmentState, effOp, MState.shift, MState.set, MState.setFlags, MState.adv,
    BeamcProofs.Sim.shiftVal, BeamcProofs.Sim.effCmp, BeamcProofs.Sim.effAluRI,
    BeamcProofs.Sim.effAluRI3, BeamcProofs.Sim.aluVal, Function.update, separate]

end BeamcProofs.Mach.SelectRefinement
