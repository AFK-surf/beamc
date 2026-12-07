import BeamcProofs.Mach.SelectFixtureEval
import BeamcProofs.Sim.MachToIsa.Effects
import BeamcProofs.Ssa.VerifyCommon

namespace BeamcProofs.Mach.SelectRefinement.LocalWitness

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Mach BeamcCore.Opt beamc_core
open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option cbv.maxSteps 2000000

def block : ssa.SsaBlock :=
  ⟨0#u32, alloc.vec.Vec.new _,
    alloc.vec.Vec.from [.ConstSmall 0#u32 23#i64] (by scalar_tac),
    .Return (alloc.vec.Vec.from [0#u32] (by scalar_tac))⟩

def func : ssa.SsaFunction :=
  ⟨0#u32, 0#u32, 1#u32, 0#u16, .Boxed, alloc.vec.Vec.new _,
    alloc.vec.Vec.from [.Term] (by scalar_tac),
    alloc.vec.Vec.from [block] (by scalar_tac),
    alloc.vec.Vec.from [.Term] (by scalar_tac)⟩

/-- A boxed function whose only instruction computes the small integer 23. -/
def answerProgram : lower_rt.LowProgram :=
  ⟨alloc.vec.Vec.from ["m", "exit_value"] (by scalar_tac),
    alloc.vec.Vec.from [⟨func, alloc.vec.Vec.new _⟩] (by scalar_tac),
    alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩

theorem atFunction :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lower_rt.LowFunction)
      answerProgram.functions 0#usize = ok ⟨func, alloc.vec.Vec.new _⟩ :=
  BeamcProofs.Sim.vec_index_at _ _ _ rfl

/-- The fixture places the live result in the x86-64 return register. -/
def answerAssignment : witness.FuncRegAllocWitness :=
  ⟨0#u32, 0#u32, alloc.vec.Vec.from [(0#u32, .Reg 0#u8)] (by scalar_tac)⟩

-- The validator allocates 2,113 stamp slots. Prove the first read and write
-- directly so the evaluation need not expand the entire vector.
private def zeroMarks : alloc.vec.Vec U32 :=
  alloc.vec.Vec.from (List.replicate 2113 0#u32) (by simp; scalar_tac)

private def markFirst (v : U32) : alloc.vec.Vec U32 := zeroMarks.set 0#usize v

private theorem resizeMarks :
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32) 2113#usize 0#u32 =
      ok zeroMarks := by
  obtain ⟨out, h, eq⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new U32) 2113#usize 0#u32 rfl)
  have same : out = zeroMarks := by
    apply alloc.vec.Vec.ext
    have n : (2113#usize : Usize).val = 2113 := by scalar_tac
    simpa only [zeroMarks, alloc.vec.Vec.from_val, List.resize, alloc.vec.Vec.new,
      List.length_nil, Nat.sub_zero, List.take_nil, List.nil_append, Nat.zero_le, ite_true, n] using eq
  exact same ▸ h

private theorem readMark :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) zeroMarks 0#usize =
      ok 0#u32 := by
  apply BeamcProofs.Sim.vec_index_at
  calc
    zeroMarks.val[(0#usize : Usize).val]? =
        (List.replicate 2113 (0#u32 : U32))[(0#usize : Usize).val]? :=
      congrArg (fun xs : List U32 => xs[(0#usize : Usize).val]?) (alloc.vec.Vec.from_val _ _)
    _ = some 0#u32 :=
      List.getElem?_replicate_of_lt (show (0#usize : Usize).val < 2113 by scalar_tac)

private theorem writeMark :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) zeroMarks 0#usize =
      ok (0#u32, markFirst) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  unfold alloc.vec.Vec.index_mut_usize
  have h := readMark
  rw [alloc.vec.Vec.index_slice_index] at h
  rw [h]
  change Std.bind (ok (0#u32 : U32)) _ = _
  rw [bind_ok]
  rfl

attribute [local cbv_opaque] zeroMarks markFirst

def locations : alloc.vec.Vec (Option witness.PhysLoc) :=
  alloc.vec.Vec.from [some (.Reg 0#u8)] (by scalar_tac)

private def emptyLocations : alloc.vec.Vec (Option witness.PhysLoc) :=
  alloc.vec.Vec.from [none] (by scalar_tac)

def live : lower_rt.Liveness :=
  ⟨alloc.vec.Vec.from [0#u32, 0#u32] (by scalar_tac), alloc.vec.Vec.new _⟩

def webs : lower_rt.BsWebs :=
  ⟨alloc.vec.Vec.new _, 0#u32⟩

private def oneValue : Slice ssa.ValId := Slice.from [0#u32] (by scalar_tac)

private theorem stampOneStep :
    mach.stamp_vals_loop.body locations oneValue ⟨zeroMarks, 2#u32⟩ true 0#usize =
      ok (cont (⟨markFirst 2#u32, 2#u32⟩, true, 1#usize)) := by
  have atValue : Slice.index_usize oneValue 0#usize = ok 0#u32 :=
    BeamcProofs.Sim.slice_index_ok' _ _ _ rfl
  have atLoc : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option witness.PhysLoc))
      locations (UScalar.cast .Usize (0#u32 : U32)) = ok (some (.Reg 0#u8)) :=
    BeamcProofs.Sim.vec_index_at _ _ _ (by rw [BeamcProofs.Ssa.cast_usize]; rfl)
  have atId : mach.loc_id (.Reg 0#u8) = ok 0#usize := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have bound : (0#usize : Usize) < Slice.len oneValue := by
    change (0#usize : Usize) < 1#usize
    scalar_tac
  have distinct : (0#u32 : U32) ≠ 2#u32 := by decide
  have incr : (0#usize : Usize) + 1#usize = ok 1#usize := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  simp only [mach.stamp_vals_loop.body, bound, ite_true, atValue, bind_ok, lift, atLoc,
    atId, readMark, distinct, ite_false, writeMark, incr]
  change Std.bind (ok ((⟨markFirst 2#u32, 2#u32⟩ : mach.Stamp), true)) _ = _
  rw [bind_ok]
  rfl

@[local cbv_eval] private theorem stampOne :
    mach.stamp_vals ⟨zeroMarks, 2#u32⟩ locations oneValue =
      ok (true, ⟨markFirst 2#u32, 2#u32⟩) := by
  unfold mach.stamp_vals mach.stamp_vals_loop
  rw [loop.eq_1]
  change Std.bind (mach.stamp_vals_loop.body _ _ _ _ _) _ = _
  rw [stampOneStep, bind_ok]
  change loop _ ((⟨markFirst 2#u32, 2#u32⟩ : mach.Stamp), true, (1#usize : Usize)) = _
  rw [loop.eq_1]
  have stop : ¬ (1#usize : Usize) < Slice.len oneValue := by
    change ¬ (1#usize : Usize) < 1#usize
    scalar_tac
  simp only [mach.stamp_vals_loop.body, stop, ite_false, bind_ok]

open Lean Meta in
local cbv_simproc ↓ stampWitness (mach.stamp_vals _ _ _) := fun e => do
  let proof := mkConst ``stampOne
  let some (_, lhs, rhs) := (← inferType proof).eq? | return .rfl
  if ← withTransparency .all (isDefEq e lhs) then return .step rhs proof
  return .rfl

theorem liveRun : lower_rt.compute_liveness func = ok live := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl

theorem websRun : lower_rt.bs_webs_lv func live = ok webs := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl

private theorem locRun : mach.validate_regalloc_w_loop0 func.val_types answerAssignment.frame_size
    answerAssignment.assignments mach.X86_REGS.alloc mach.X86_REGS.falloc func.val_types.len
    emptyLocations (-1)#i64 true false 0#usize = ok (locations, true, false) := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl

private theorem defsRun :
    mach.validate_regalloc_w_loop1 func.blocks locations true 0#usize = ok true := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv)

private theorem interfRun : mach.validate_regalloc_w_loop2 func.id func.mod_atom func.fun_atom
    func.arity func.conv func.param_types func.ret_types func.blocks func.val_types
    live webs Target.LinuxX86_64 locations true 0#usize ⟨zeroMarks, 0#u32⟩ = ok true := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv)

private theorem validateFixture :
    mach.validate_regalloc_w func live webs .LinuxX86_64 answerAssignment = ok (.Ok locations) := by
  have hfunc : core.cmp.PartialEq.ne.trait_default ssa.FuncId.Insts.CoreCmpPartialEqFuncId
      answerAssignment.func func.id = ok false := by
    conv_lhs => cbv
  have hframe : answerAssignment.frame_size % 8#u32 = ok 0#u32 := by rfl
  have hsize : ¬ answerAssignment.frame_size > mach.MAX_SPILL_BYTES := by
    unfold answerAssignment mach.MAX_SPILL_BYTES
    scalar_tac
  have hloc : alloc.vec.Vec.resize (core.option.Option.Insts.CoreCloneClone
      BeamcCore.Mach.witness.PhysLoc.Insts.CoreCloneClone) (alloc.vec.Vec.new (Option witness.PhysLoc))
      func.val_types.len none = ok emptyLocations := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have div : (UScalar.cast .Usize mach.MAX_SPILL_BYTES) / 8#usize = ok 2048#usize := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have add0 : (64#usize : Usize) + 2048#usize = ok 2112#usize := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have add1 : (2112#usize : Usize) + 1#usize = ok 2113#usize := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have same : ((0#u32 : U32) != 0#u32) = false := by decide
  simp only [mach.validate_regalloc_w, mach.reg_info, hfunc, hframe, same, hsize, bind_ok,
    Bool.false_eq_true, ite_false, hloc, locRun, lift, div, add0, add1,
    resizeMarks]
  change Std.bind (mach.validate_regalloc_w_loop1 func.blocks locations true 0#usize) _ = _
  rw [defsRun, bind_ok]
  change Std.bind (mach.validate_regalloc_w_loop2 func.id func.mod_atom func.fun_atom
    func.arity func.conv func.param_types func.ret_types func.blocks func.val_types
    live webs Target.LinuxX86_64 locations true 0#usize ⟨zeroMarks, 0#u32⟩) _ = _
  rw [interfRun, bind_ok]
  rfl

def answerWitnesses : Slice witness.FuncRegAllocWitness :=
  Slice.from [answerAssignment] (by scalar_tac)

theorem chosenFixture :
    mach.select_regalloc func live webs .LinuxX86_64 answerWitnesses =
      ok (.Ok (answerAssignment, locations, .Witness)) := by
  have found : mach.find_witness answerWitnesses func.id = ok (some 0#usize) := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have atZero : Slice.index_usize answerWitnesses 0#usize = ok answerAssignment :=
    BeamcProofs.Sim.slice_index_ok' _ _ _ rfl
  have compact :
      mach.compact_witness_spills func live webs .LinuxX86_64 answerAssignment locations =
        ok (answerAssignment, locations) := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  simp only [mach.select_regalloc, found, bind_ok, atZero, validateFixture, compact]
  rfl

end BeamcProofs.Mach.SelectRefinement.LocalWitness
