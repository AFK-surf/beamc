import BeamcProofs.Mach.SelectFixtureEval
import BeamcProofs.Sim.MachToIsa.Effects
import BeamcProofs.Ssa.VerifyCommon

namespace BeamcProofs.Mach.SelectRefinement.BranchWitness

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Mach BeamcCore.Opt beamc_core
open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 2500000

private def subtractEntry : ssa.SsaBlock :=
  ⟨0#u32, alloc.vec.Vec.from [0#u32, 1#u32, 2#u32] (by scalar_tac), alloc.vec.Vec.new _,
    .Branch 0#u32 1#u32 (alloc.vec.Vec.new _) 2#u32 (alloc.vec.Vec.new _)⟩

private def subtractYes : ssa.SsaBlock :=
  ⟨1#u32, alloc.vec.Vec.new _,
    alloc.vec.Vec.from [.Sub 3#u32 1#u32 2#u32 none] (by scalar_tac),
    .Return (alloc.vec.Vec.from [3#u32] (by scalar_tac))⟩

private def subtractNo : ssa.SsaBlock :=
  ⟨2#u32, alloc.vec.Vec.new _, alloc.vec.Vec.new _,
    .Return (alloc.vec.Vec.from [1#u32] (by scalar_tac))⟩

def subtractFunc : ssa.SsaFunction :=
  ⟨0#u32, 0#u32, 1#u32, 3#u16, .UnboxedWorker,
    alloc.vec.Vec.from [.Bool, .I64, .I64] (by scalar_tac),
    alloc.vec.Vec.from [.I64] (by scalar_tac),
    alloc.vec.Vec.from [subtractEntry, subtractYes, subtractNo] (by scalar_tac),
    alloc.vec.Vec.from [.Bool, .I64, .I64, .I64] (by scalar_tac)⟩

def subtractProgram : lower_rt.LowProgram :=
  ⟨alloc.vec.Vec.from ["m", "subtract_if"] (by scalar_tac),
    alloc.vec.Vec.from [⟨subtractFunc, alloc.vec.Vec.new _⟩] (by scalar_tac),
    alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩

def webs : lower_rt.BsWebs :=
  ⟨alloc.vec.Vec.new _, 0#u32⟩

private def zeroMarks : alloc.vec.Vec U32 :=
  alloc.vec.Vec.from (List.replicate 2113 0#u32) (by simp; scalar_tac)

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

-- This fixture uses three physical registers. Keep the unused stamp cells opaque
-- so the validator reduces only the cells that it accesses.
private def padding : List U32 := List.replicate 2110 0#u32

private def regMarks (a b c : U32) : alloc.vec.Vec U32 :=
  alloc.vec.Vec.from (a :: b :: c :: padding) (by simp [padding]; scalar_tac)

private theorem clearRegMarks : zeroMarks = regMarks 0#u32 0#u32 0#u32 := by
  apply alloc.vec.Vec.ext
  simp only [zeroMarks, regMarks, alloc.vec.Vec.from_val, padding]
  rw [show 2113 = 2110 + 1 + 1 + 1 from rfl, List.replicate_succ,
    List.replicate_succ, List.replicate_succ]

private theorem readRegMark {a b c : U32} {i : Usize} {x : U32}
    (atReg : ([a, b, c] : List U32)[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) (regMarks a b c) i = ok x := by
  apply BeamcProofs.Sim.vec_index_at
  calc
    (regMarks a b c).val[i.val]? = ([a, b, c] ++ padding)[i.val]? :=
      congrArg (fun xs : List U32 => xs[i.val]?) (alloc.vec.Vec.from_val _ _)
    _ = some x := by rw [List.getElem?_append_left ((List.getElem?_eq_some_iff.mp atReg).choose), atReg]

@[local cbv_eval] private theorem readRegMark0 (a b c : U32) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) (regMarks a b c) 0#usize = ok a :=
  readRegMark (i := 0#usize) rfl
@[local cbv_eval] private theorem readRegMark1 (a b c : U32) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) (regMarks a b c) 1#usize = ok b :=
  readRegMark (i := 1#usize) rfl
@[local cbv_eval] private theorem readRegMark2 (a b c : U32) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) (regMarks a b c) 2#usize = ok c :=
  readRegMark (i := 2#usize) rfl

private theorem updateRegMark {v : alloc.vec.Vec U32} {i : Usize} {x : U32}
    (atReg : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) v i = ok x) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) v i =
      ok (x, fun y => v.set i y) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  unfold alloc.vec.Vec.index_mut_usize
  rw [alloc.vec.Vec.index_slice_index] at atReg
  rw [atReg]
  change Std.bind (ok x) _ = _
  rw [bind_ok]

@[local cbv_eval] private theorem writeRegMark0 (a b c : U32) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) (regMarks a b c) 0#usize =
      ok (a, fun v => regMarks v b c) := by
  rw [updateRegMark (readRegMark0 a b c)]
  apply congrArg (fun set : U32 → alloc.vec.Vec U32 => ok (a, set))
  funext v
  apply alloc.vec.Vec.ext
  simp only [alloc.vec.Vec.set, regMarks, alloc.vec.Vec.from_val]
  change (a :: b :: c :: padding).set 0 v = v :: b :: c :: padding
  rw [List.set_cons_zero]

@[local cbv_eval] private theorem writeRegMark1 (a b c : U32) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) (regMarks a b c) 1#usize =
      ok (b, fun v => regMarks a v c) := by
  rw [updateRegMark (readRegMark1 a b c)]
  apply congrArg (fun set : U32 → alloc.vec.Vec U32 => ok (b, set))
  funext v
  apply alloc.vec.Vec.ext
  simp only [alloc.vec.Vec.set, regMarks, alloc.vec.Vec.from_val]
  change (a :: b :: c :: padding).set (0 + 1) v = a :: v :: c :: padding
  rw [List.set_cons_succ, List.set_cons_zero]

@[local cbv_eval] private theorem writeRegMark2 (a b c : U32) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) (regMarks a b c) 2#usize =
      ok (c, fun v => regMarks a b v) := by
  rw [updateRegMark (readRegMark2 a b c)]
  apply congrArg (fun set : U32 → alloc.vec.Vec U32 => ok (c, set))
  funext v
  apply alloc.vec.Vec.ext
  simp only [alloc.vec.Vec.set, regMarks, alloc.vec.Vec.from_val]
  change (a :: b :: c :: padding).set ((0 + 1) + 1) v = a :: b :: v :: padding
  rw [List.set_cons_succ, List.set_cons_succ, List.set_cons_zero]

attribute [local cbv_opaque] regMarks
private def markLocation (s : mach.Stamp) (valid : Bool) (l : witness.PhysLoc) :
    Result (mach.Stamp × Bool) := do
  let id ← mach.loc_id l
  let old ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) s.marks id
  let good ← if old = s.cur then ok false else ok valid
  let (_, set) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) s.marks id
  ok ({ s with marks := set s.cur }, good)

attribute [local cbv_opaque] markLocation

@[local cbv_eval] private theorem markRegister (a b c tick : U32) (valid : Bool)
    (l : witness.PhysLoc) :
    markLocation ⟨regMarks a b c, tick⟩ valid l = (do
      let id ← mach.loc_id l
      if id = 0#usize then ok (⟨regMarks tick b c, tick⟩, if a = tick then false else valid)
      else if id = 1#usize then ok (⟨regMarks a tick c, tick⟩, if b = tick then false else valid)
      else if id = 2#usize then ok (⟨regMarks a b tick, tick⟩, if c = tick then false else valid)
      else do
        let old ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) (regMarks a b c) id
        let good ← if old = tick then ok false else ok valid
        let (_, set) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) (regMarks a b c) id
        ok (⟨set tick, tick⟩, good)) := by
  unfold markLocation
  apply congrArg (Std.bind (mach.loc_id l))
  funext id
  dsimp only
  split
  · rename_i index
    subst id
    simp only [readRegMark0, writeRegMark0, bind_ok]
    split <;> simp only [bind_ok] <;> rfl
  · split
    · rename_i index
      subst id
      simp only [readRegMark1, writeRegMark1, bind_ok]
      split <;> simp only [bind_ok] <;> rfl
    · split
      · rename_i index
        subst id
        simp only [readRegMark2, writeRegMark2, bind_ok]
        split <;> simp only [bind_ok] <;> rfl
      · rfl

attribute [local cbv_opaque] mach.stamp_vals_loop.body mach.stamp_set_loop0.body

@[local cbv_eval] private theorem evalStampValsBody (locs : alloc.vec.Vec (Option witness.PhysLoc))
    (vals : Slice ssa.ValId) (s : mach.Stamp) (valid : Bool) (i : Usize) :
    mach.stamp_vals_loop.body locs vals s valid i = (do
      if i < vals.len then
        let v ← vals.index_usize i
        let loc ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option witness.PhysLoc))
          locs (UScalar.cast .Usize v)
        let (next, good) ← match loc with
          | none => ok (s, false)
          | some l => markLocation s valid l
        let j ← i + 1#usize
        ok (cont (next, good, j))
      else ok (done (valid, s))) := by
  unfold mach.stamp_vals_loop.body markLocation
  simp only [lift, bind_ok]
  rfl

@[local cbv_eval] private theorem evalStampSetBody (locs : alloc.vec.Vec (Option witness.PhysLoc))
    (vals skip : Slice ssa.ValId) (s : mach.Stamp) (valid : Bool) (i : Usize) :
    mach.stamp_set_loop0.body locs vals skip s valid i = (do
      if i < vals.len then
        let v ← vals.index_usize i
        let skipped ← mach.stamp_set_loop0_loop0 skip v false 0#usize
        let (next, good) ← if skipped then ok (s, valid) else do
          let loc ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option witness.PhysLoc))
            locs (UScalar.cast .Usize v)
          match loc with
          | none => ok (s, false)
          | some l => markLocation s valid l
        let j ← i + 1#usize
        ok (cont (next, good, j))
      else ok (done (valid, s))) := by
  unfold mach.stamp_set_loop0.body markLocation
  simp only [lift, bind_ok]
  rfl

def subtractLive : lower_rt.Liveness :=
  ⟨alloc.vec.Vec.from [0#u32, 0#u32, 2#u32, 3#u32] (by scalar_tac),
    alloc.vec.Vec.from [1#u32, 2#u32, 1#u32] (by scalar_tac)⟩

theorem subtractLiveRun : lower_rt.compute_liveness subtractFunc = ok subtractLive := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl

theorem subtractWebsRun : lower_rt.bs_webs_lv subtractFunc subtractLive = ok webs := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl

def subtractAssignment : witness.FuncRegAllocWitness :=
  ⟨0#u32, 0#u32, alloc.vec.Vec.from
    [(0#u32, .Reg 1#u8), (1#u32, .Reg 0#u8), (2#u32, .Reg 2#u8), (3#u32, .Reg 0#u8)]
    (by scalar_tac)⟩

def subtractLocs : alloc.vec.Vec (Option witness.PhysLoc) :=
  alloc.vec.Vec.from [some (.Reg 1#u8), some (.Reg 0#u8), some (.Reg 2#u8), some (.Reg 0#u8)]
    (by scalar_tac)

private def subtractEmptyLocs : alloc.vec.Vec (Option witness.PhysLoc) :=
  alloc.vec.Vec.from [none, none, none, none] (by scalar_tac)

private theorem subtractInterference : mach.validate_regalloc_w_loop2 subtractFunc.id subtractFunc.mod_atom subtractFunc.fun_atom
    subtractFunc.arity subtractFunc.conv subtractFunc.param_types subtractFunc.ret_types subtractFunc.blocks
    subtractFunc.val_types subtractLive webs Target.LinuxX86_64 subtractLocs true 0#usize
    ⟨regMarks 0#u32 0#u32 0#u32, 0#u32⟩ = ok true := by
  rcases System.Platform.numBits_eq with h | h <;> conv_lhs => cbv

private theorem validateSubtract :
    mach.validate_regalloc_w subtractFunc subtractLive webs .LinuxX86_64 subtractAssignment =
      ok (.Ok subtractLocs) := by
  have idCheck : core.cmp.PartialEq.ne.trait_default ssa.FuncId.Insts.CoreCmpPartialEqFuncId
      subtractAssignment.func subtractFunc.id = ok false := by conv_lhs => cbv
  have frameAligned : subtractAssignment.frame_size % 8#u32 = ok 0#u32 := by rfl
  have frameFits : ¬ subtractAssignment.frame_size > mach.MAX_SPILL_BYTES := by
    unfold subtractAssignment mach.MAX_SPILL_BYTES
    scalar_tac
  have init : alloc.vec.Vec.resize (core.option.Option.Insts.CoreCloneClone
      BeamcCore.Mach.witness.PhysLoc.Insts.CoreCloneClone) (alloc.vec.Vec.new (Option witness.PhysLoc))
      subtractFunc.val_types.len none = ok subtractEmptyLocs := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have divided : (UScalar.cast .Usize mach.MAX_SPILL_BYTES) / 8#usize = ok 2048#usize := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have covered : (64#usize : Usize) + 2048#usize = ok 2112#usize := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have sized : (2112#usize : Usize) + 1#usize = ok 2113#usize := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have sorted : mach.validate_regalloc_w_loop0 subtractFunc.val_types subtractAssignment.frame_size
      subtractAssignment.assignments mach.X86_REGS.alloc mach.X86_REGS.falloc subtractFunc.val_types.len
      subtractEmptyLocs (-1)#i64 true false 0#usize = ok (subtractLocs, true, false) := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have defs : mach.validate_regalloc_w_loop1 subtractFunc.blocks subtractLocs true 0#usize =
      ok true := by
    rcases System.Platform.numBits_eq with h | h <;> conv_lhs => cbv
  have zero : ((0#u32 : U32) != 0#u32) = false := by decide
  simp only [mach.validate_regalloc_w, mach.reg_info, idCheck, frameAligned, zero, frameFits, bind_ok,
    Bool.false_eq_true, ite_false, init, sorted, lift, divided, covered, sized, resizeMarks]
  change Std.bind (mach.validate_regalloc_w_loop1 subtractFunc.blocks subtractLocs true 0#usize) _ = _
  rw [defs, bind_ok]
  change Std.bind (mach.validate_regalloc_w_loop2 subtractFunc.id subtractFunc.mod_atom subtractFunc.fun_atom
    subtractFunc.arity subtractFunc.conv subtractFunc.param_types subtractFunc.ret_types subtractFunc.blocks
    subtractFunc.val_types subtractLive webs Target.LinuxX86_64 subtractLocs true 0#usize ⟨zeroMarks, 0#u32⟩) _ = _
  rw [clearRegMarks, subtractInterference, bind_ok]
  rfl

def subtractWitnesses : Slice witness.FuncRegAllocWitness :=
  Slice.from [subtractAssignment] (by scalar_tac)

theorem allocateSubtract :
    mach.select_regalloc subtractFunc subtractLive webs .LinuxX86_64 subtractWitnesses =
      ok (.Ok (subtractAssignment, subtractLocs, .Witness)) := by
  have found : mach.find_witness subtractWitnesses subtractFunc.id = ok (some 0#usize) := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have read : Slice.index_usize subtractWitnesses 0#usize = ok subtractAssignment :=
    BeamcProofs.Sim.slice_index_ok' _ _ _ rfl
  have compact :
      mach.compact_witness_spills subtractFunc subtractLive webs .LinuxX86_64 subtractAssignment subtractLocs =
        ok (subtractAssignment, subtractLocs) := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  simp only [mach.select_regalloc, found, bind_ok, read, validateSubtract, compact]
  rfl

theorem atFunction :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lower_rt.LowFunction)
      subtractProgram.functions 0#usize = ok ⟨subtractFunc, alloc.vec.Vec.new _⟩ :=
  BeamcProofs.Sim.vec_index_at _ _ _ rfl

end BeamcProofs.Mach.SelectRefinement.BranchWitness
