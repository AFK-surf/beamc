import BeamcCore.LowerRt.Funs
import BeamcProofs.Opt.Extracted.MergeBlocks
import BeamcProofs.Sim.SsaToMach.ReductionPlacement

namespace BeamcProofs.Sim.SsaToMach.LowerRtPlacement

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Ssa (bind_eq_ok vidx_ok push_ok add1_ok)
open BeamcProofs.Opt.Extracted (loop_partial)
open BeamcProofs.Opt.Extracted.MergeBlocks (clone_instr)
open BeamcProofs.Spec

private def cost : ssa.SsaInstr → Nat
  | .RedsCheck c => c.val
  | _ => 0

private def charging : ssa.SsaInstr → Bool
  | .RedsCheck c => decide (0 < c.val)
  | _ => false

private def bump (total : U32) : ssa.SsaInstr → U32
  | .RedsCheck c => core.num.U32.saturating_add total c
  | _ => total

private theorem bump_val (total : U32) (instruction : ssa.SsaInstr) :
    (bump total instruction).val = min U32.max (total.val + cost instruction) := by
  have bounded : total.val ≤ U32.max := by simpa [U32.max, U32.numBits] using total.le_max
  cases instruction <;> simp [bump, cost, min_eq_right bounded]
  unfold core.num.U32.saturating_add UScalar.saturating_add
  change ((BitVec.ofNat 32 (min (UScalar.max .U32) (total.val + _))).toNat) = _
  rw [show UScalar.max .U32 = U32.max by simp [U32.max, U32.numBits],
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  exact lt_of_le_of_lt (Nat.min_le_left _ _) (by simp [U32.max, U32.numBits])

private theorem costLoop {block : ssa.SsaBlock} {out : U32}
    (run : lower_rt.block_reds_cost_loop block 0#u32 0#usize = ok out) :
    out.val = min U32.max (block.instrs.val.map cost).sum := by
  unfold lower_rt.block_reds_cost_loop at run
  refine loop_partial _
    (fun (total, cursor) => cursor.val ≤ block.instrs.val.length ∧
      total.val = min U32.max ((block.instrs.val.take cursor.val).map cost).sum)
    (fun final => final.val = min U32.max (block.instrs.val.map cost).sum)
    ?_ _ (by simp) _ run
  rintro ⟨total, cursor⟩ ⟨bounded, counted⟩
  constructor
  · intro final stopped
    simp only [lower_rt.block_reds_cost_loop.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · rename_i last
      change ¬ cursor.val < block.instrs.val.length at last
      have atEnd : cursor.val = block.instrs.val.length := by omega
      cases Result.ok_injective stopped
      simpa only [atEnd, List.take_length] using counted
  · intro next advanced
    simp only [lower_rt.block_reds_cost_loop.body] at advanced
    split at advanced
    · obtain ⟨instruction, read, rest⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨within, found⟩ := vidx_ok _ _ _ read
      obtain ⟨updated, summed, rest⟩ := (bind_eq_ok _ _ _).mp rest
      have updatedCost : updated = bump total instruction := by
        cases instruction <;> exact (Result.ok_injective summed).symm
      subst updated
      obtain ⟨following, increment, continued⟩ := (bind_eq_ok _ _ _).mp rest
      cases Result.ok_injective continued
      have index := add1_ok _ _ increment
      refine ⟨by omega, ?_⟩
      rw [index, List.take_succ_eq_append_getElem within, List.map_append, List.sum_append,
        bump_val, counted, found]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      omega
    · cases Result.ok_injective advanced

private theorem hoistLoop {old initial out : alloc.vec.Vec ssa.SsaInstr}
    (run : lower_rt.hoist_reds_loop old initial 0#usize = ok out) :
    out.val = initial.val ++ old.val.filter (fun i => !charging i) := by
  unfold lower_rt.hoist_reds_loop at run
  refine loop_partial _
    (fun (result, cursor) => cursor.val ≤ old.val.length ∧
      result.val = initial.val ++ (old.val.take cursor.val).filter (fun i => !charging i))
    (fun final => final.val = initial.val ++ old.val.filter (fun i => !charging i))
    ?_ _ (by simp) _ run
  rintro ⟨result, cursor⟩ ⟨bounded, copied⟩
  constructor
  · intro final stopped
    simp only [lower_rt.hoist_reds_loop.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · rename_i last
      change ¬ cursor.val < old.val.length at last
      have atEnd : cursor.val = old.val.length := by omega
      cases Result.ok_injective stopped
      simpa only [atEnd, List.take_length] using copied
  · intro next advanced
    simp only [lower_rt.hoist_reds_loop.body] at advanced
    split at advanced
    · obtain ⟨instruction, read, rest⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨within, found⟩ := vidx_ok _ _ _ read
      obtain ⟨test, tested, rest⟩ := (bind_eq_ok _ _ _).mp rest
      have sameTest : test = charging instruction := by
        cases instruction <;> exact (Result.ok_injective tested).symm
      subst test
      obtain ⟨updated, update, rest⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨following, increment, continued⟩ := (bind_eq_ok _ _ _).mp rest
      cases Result.ok_injective continued
      have index := add1_ok _ _ increment
      refine ⟨by omega, ?_⟩
      rw [index, List.take_succ_eq_append_getElem within, List.filter_append, ← found]
      by_cases charged : charging instruction = true
      · simp only [charged, ite_true] at update
        cases Result.ok_injective update
        simp [copied, charged]
      · simp [charged, clone_instr, bind_ok] at update
        rw [push_ok _ _ _ update, copied, List.append_assoc]
        simp [Bool.eq_false_of_not_eq_true charged]
    · cases Result.ok_injective advanced

/-- Read the charge information of the real CoreSSA row. The placeholder
retains the position of every other instruction for this projection. -/
def checkRow : ssa.SsaInstr → FullSsa.Block
  | .RedsCheck c => .control (.checkReductions c.val)
  | _ => .control (.branch 0)

private theorem cost_row (instr : ssa.SsaInstr) :
    ReductionPlacement.checkCost (checkRow instr) = cost instr := by cases instr <;> rfl

private theorem charging_row (instr : ssa.SsaInstr) :
    ReductionPlacement.positiveCheck (checkRow instr) = charging instr := by cases instr <;> rfl

/-- The successful extracted production run computes the reference u32 cost. -/
theorem block_reds_cost {block : ssa.SsaBlock} {out : U32}
    (run : lower_rt.block_reds_cost block = ok out) :
    out.val = ReductionPlacement.blockCost (block.instrs.val.map checkRow) := by
  rw [costLoop run]
  simp [ReductionPlacement.blockCost, List.map_map, Function.comp_def, cost_row, U32.max, U32.numBits]

/-- The production result keeps each other CoreSSA row in order and replaces
the positive checks with the one passed to hoist_reds. -/
theorem hoist_reds_rows {block : ssa.SsaBlock} {charge : U32} {out : alloc.vec.Vec ssa.SsaInstr}
    (run : lower_rt.hoist_reds block charge = ok out) :
    out.val = (if 0 < charge.val then [.RedsCheck charge] else []) ++
      block.instrs.val.filter (fun i => !charging i) := by
  unfold lower_rt.hoist_reds at run
  obtain ⟨capacity, _, rest⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨initial, initialized, loop⟩ := (bind_eq_ok _ _ _).mp rest
  rw [hoistLoop loop]
  by_cases positive : 0 < charge.val
  · have guard : charge > 0#u32 := positive
    simp only [guard, ite_true] at initialized
    rw [push_ok _ _ _ initialized]
    simp [positive, alloc.vec.Vec.with_capacity]
  · have guard : ¬ charge > 0#u32 := positive
    simp only [guard, ite_false] at initialized
    cases Result.ok_injective initialized
    simp [positive, alloc.vec.Vec.with_capacity]

/-- The raw production instruction list implements the same front placement
and positive-check filtering as the reference over FullSsa check rows. -/
theorem hoist_reds {block : ssa.SsaBlock} {charge : U32} {out : alloc.vec.Vec ssa.SsaInstr}
    (run : lower_rt.hoist_reds block charge = ok out) :
    out.val.map checkRow = ReductionPlacement.placeCost charge.val (block.instrs.val.map checkRow) := by
  unfold ReductionPlacement.placeCost
  rw [hoist_reds_rows run, List.map_append, List.filter_map]
  simp only [Function.comp_def, charging_row]
  by_cases zero : charge.val = 0
  · simp [zero]
  · have positive : 0 < charge.val := Nat.pos_of_ne_zero zero
    simp [zero, positive, checkRow]

/-- Compose the two production kernels with the entry-block rule. The output
implements the reference placement on the projected list of check rows. -/
theorem place_entry {block : ssa.SsaBlock} {total : U32} {out : alloc.vec.Vec ssa.SsaInstr}
    (entry : Bool) (summed : lower_rt.block_reds_cost block = ok total)
    (hoisted : lower_rt.hoist_reds block (if entry && total.val == 0 then 1#u32 else total) = ok out) :
    out.val.map checkRow = ReductionPlacement.place entry (block.instrs.val.map checkRow) := by
  have computed := block_reds_cost summed
  have selected : (if entry && total.val == 0 then (1#u32 : U32) else total).val =
      ReductionPlacement.entryCost entry (block.instrs.val.map checkRow) := by
    rw [ReductionPlacement.entryCost, ← computed]
    split <;> rfl
  rw [hoist_reds hoisted, ReductionPlacement.place, selected]

end BeamcProofs.Sim.SsaToMach.LowerRtPlacement
