import BeamcCore.LowerRt.Funs
import BeamcProofs.Opt.Extracted.MergeBlocks
import BeamcProofs.Sim.SsaToMach.ReductionPlacement

namespace BeamcProofs.Sim.SsaToMach.LowerRtPlacement

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Ssa (bind_eq_ok vidx_ok push_ok add1_ok spec_iff_ok)
open BeamcProofs.Opt.Extracted (loop_partial)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open BeamcProofs.Opt.Extracted.MergeBlocks (clone_instr clone_function)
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
theorem block_reds_cost_of_ok {block : ssa.SsaBlock} {out : U32}
    (run : lower_rt.block_reds_cost block = ok out) :
    out.val = ReductionPlacement.blockCost (block.instrs.val.map checkRow) := by
  rw [costLoop run]
  simp [ReductionPlacement.blockCost, List.map_map, Function.comp_def, cost_row, U32.max, U32.numBits]

/-- The production result keeps each other CoreSSA row in order and replaces
the positive checks with the one passed to hoist_reds. -/
theorem hoist_reds_rows_of_ok {block : ssa.SsaBlock} {charge : U32} {out : alloc.vec.Vec ssa.SsaInstr}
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
  rw [hoist_reds_rows_of_ok run, List.map_append, List.filter_map]
  simp only [Function.comp_def, charging_row]
  by_cases zero : charge.val = 0
  · simp [zero]
  · have positive : 0 < charge.val := Nat.pos_of_ne_zero zero
    simp [zero, positive, checkRow]

theorem hoisted_checkRow_head {block : ssa.SsaBlock} {cost : U32} {out : alloc.vec.Vec ssa.SsaInstr}
    (run : lower_rt.hoist_reds block cost = ok out) (positive : 0 < cost.val) :
    (out.val.map checkRow).head? = some (.control (.checkReductions cost.val)) := by
  rw [hoist_reds run]
  simp [ReductionPlacement.placeCost, Nat.ne_of_gt positive]

/-- Compose the two production kernels with the entry-block rule. The output
implements the reference placement on the projected list of check rows. -/
theorem place_entry {block : ssa.SsaBlock} {total : U32} {out : alloc.vec.Vec ssa.SsaInstr}
    (entry : Bool) (summed : lower_rt.block_reds_cost block = ok total)
    (hoisted : lower_rt.hoist_reds block (if entry && total.val == 0 then 1#u32 else total) = ok out) :
    out.val.map checkRow = ReductionPlacement.place entry (block.instrs.val.map checkRow) := by
  have computed := block_reds_cost_of_ok summed
  have selected : (if entry && total.val == 0 then (1#u32 : U32) else total).val =
      ReductionPlacement.entryCost entry (block.instrs.val.map checkRow) := by
    rw [ReductionPlacement.entryCost, ← computed]
    split <;> rfl
  rw [hoist_reds hoisted, ReductionPlacement.place, selected]

private theorem loop_terminates {State Output : Type}
    (body : State → Result (ControlFlow State Output)) (remaining : State → Nat)
    (invariant : State → Prop)
    (step : ∀ state, invariant state →
      (∃ out, body state = ok (.done out)) ∨
        (∃ next, body state = ok (.cont next) ∧ invariant next ∧ remaining next < remaining state)) :
    ∀ state, invariant state → ∃ out, loop body state = ok out := by
  intro state
  induction rank : remaining state using Nat.strong_induction_on generalizing state with
  | _ n ih =>
    intro valid
    rw [loop.eq_1]
    obtain ⟨out, finished⟩ | ⟨next, continued, nextValid, decreases⟩ := step state valid
    · exact ⟨out, by simp only [finished, bind_ok]⟩
    · obtain ⟨out, run⟩ := ih (remaining next) (rank ▸ decreases) next rfl nextValid
      exact ⟨out, by simp only [continued, bind_ok, run]⟩

private theorem read_instruction {rows : alloc.vec.Vec ssa.SsaInstr} {i : Usize}
    (inside : i < rows.len) :
    ∃ instr, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr) rows i = ok instr := by
  rw [alloc.vec.Vec.index_slice_index]
  obtain ⟨instr, read, _⟩ := (spec_iff_ok _ _).mp (alloc.vec.Vec.index_usize_spec rows i inside)
  exact ⟨instr, read⟩

private theorem next_index (i : Usize) (room : i.val < Usize.max) :
    ∃ next, i + 1#usize = ok next ∧ next.val = i.val + 1 := by
  simpa using (spec_iff_ok _ _).mp (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))

/-- The production accumulation terminates for every extracted block.
The vector's own length bound suffices for all index increments. -/
theorem block_reds_cost (block : ssa.SsaBlock) :
    ∃ out, lower_rt.block_reds_cost block = ok out ∧
      out.val = ReductionPlacement.blockCost (block.instrs.val.map checkRow) := by
  have terminates : ∃ out, lower_rt.block_reds_cost block = ok out := by
    unfold lower_rt.block_reds_cost lower_rt.block_reds_cost_loop
    refine loop_terminates _ (fun state => block.instrs.val.length - state.2.val)
      (fun _ => True) ?_ _ trivial
    rintro ⟨total, cursor⟩ _
    by_cases inside : cursor < block.instrs.len
    · have within : cursor.val < block.instrs.val.length := inside
      obtain ⟨instr, read⟩ := read_instruction inside
      obtain ⟨next, advanced, index⟩ := next_index cursor (within.trans_le block.instrs.property)
      right
      refine ⟨(bump total instr, next), ?_, trivial, ?_⟩
      · simp only [lower_rt.block_reds_cost_loop.body, inside, ite_true, read, bind_ok]
        cases instr <;> simp only [bump, advanced, bind_ok]
      · change block.instrs.val.length - next.val < block.instrs.val.length - cursor.val
        omega
    · exact Or.inl ⟨total, by simp only [lower_rt.block_reds_cost_loop.body, inside, ite_false]⟩
  obtain ⟨out, run⟩ := terminates
  exact ⟨out, run, block_reds_cost_of_ok run⟩

private theorem hoist_terminates (rows : alloc.vec.Vec ssa.SsaInstr) (room : rows.val.length < Usize.max)
    (initial : alloc.vec.Vec ssa.SsaInstr) (small : initial.val.length ≤ 1) :
    ∃ out, lower_rt.hoist_reds_loop rows initial 0#usize = ok out := by
  unfold lower_rt.hoist_reds_loop
  refine loop_terminates _ (fun state => rows.val.length - state.2.val)
    (fun state => state.1.val.length ≤ state.2.val + 1) ?_ _ (by simpa using small)
  rintro ⟨saved, cursor⟩ length
  by_cases inside : cursor < rows.len
  · have within : cursor.val < rows.val.length := inside
    have currentRoom : cursor.val < Usize.max := by omega
    obtain ⟨instr, read⟩ := read_instruction inside
    obtain ⟨next, advanced, index⟩ := next_index cursor currentRoom
    have tested : lower_rt.hoist_reds_loop.body rows saved cursor =
        (do
          let updated ← if charging instr then ok saved else alloc.vec.Vec.push saved instr
          let i ← cursor + 1#usize
          ok (.cont (updated, i))) := by
      simp only [lower_rt.hoist_reds_loop.body, inside, ite_true, read, bind_ok]
      cases instr <;> simp only [charging, clone_instr, bind_ok] <;> rfl
    have decreases : rows.val.length - next.val < rows.val.length - cursor.val := by omega
    right
    by_cases positive : charging instr = true
    · refine ⟨(saved, next), by simp only [tested, positive, ite_true, bind_ok, advanced], ?_, decreases⟩
      change saved.val.length ≤ next.val + 1
      change saved.val.length ≤ cursor.val + 1 at length
      omega
    · change saved.val.length ≤ cursor.val + 1 at length
      obtain ⟨updated, pushed, size⟩ := (spec_iff_ok _ _).mp
        (alloc.vec.Vec.push_spec saved instr (by omega))
      refine ⟨(updated, next), by
        simp only [tested, Bool.eq_false_of_not_eq_true positive, Bool.false_eq_true,
          ite_false, pushed, bind_ok, advanced], ?_, decreases⟩
      change updated.val.length ≤ next.val + 1
      rw [size, List.length_append]
      simp only [List.length_cons, List.length_nil]
      omega
  · exact Or.inl ⟨saved, by simp only [lower_rt.hoist_reds_loop.body, inside, ite_false]⟩

/-- The allocation request and every push fit when one extra row fits.
The production pass terminates and preserves every noncharging row in order. -/
theorem hoist_reds_rows (block : ssa.SsaBlock) (charge : U32)
    (room : block.instrs.val.length < Usize.max) :
    ∃ out, lower_rt.hoist_reds block charge = ok out ∧
      out.val = (if 0 < charge.val then [.RedsCheck charge] else []) ++
        block.instrs.val.filter (fun i => !charging i) := by
  obtain ⟨capacity, capacityOk, _⟩ := next_index block.instrs.len room
  let empty := alloc.vec.Vec.with_capacity ssa.SsaInstr capacity
  have emptyRows : empty.val = [] := rfl
  have first : ∃ initial,
      (if charge > 0#u32 then alloc.vec.Vec.push empty (.RedsCheck charge) else ok empty) = ok initial ∧
      initial.val.length ≤ 1 := by
    split
    · obtain ⟨initial, pushed, size⟩ := (spec_iff_ok _ _).mp
        (alloc.vec.Vec.push_spec empty (.RedsCheck charge) (by rw [emptyRows]; scalar_tac))
      exact ⟨initial, pushed, by simp [size, emptyRows]⟩
    · exact ⟨empty, rfl, by simp [emptyRows]⟩
  obtain ⟨initial, started, small⟩ := first
  obtain ⟨out, finished⟩ := hoist_terminates block.instrs room initial small
  have run : lower_rt.hoist_reds block charge = ok out := by
    simp only [lower_rt.hoist_reds, capacityOk, bind_ok, ← show empty =
      alloc.vec.Vec.with_capacity ssa.SsaInstr capacity from rfl, started, finished]
  exact ⟨out, run, hoist_reds_rows_of_ok run⟩

/-- Every production block selected for a mandatory check uses its summed
cost, with the same one-reduction fallback as the entry/retreat rule. Its
head check and the native immediate are both positive. -/
theorem place_required_debit (block : ssa.SsaBlock)
    (room : block.instrs.val.length < Usize.max) :
    ∃ total out, lower_rt.block_reds_cost block = ok total ∧
      let cost := if total.val = 0 then 1#u32 else total
      lower_rt.hoist_reds block cost = ok out ∧
      out.val[0]? = some (.RedsCheck cost) ∧ 0 < cost.val ∧
      0 < (ReductionPlacement.debitImmediate cost.val).val ∧
      (ReductionPlacement.debitImmediate cost.val).val < 4096 := by
  obtain ⟨total, summed, _⟩ := block_reds_cost block
  let cost := if total.val = 0 then 1#u32 else total
  have nonzero : 0 < cost.val := by
    unfold cost
    split
    · scalar_tac
    · omega
  obtain ⟨out, hoisted, rows⟩ := hoist_reds_rows block cost room
  have head : out.val[0]? = some (.RedsCheck cost) := by
    rw [rows, ite_eq_left nonzero]
    rfl
  obtain ⟨positive, fits⟩ := ReductionPlacement.emittedCost_positive nonzero
  refine ⟨total, out, summed, hoisted, head, nonzero, ?_, ?_⟩
  · rw [ReductionPlacement.debitImmediate_val]
    exact_mod_cast positive
  · rw [ReductionPlacement.debitImmediate_val]
    exact_mod_cast fits

/-- A successfully hoisted large charge selects a positive twelve-bit debit.
The source retains its full charge at the resulting entry check. -/
theorem hoist_reds_large_debit {block : ssa.SsaBlock} {cost : U32} {out : alloc.vec.Vec ssa.SsaInstr}
    (run : lower_rt.hoist_reds block cost = ok out) (large : 4095 < cost.val) :
    (out.val.map checkRow).head? = some (.control (.checkReductions cost.val)) ∧
    (ReductionPlacement.debitImmediate cost.val).val = 4095 := by
  have nonzero : cost.val ≠ 0 := by omega
  constructor
  · rw [hoist_reds run]
    simp [ReductionPlacement.placeCost, nonzero]
  · rw [ReductionPlacement.debitImmediate_val, ReductionPlacement.emittedCost_large (by omega)]
    rfl

/-- A production check family whose operations are invisible in FullSsa traces. -/
inductive RuntimeCheck where
  | reductions
  | heap

def RuntimeCheck.keepInstruction : RuntimeCheck → ssa.SsaInstr → Bool
  | .reductions, .RedsCheck _ => false
  | .heap, .HeapCheck _ => false
  | _, _ => true

def blockWithoutChecks (check : RuntimeCheck) (block : ssa.SsaBlock) :
    ssa.BlockId × alloc.vec.Vec ssa.ValId × ssa.SsaTerm × List ssa.SsaInstr :=
  (block.id, block.params, block.term, block.instrs.val.filter check.keepInstruction)

private theorem hoist_reds_filter {block : ssa.SsaBlock} {charge : U32}
    {out : alloc.vec.Vec ssa.SsaInstr} (run : lower_rt.hoist_reds block charge = ok out) :
    out.val.filter (RuntimeCheck.reductions.keepInstruction) =
      block.instrs.val.filter (RuntimeCheck.reductions.keepInstruction) := by
  rw [hoist_reds_rows_of_ok run, List.filter_append, List.filter_filter]
  have combine (i : ssa.SsaInstr) : (RuntimeCheck.reductions.keepInstruction i && !charging i) =
      RuntimeCheck.reductions.keepInstruction i := by
    cases i <;> simp [charging, RuntimeCheck.keepInstruction]
  simp only [combine]
  split <;> rfl

/-- Keep the function metadata and value types independently of its blocks. -/
def functionHeader (f : ssa.SsaFunction) : ssa.SsaFunction :=
  { f with blocks := alloc.vec.Vec.new _ }

/-- Replacing a block's instructions preserves the erased layout when the
replacement has the same filtered instructions as the original row. -/
theorem replace_check_row (check : RuntimeCheck) {current initial : ssa.SsaFunction}
    {b : Usize} (before : b.val < initial.blocks.val.length)
    (inside : b.val < current.blocks.val.length) {rows : alloc.vec.Vec ssa.SsaInstr}
    (same : current.blocks.val.map (blockWithoutChecks check) =
      initial.blocks.val.map (blockWithoutChecks check))
    (filtered : rows.val.filter check.keepInstruction =
      initial.blocks.val[b.val].instrs.val.filter check.keepInstruction) :
    (current.blocks.set b { current.blocks.val[b.val] with instrs := rows }).val.map
      (blockWithoutChecks check) = initial.blocks.val.map (blockWithoutChecks check) := by
  have row := congrArg (fun xs => xs[b.val]?) same
  simp only [List.getElem?_map, List.getElem?_eq_getElem before,
    List.getElem?_eq_getElem inside, Option.map_some, Option.some.injEq] at row
  have instructions := congrArg (fun view => view.2.2.2) row
  have preserved : blockWithoutChecks check { current.blocks.val[b.val] with instrs := rows } =
      blockWithoutChecks check current.blocks.val[b.val] := by
    simp only [blockWithoutChecks] at instructions ⊢
    rw [filtered, instructions]
  rw [alloc.vec.Vec.set_val_eq, List.map_set, preserved, ← same]
  apply List.ext_getElem?
  intro j
  by_cases atSlot : j = b.val
  · subst j
    rw [List.getElem?_set_self (by simpa)]
    simp [List.getElem?_eq_getElem inside]
  · rw [List.getElem?_set_ne (Ne.symm atSlot)]

private theorem insert_rows_preserved {count cursor : Usize} {costs : alloc.vec.Vec U32}
    {needs : alloc.vec.Vec Bool} {initial out : ssa.SsaFunction}
    (run : lower_rt.insert_cycle_reductions_loop5 initial.blocks count costs cursor needs initial =
      ok out) :
    functionHeader out = functionHeader initial ∧
      out.blocks.val.map (blockWithoutChecks .reductions) = initial.blocks.val.map (blockWithoutChecks .reductions) := by
  unfold lower_rt.insert_cycle_reductions_loop5 at run
  refine loop_partial _
    (fun (_, _, f) => functionHeader f = functionHeader initial ∧
      f.blocks.val.map (blockWithoutChecks .reductions) =
      initial.blocks.val.map (blockWithoutChecks .reductions))
    (fun f => functionHeader f = functionHeader initial ∧
      f.blocks.val.map (blockWithoutChecks .reductions) =
      initial.blocks.val.map (blockWithoutChecks .reductions)) ?_ _ ⟨rfl, rfl⟩ _ run
  rintro ⟨cost, b, current⟩ ⟨header, preserved⟩
  constructor
  · intro result finished
    simp only [lower_rt.insert_cycle_reductions_loop5.body] at finished
    split at finished
    · iterate 5
        obtain ⟨_, _, finished⟩ := (bind_eq_ok _ _ _).mp finished
      obtain ⟨⟨_, _⟩, _, rest⟩ := (bind_eq_ok _ _ _).mp finished
      obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp rest
      cases Result.ok_injective advanced
    · cases Result.ok_injective finished
      exact ⟨header, preserved⟩
  · rintro ⟨nextCost, nextIndex, next⟩ continued
    simp only [lower_rt.insert_cycle_reductions_loop5.body] at continued
    split at continued
    · obtain ⟨_, _, rest⟩ := (bind_eq_ok _ _ _).mp continued
      obtain ⟨_, _, rest⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨original, read, rest⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨_, _, rest⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨rows, hoisted, rest⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨⟨block, write⟩, opened, rest⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp rest
      have same := congrArg (fun st : alloc.vec.Vec U32 × Usize × ssa.SsaFunction => st.2.2)
        (ControlFlow.cont.inj (Result.ok_injective advanced))
      dsimp only at same
      subst next
      obtain ⟨originalBound, rfl⟩ := vidx_ok _ _ _ read
      obtain ⟨currentBound, rfl, rfl⟩ := vidx_mut_ok _ _ _ _ opened
      exact ⟨header, replace_check_row .reductions originalBound currentBound preserved
        (hoist_reds_filter hoisted)⟩
    · cases Result.ok_injective continued

/-- **Where the reductions pass puts its check**: a written row is its original with every
positive reduction check removed and at most one put in front. -/
def HoistShape (original rows : List ssa.SsaInstr) : Prop :=
  ∃ c : U32, rows = (if 0 < c.val then [.RedsCheck c] else []) ++ original.filter (fun i => !charging i)

/-- A row `HoistShape` keeps ends with the original's last instruction unless that is a positive
reduction check, and its rows after the leading reduction checks start like the original's. -/
theorem HoistShape.not_charging_mem {original rows : List ssa.SsaInstr}
    (shape : HoistShape original rows) {i : ssa.SsaInstr} (member : i ∈ rows)
    (notCheck : ∀ c, i ≠ .RedsCheck c) : i ∈ original := by
  obtain ⟨c, rfl⟩ := shape
  rcases List.mem_append.mp member with front | kept
  · split at front
    · simp at front; exact absurd front (notCheck c)
    · simp at front
  · exact (List.mem_filter.mp kept).1

private theorem insert_rows_hoisted {count cursor : Usize} {costs : alloc.vec.Vec U32}
    {needs : alloc.vec.Vec Bool} {initial out : ssa.SsaFunction}
    (run : lower_rt.insert_cycle_reductions_loop5 initial.blocks count costs cursor needs initial =
      ok out) :
    ∀ (j : Nat) (rg : ssa.SsaBlock), out.blocks.val[j]? = some rg →
      ∃ rf, initial.blocks.val[j]? = some rf ∧
        (rg.instrs.val = rf.instrs.val ∨ HoistShape rf.instrs.val rg.instrs.val) := by
  unfold lower_rt.insert_cycle_reductions_loop5 at run
  let inv (f : ssa.SsaFunction) := ∀ (j : Nat) (rg : ssa.SsaBlock), f.blocks.val[j]? = some rg →
      ∃ rf, initial.blocks.val[j]? = some rf ∧
        (rg.instrs.val = rf.instrs.val ∨ HoistShape rf.instrs.val rg.instrs.val)
  refine loop_partial _ (fun (_, _, f) => inv f) (fun f => inv f) ?_ _
    (fun j rg at_ => ⟨rg, at_, .inl rfl⟩) _ run
  rintro ⟨cost, b, current⟩ hcur
  constructor
  · intro result finished
    simp only [lower_rt.insert_cycle_reductions_loop5.body] at finished
    split at finished
    · iterate 5
        obtain ⟨_, _, finished⟩ := (bind_eq_ok _ _ _).mp finished
      obtain ⟨⟨_, _⟩, _, rest⟩ := (bind_eq_ok _ _ _).mp finished
      obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp rest
      cases Result.ok_injective advanced
    · cases Result.ok_injective finished
      exact hcur
  · rintro ⟨nextCost, nextIndex, next⟩ continued
    simp only [lower_rt.insert_cycle_reductions_loop5.body] at continued
    split at continued
    · obtain ⟨_, _, rest⟩ := (bind_eq_ok _ _ _).mp continued
      obtain ⟨_, _, rest⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨original, read, rest⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨_, _, rest⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨rows, hoisted, rest⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨⟨block, write⟩, opened, rest⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp rest
      have same := congrArg (fun st : alloc.vec.Vec U32 × Usize × ssa.SsaFunction => st.2.2)
        (ControlFlow.cont.inj (Result.ok_injective advanced))
      dsimp only at same
      subst next
      obtain ⟨originalBound, rfl⟩ := vidx_ok _ _ _ read
      obtain ⟨currentBound, rfl, rfl⟩ := vidx_mut_ok _ _ _ _ opened
      intro j rg at_
      simp only [alloc.vec.Vec.set_val_eq] at at_
      by_cases here : j = b.val
      · subst here
        rw [List.getElem?_set_self currentBound] at at_
        cases Option.some.inj at_
        exact ⟨_, List.getElem?_eq_getElem originalBound, .inr ⟨_, hoist_reds_rows_of_ok hoisted⟩⟩
      · rw [List.getElem?_set_ne (Ne.symm here)] at at_
        exact hcur j rg at_
    · cases Result.ok_injective continued

/-- The real pass preserves block order, ids, parameters, terminators and
all instructions other than reduction checks. -/
theorem insert_cycle_reductions_layout {f out : ssa.SsaFunction}
    (run : lower_rt.insert_cycle_reductions f = ok out) :
    functionHeader out = functionHeader f ∧
      out.blocks.val.map (blockWithoutChecks .reductions) = f.blocks.val.map (blockWithoutChecks .reductions) := by
  simp only [lower_rt.insert_cycle_reductions, clone_function, lift, bind_ok] at run
  iterate 18
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  exact insert_rows_preserved run

/-- **The reductions pass's check placement**: every row of the output is its input row, or the
input row with positive reduction checks removed and at most one put in front (`HoistShape`). -/
theorem insert_cycle_reductions_hoisted {f out : ssa.SsaFunction}
    (run : lower_rt.insert_cycle_reductions f = ok out) :
    ∀ (j : Nat) (rg : ssa.SsaBlock), out.blocks.val[j]? = some rg →
      ∃ rf, f.blocks.val[j]? = some rf ∧
        (rg.instrs.val = rf.instrs.val ∨ HoistShape rf.instrs.val rg.instrs.val) := by
  simp only [lower_rt.insert_cycle_reductions, clone_function, lift, bind_ok] at run
  iterate 18
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  exact insert_rows_hoisted run

/-- The production placement pass updates instructions in existing block slots. -/
theorem insert_cycle_reductions_block_count {f out : ssa.SsaFunction}
    (run : lower_rt.insert_cycle_reductions f = ok out) :
    out.blocks.val.length = f.blocks.val.length := by
  simpa only [List.length_map] using congrArg List.length (insert_cycle_reductions_layout run).2

end BeamcProofs.Sim.SsaToMach.LowerRtPlacement
