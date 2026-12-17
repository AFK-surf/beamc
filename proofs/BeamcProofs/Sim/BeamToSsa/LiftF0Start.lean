import BeamcProofs.Sim.BeamToSsa.LiftF0Block
import BeamcProofs.Sim.BeamToSsa.LiftStartParams

/-! The `lift_all` prefix before the block loop: the synthetic entry row and
one empty row per reachable block, numbered above the entry row. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftF0Rows

set_option maxHeartbeats 3000000
set_option maxRecDepth 2048

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok vidx_ok push_ok add1_ok)
open BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth (Post post_loop flow)
open BeamcProofs.Sim.BeamToSsa.LiftF0Compact (F0Emit F0TermOut RowsOk)

/-- Rows with an empty body ending in `Unreachable`. -/
def Blank (blocks : List ssa.SsaBlock) : Prop :=
  ∀ row ∈ blocks, row.instrs.val = [] ∧ row.term = .Unreachable

/-- Block numbers above the entry row, while the rows fit a block number. -/
def Fresh (blocks : List ssa.SsaBlock) (numbers : List U32) : Prop :=
  blocks.length < 2 ^ 32 → ∀ id ∈ numbers, id ≠ ssa.program.NONE → 1 ≤ id.val

theorem blank_set_params {blocks : List ssa.SsaBlock} (blank : Blank blocks) (i : Nat) (row : ssa.SsaBlock)
    (found : blocks[i]? = some row) (params : alloc.vec.Vec ssa.ValId) :
    Blank (blocks.set i { row with params }) := by
  intro next member
  rcases List.mem_or_eq_of_mem_set member with old | rfl
  · exact blank next old
  · exact blank row (List.mem_of_getElem? found)

/-- The live-in parameter loop only allocates values. -/
theorem live_shape {state after : FnLift} {total : U32} {b : Usize}
    {pr pr' : alloc.vec.Vec U32} {ps ps' : alloc.vec.Vec ssa.ValId} {r : U32}
    (run : FnLift.lift_all_loop1_loop0 state total b pr ps r = ok (after, pr', ps')) :
    after = { state with val_types := after.val_types } := by
  unfold FnLift.lift_all_loop1_loop0 at run
  refine post_loop
    (body := fun cursor => FnLift.lift_all_loop1_loop0.body total b cursor.1 cursor.2.1 cursor.2.2.1 cursor.2.2.2)
    (invariant := fun (cursor : FnLift × alloc.vec.Vec U32 × alloc.vec.Vec ssa.ValId × U32) =>
      cursor.1 = { state with val_types := cursor.1.val_types })
    (property := fun out => out.1 = { state with val_types := out.1.val_types })
    rfl ?_ _ run
  rintro ⟨current, regs, names, register⟩ same step stepped
  change current = { state with val_types := current.val_types } at same
  dsimp only at stepped
  unfold FnLift.lift_all_loop1_loop0.body at stepped
  split at stepped
  · obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨bit, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨⟨next, nextRegs, nextNames⟩, chosen, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain rfl := Result.ok_injective stepped
    split at chosen
    · obtain ⟨_, _, chosen⟩ := (bind_eq_ok _ _ _).mp chosen
      obtain ⟨_, _, chosen⟩ := (bind_eq_ok _ _ _).mp chosen
      obtain ⟨_, _, chosen⟩ := (bind_eq_ok _ _ _).mp chosen
      obtain ⟨⟨id, allocated⟩, fresh, chosen⟩ := (bind_eq_ok _ _ _).mp chosen
      obtain ⟨_, _, chosen⟩ := (bind_eq_ok _ _ _).mp chosen
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective chosen) |>.imp_right Prod.mk.inj
      obtain ⟨shape, _, _⟩ := LiftStartParams.new_val_shape fresh
      change allocated = { state with val_types := allocated.val_types }
      rw [shape, same]
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective chosen) |>.imp_right Prod.mk.inj
      exact same
  · obtain rfl := Result.ok_injective stepped
    exact same

/-- The schedule invariant over the loop's field tuple. -/
def SchedInv (before : FnLift) (nb : Nat) (fi : ssa.program.FuncInfo) (blocks : alloc.vec.Vec ssa.SsaBlock)
    (numbers : alloc.vec.Vec U32) (b : Nat) : Prop :=
  Blank blocks.val ∧ 1 ≤ blocks.val.length ∧ blocks.val.length ≤ before.blocks.val.length + b ∧ b ≤ nb ∧
    Fresh blocks.val numbers.val ∧ fi = before.fi

/-- The block schedule adds empty rows numbered above the entry row. -/
theorem schedule_blank {before scheduled : FnLift} {nb : Usize} {total : U32}
    (blank : Blank before.blocks.val) (entryRow : 1 ≤ before.blocks.val.length)
    (fresh : Fresh before.blocks.val before.ssa_of.val)
    (run : LiftLiteral.entrySchedule before nb total 0#usize = ok (LiftLiteral.entryScheduleFields scheduled)) :
    SchedInv before nb.val scheduled.fi scheduled.blocks scheduled.ssa_of nb.val := by
  change loop (LiftLiteral.entryScheduleBody nb total) (LiftLiteral.entryScheduleCursor before 0#usize) = _ at run
  have result := post_loop (body := LiftLiteral.entryScheduleBody nb total)
    (invariant := fun c => SchedInv before nb.val c.2.2.1 c.2.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.2.2.1
      c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.val)
    (property := fun c => SchedInv before nb.val c.2.2.1 c.2.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.2.2.1 nb.val)
    (start := LiftLiteral.entryScheduleCursor before 0#usize)
    ⟨blank, entryRow, Nat.le_add_right _ _, by show (0#usize).val ≤ nb.val; simp, fresh, rfl⟩ ?_ _ run
  · exact result
  rintro ⟨v, i, fi, l, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, o, v12, index⟩ held step stepped
  change SchedInv before nb.val fi v7 v9 index.val at held
  obtain ⟨rowsBlank, nonempty, width, bounded, numbersFresh, sameFi⟩ := held
  dsimp only [LiftLiteral.entryScheduleBody] at stepped
  unfold FnLift.lift_all_loop1.body at stepped
  split at stepped
  · rename_i inside
    have insideVal : index.val < nb.val := by scalar_tac
    obtain ⟨slot, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    by_cases reachable : core.option.Option.is_some slot = true
    · simp only [ite_eq_left reachable, lift, bind_ok] at stepped
      obtain ⟨⟨id, made⟩, newBlock, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨⟨_, numbered⟩, opening, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨⟨live, regs, params⟩, allocated, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨⟨row, put⟩, opened, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨next, nextRun, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain rfl := Result.ok_injective stepped
      have nextVal := add1_ok _ _ nextRun
      have liveShape := live_shape allocated
      obtain ⟨openInside, rowEq, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ opened
      obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ opening
      unfold FnLift.new_block at newBlock
      simp only [lift, bind_ok] at newBlock
      obtain ⟨blocks, pushed, newBlock⟩ := (bind_eq_ok _ _ _).mp newBlock
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective newBlock)
      have appended := push_ok _ _ _ pushed
      clear stepped
      have liveBlocks : live.blocks = blocks := by rw [liveShape]
      have liveNumbers : live.ssa_of = v9.set index (UScalar.cast .U32 (alloc.vec.Vec.len v7)) := by
        rw [liveShape]
      have liveFi : live.fi = fi := by rw [liveShape]
      have size : blocks.val.length = v7.val.length + 1 := by
        rw [appended, List.length_append, List.length_singleton]
      change SchedInv before nb.val live.fi (live.blocks.set _ _) live.ssa_of next.val
      rw [liveFi, liveNumbers]
      refine ⟨?_, ?_, ?_, by omega, ?_, sameFi⟩
      · rw [alloc.vec.Vec.set_val_eq]
        have blankAll : Blank live.blocks.val := by
          rw [liveBlocks, appended]
          intro r member
          rcases List.mem_append.mp member with old | new
          · exact rowsBlank r old
          · obtain rfl := List.mem_singleton.mp new
            exact ⟨rfl, rfl⟩
        refine blank_set_params blankAll _ _ ?_ _
        rw [rowEq]; exact List.getElem?_eq_getElem openInside
      · simp [alloc.vec.Vec.set_val_eq, liveBlocks, size]
      · simp only [alloc.vec.Vec.set_val_eq, List.length_set, liveBlocks, size]
        omega
      · intro fits id member present
        simp only [alloc.vec.Vec.set_val_eq, List.length_set, liveBlocks, size] at fits
        rw [alloc.vec.Vec.set_val_eq] at member
        rcases List.mem_or_eq_of_mem_set member with old | rfl
        · exact numbersFresh (by omega) id old present
        · rw [UScalar.cast_val_eq]
          have length : (alloc.vec.Vec.len v7).val = v7.val.length := by simp
          rw [length, Nat.mod_eq_of_lt (by simp; omega)]
          exact nonempty
    · simp only [ite_eq_right reachable] at stepped
      obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain ⟨next, nextRun, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
      obtain rfl := Result.ok_injective stepped
      have nextVal := add1_ok _ _ nextRun
      change SchedInv before nb.val fi v7 v9 next.val
      exact ⟨rowsBlank, nonempty, by omega, by omega, numbersFresh, sameFi⟩
  · rename_i past
    have pastVal : nb.val ≤ index.val := by scalar_tac
    obtain rfl := Result.ok_injective stepped
    change SchedInv before nb.val fi v7 v9 nb.val
    exact ⟨rowsBlank, nonempty, by omega, le_refl _, numbersFresh, sameFi⟩

end BeamcProofs.Sim.BeamToSsa.LiftF0Rows
