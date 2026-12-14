import BeamcProofs.Sim.BeamToSsa.LiftEdgeLabel
import BeamcProofs.Sim.BeamToSsa.LiftEmissionSchedule

set_option Elab.async false
set_option maxHeartbeats 2000000

/-! # Closed rows of the production lifter

A row that is not the cursor row and is not the number of a later block is
never written again by the function emitter. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftClosedRows

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

/-- A block start points the cursor at the block's own number and keeps the rows. -/
theorem block_start_cursor {state : FnLift} {block : Usize} {start : FnLift × Usize}
    (started : LiftLiteral.BlockStarts state block start) :
    ∃ number, state.ssa_of.val[block.val]? = some number ∧ start.1.cur = some number ∧
      start.1.blocks = state.blocks := by
  obtain ⟨cleared, reset, setup⟩ := started
  change Std.bind (alloc.vec.Vec.index _ state.ssa_of block) _ = _ at setup
  obtain ⟨number, numbered, setup⟩ := (bind_eq_ok _ _ _).mp setup
  simp only [lift, bind_ok] at setup
  obtain ⟨row, atRow, setup⟩ := (bind_eq_ok _ _ _).mp setup
  rw [LiftEmissionGrowth.clone_names, bind_ok] at setup
  obtain ⟨regs, bound, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨current, again, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain ⟨_, _, setup⟩ := (bind_eq_ok _ _ _).mp setup
  obtain rfl := Result.ok_injective setup
  obtain ⟨inside, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ numbered
  obtain ⟨_, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ again
  exact ⟨_, List.getElem?_eq_getElem inside, rfl, rfl⟩

private theorem steps_index {input : LiftInput} {start finish : FnLift × Usize}
    (steps : LiftCfgSim.FunctionEmissionSteps input start finish) : start.2.val ≤ finish.2.val := by
  induction steps with
  | refl => exact Nat.le_refl _
  | skip _ _ advance ih => rw [advance]; exact Nat.le_succ_of_le ih
  | emit _ _ _ advance ih => rw [advance]; exact Nat.le_succ_of_le ih

/-- The function schedule never writes a row that is closed at its start,
unless that row is the number of a block it emits. -/
theorem function_steps_freeze {input : LiftInput} {start finish : FnLift × Usize}
    (steps : LiftCfgSim.FunctionEmissionSteps input start finish) {c : U32}
    (closed : start.1.cur ≠ some c) (inside : c.val < start.1.blocks.val.length)
    (others : ∀ (b : Nat) (id : U32), start.2.val ≤ b → start.1.ssa_of.val[b]? = some id →
      id ≠ BeamcCore.Lift.ssa.program.NONE → id ≠ c)
    (fits : finish.1.blocks.val.length < 2 ^ 32) :
    finish.1.cur ≠ some c ∧ finish.1.blocks.val[c.val]? = start.1.blocks.val[c.val]? := by
  revert fits
  induction steps with
  | refl => exact fun _ => ⟨closed, rfl⟩
  | skip _ _ _ ih => exact ih
  | @emit state emitted b next path numbered run _ ih =>
    intro fits
    dsimp only at fits ih ⊢
    obtain ⟨first, last, setup, walked, stop⟩ := LiftLiteral.block_start_emission run
    have grown := (LiftEmissionGrowth.emission_steps_grow walked).trans (LiftEmissionGrowth.block_finish_grows stop)
    obtain ⟨number, numberAt, cursor, sameRows⟩ := block_start_cursor setup
    have wider := grown.rows.length_le
    rw [sameRows] at wider
    obtain ⟨_, kept⟩ := ih (by omega)
    have earlier := (LiftEmissionGrowth.function_steps_grow path).2.2.length_le
    dsimp only at earlier
    have numbers := (LiftEmissionGrowth.function_steps_frame path).2
    obtain ⟨id, recorded, present⟩ := numbered
    have same : id = number := Option.some.inj (recorded.symm.trans numberAt)
    subst id
    rw [numbers] at recorded
    have distinct := others b.val number (steps_index path) recorded present
    rcases grown.frozen with full | frozen
    · omega
    · have stillInside : c.val < first.1.blocks.val.length := by rw [sameRows]; omega
      obtain ⟨moved, row⟩ := frozen c stillInside (by
        rw [cursor]
        intro equal
        exact distinct (Option.some.inj equal))
      refine ⟨moved, row.trans ?_⟩
      rw [sameRows]
      exact kept

/-- The cursor row of a live emission position is its block's own number or a
row created after the block started. -/
theorem cursor_origin {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction} (lifted : LiftMixed.LinkedLift core f)
    {block index : Usize} {state : FnLift} {current : U32}
    (emission : lifted.emitsIn block index state) (active : state.cur = some current)
    (fits : lifted.emitted.blocks.val.length < 2 ^ 32) :
    lifted.start.ssa_of.val[block.val]? = some current ∨ lifted.start.blocks.val.length ≤ current.val := by
  obtain ⟨_, blockIn, blockOut, start, finish, path, run, _, suffix, started, before, after, last⟩ := emission
  obtain ⟨number, numberAt, cursor, sameRows⟩ := block_start_cursor started
  have walked := LiftEmissionGrowth.emission_steps_grow before
  have rest := (LiftEmissionGrowth.emission_steps_grow after).trans (LiftEmissionGrowth.block_finish_grows last)
  have tail := (LiftEmissionGrowth.function_steps_grow suffix).2.2.length_le
  have prefixRows := (LiftEmissionGrowth.function_steps_grow path).2.2.length_le
  have numbers := (LiftEmissionGrowth.function_steps_frame path).2
  dsimp only at tail prefixRows numbers
  have restRows := rest.rows.length_le
  rw [numbers] at numberAt
  rcases walked.frozen with full | frozen
  · omega
  by_cases inside : current.val < start.1.blocks.val.length
  · left
    by_cases same : start.1.cur = some current
    · rw [cursor] at same
      rw [← Option.some.inj same]
      exact numberAt
    · exact ((frozen current inside same).1 active).elim
  · right
    rw [sameRows] at inside
    omega

/-- A row that an instruction of a live emission position leaves is the final emitted row, when it
is the block's own row or a row created after the block started (`origin`: the cursor row, or a
fresh row such as a trampoline) and the dispatch leaves the cursor off it. The cursor-row case, the dispatch moves the cursor off it (`moved`): to `none`
(the block ends with `Jump`, `Return`, `Switch`, …) or to a fresh row (a
mid-block `branch_on` / `finish_branch`, which opens the continuation block).
`inside` is read in the state after the dispatch. The rest of the block's
emission and the block finish never write the row again and never return the
cursor to it (`Grows.frozen`); the function schedule after the block writes
only fresh rows and the rows of later blocks, whose numbers differ from it. -/
theorem row_final {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction} (lifted : LiftMixed.LinkedLift core f)
    {block index skip stop : Usize} {state closed : FnLift} {current : U32}
    (emission : lifted.emitsIn block index state)
    (origin : lifted.start.ssa_of.val[block.val]? = some current ∨ lifted.start.blocks.val.length ≤ current.val)
    {cursor : U32} (active : state.cur = some cursor)
    (stopAt : state.bend.val[block.val]? = some stop) (within : index < stop)
    (dispatch : FnLift.lift_instr state lifted.input index block = ok (.Ok skip, closed))
    (moved : closed.cur ≠ some current) (inside : current.val < closed.blocks.val.length)
    (fits : lifted.emitted.blocks.val.length < 2 ^ 32) :
    lifted.emitted.blocks.val[current.val]? = closed.blocks.val[current.val]? := by
  have frame := lifted.emitsIn_frame emission
  have step := LiftEmissionGrowth.lift_instr_grows dispatch
  obtain ⟨_, _, rest⟩ := lifted.emitsIn_successor emission active stopAt within dispatch
  obtain ⟨next, _, blockOut, _, finish, _, _, following, suffix, _, _, remaining, last⟩ := rest
  -- the rest of the block keeps the closed row
  have grown := (LiftEmissionGrowth.emission_steps_grow remaining).trans (LiftEmissionGrowth.block_finish_grows last)
  have tail := (LiftEmissionGrowth.function_steps_grow suffix).2.2.length_le
  dsimp only at tail
  obtain ⟨away, kept⟩ : blockOut.cur ≠ some current ∧
      blockOut.blocks.val[current.val]? = closed.blocks.val[current.val]? := by
    rcases grown.frozen with full | frozen
    · omega
    · exact frozen current inside moved
  have outInside : current.val < blockOut.blocks.val.length := by
    have := grown.rows.length_le
    dsimp only at this
    omega
  have outNumbers : blockOut.ssa_of = lifted.start.ssa_of :=
    grown.numbers.trans (step.numbers.trans frame.2.1)
  have scheduled := (LiftEmissionGrowth.function_steps_grow lifted.schedule).2.2.length_le
  dsimp only at scheduled
  obtain ⟨range, distinct⟩ := lifted.startNumbers (by omega)
  -- the function schedule after the block keeps it too
  refine ((function_steps_freeze suffix (c := current) away outInside ?_ fits).2).trans kept
  intro b id later found present same
  subst same
  dsimp only at later found
  rw [outNumbers] at found
  rcases origin with own | fresh
  · have hb := (List.getElem?_eq_some_iff.mp found).1
    have hblock := (List.getElem?_eq_some_iff.mp own).1
    have := distinct b hb block.val hblock (found.trans own.symm) (by
      rw [found]
      intro equal
      exact present (Option.some.inj equal))
    omega
  · have := range id (List.mem_of_getElem? found) present
    omega

/-- A row closed by an instruction of a live emission position is the final
emitted row, whenever the dispatch moves the cursor off it (`moved`): `row_final` at the cursor
row. -/
theorem closed_row_final {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction} (lifted : LiftMixed.LinkedLift core f)
    {block index skip stop : Usize} {state closed : FnLift} {current : U32}
    (emission : lifted.emitsIn block index state) (active : state.cur = some current)
    (stopAt : state.bend.val[block.val]? = some stop) (within : index < stop)
    (dispatch : FnLift.lift_instr state lifted.input index block = ok (.Ok skip, closed))
    (moved : closed.cur ≠ some current) (inside : current.val < closed.blocks.val.length)
    (fits : lifted.emitted.blocks.val.length < 2 ^ 32) :
    lifted.emitted.blocks.val[current.val]? = closed.blocks.val[current.val]? :=
  row_final lifted emission (cursor_origin lifted emission active fits) active stopAt within dispatch moved inside fits

end BeamcProofs.Sim.BeamToSsa.LiftClosedRows
