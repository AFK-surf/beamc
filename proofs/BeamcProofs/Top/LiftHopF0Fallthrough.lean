import BeamcProofs.Top.LiftHopF0BootEntry
import BeamcProofs.Sim.BeamToSsa.LiftEdgeLandings
import BeamcProofs.Sim.BeamToSsa.LiftClosedRows

/-! **The fall-through jump at the end of an open block (Front C, `JUMP-PLACED-F0`,
`LIFT-EDGE-PLACEMENT`).** A placement standing on the end of its block (`bytecode = bend`) is at the
jump `lift_block` emits to the next block, with the edge arguments `edge_args` computes from the
current register map. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

/-- At or past the block end the emitter takes no further instruction. -/
theorem LiftCfgSim.EmissionSteps.at_end {input : LiftInput} {block : Usize} {state : FnLift}
    {index stop : Usize} {finish : FnLift × Usize}
    (steps : LiftCfgSim.EmissionSteps input block (state, index) finish)
    (stopAt : state.bend.val[block.val]? = some stop) (atEnd : stop ≤ index) : finish = (state, index) := by
  rcases steps.first with done | ⟨_, _, first, _, _, _⟩
  · exact done
  · exfalso
    unfold LiftCfgSim.blockBody FnLift.lift_block_loop2.body at first
    obtain ⟨stop', hstop, first⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp first
    obtain ⟨inside, stopEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hstop
    have : stop' = stop := by
      rw [stopEq]; exact Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans stopAt)
    subst this
    have notLt : ¬ index < stop' := by
      intro lt
      have : index.val < stop'.val := lt
      have : stop'.val ≤ index.val := atEnd
      omega
    simp only [notLt, ↓reduceIte] at first
    repeat' (first
      | (rw [BeamcProofs.Ssa.bind_eq_ok] at first; obtain ⟨_, _, first⟩ := first)
      | split at first
      | dsimp only at first)
    all_goals (cases Result.ok_injective first)

/-- **The block-end step.** With the block open at its end, the emitter's last body step computes the
edge arguments to the next block and terminates the current row with the jump. -/
theorem block_end_jump {input : LiftInput} {block : Usize} {state out : FnLift} {stop : Usize}
    {result : core.result.Result Unit beamc_core.CompileError} {current : U32}
    (stopAt : state.bend.val[block.val]? = some stop) (active : state.cur = some current)
    (run : FnLift.lift_block_loop2.body input.atoms input.extra input.m input.mc input.lits block state stop =
      ok (.done (result, out)))
    (okay : result = .Ok ()) :
    ∃ (dest : Usize) (id : U32) (arguments : alloc.vec.Vec ssa.ValId),
      dest.val = block.val + 1 ∧ dest.val < state.bstart.val.length ∧
      state.ssa_of.val[dest.val]? = some id ∧ id ≠ BeamcCore.Lift.ssa.program.NONE ∧
      FnLift.edge_args state input dest none stop = ok (.Ok arguments) ∧
      FnLift.terminate state (.Jump id arguments) = ok out := by
  subst okay
  unfold FnLift.lift_block_loop2.body at run
  obtain ⟨stop', hstop, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain ⟨inside, stopEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hstop
  have : stop' = stop := by
    rw [stopEq]; exact Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans stopAt)
  subst this
  have notLt : ¬ stop' < stop' := fun lt => by
    have : stop'.val < stop'.val := lt
    omega
  have isSome : core.option.Option.is_some state.cur = true := by
    simp [core.option.Option.is_some, active]
  simp only [notLt, ↓reduceIte, isSome] at run
  obtain ⟨dest, hdest, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  have destV := BeamcProofs.Ssa.add1_ok _ _ hdest
  split at run
  · obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
  rename_i room
  have roomV : dest.val < state.bstart.val.length := by
    have : ¬ dest.val ≥ (alloc.vec.Vec.len state.bstart).val := room
    rw [alloc.vec.Vec.len_val] at this
    simp only [alloc.vec.Vec.length] at this
    omega
  obtain ⟨id, hid, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain ⟨idIn, idEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hid
  have idAt : state.ssa_of.val[dest.val]? = some id := by rw [idEq]; exact List.getElem?_eq_getElem idIn
  split at run
  · obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
  rename_i named
  obtain ⟨r, hr, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  cases r with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨r1, hr1, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    have e := ControlFlow.done.inj (Result.ok_injective run)
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e
    exact absurd hr1 (BeamcProofs.Frontend.from_residual_ne_ok _ _ _)
  | Ok arguments =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨id', hid', run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    rw [hid] at hid'
    obtain rfl := Result.ok_injective hid'
    obtain ⟨out', terminated, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    have e := ControlFlow.done.inj (Result.ok_injective run)
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    exact ⟨dest, id, arguments, destV, roomV, idAt, named, hr, terminated⟩

/-- Terminating the current row sets its terminator and closes it. -/
theorem terminate_row {state out : FnLift} {term : ssa.SsaTerm} {current : U32} {row : ssa.SsaBlock}
    (run : FnLift.terminate state term = ok out) (active : state.cur = some current)
    (rowAt : state.blocks.val[current.val]? = some row) :
    out.blocks.val[current.val]? = some { row with term } ∧ out.cur = none ∧
      out.blocks.val.length = state.blocks.val.length ∧ out.ssa_of = state.ssa_of := by
  unfold FnLift.terminate at run
  simp only [lift, bind_ok] at run
  obtain ⟨⟨rows, closed⟩, step, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective run
  rw [active] at step
  have inside : current.val < state.blocks.slice.val.length := (List.getElem?_eq_some_iff.mp rowAt).1
  obtain ⟨rows', spec, shape⟩ :=
    BeamcProofs.Opt.Extracted.LiftEmission.terminate_block_spec state.blocks.slice current term inside
  rw [spec] at step
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective step)
  have rowEq : state.blocks.slice.val[current.val] = row :=
    Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans rowAt)
  refine ⟨?_, rfl, ?_, rfl⟩
  · show rows'.val[current.val]? = _
    rw [shape, List.getElem?_set_self inside, rowEq]
  · show rows'.val.length = _
    rw [shape, List.length_set]
    rfl

/-- **The placed block end.** A placement on the end of its open block stands on the jump to the next
block: the emitted row is the placed prefix row with the terminator `Jump id arguments`, the
arguments being `edge_args` to the next block at the block end. -/
theorem FramePlacement.stop_edge {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t) {stop : Usize}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (atEnd : site.bytecode = stop)
    (fits : site.lifted.emitted.blocks.val.length < 2 ^ 32) :
    ∃ (dest : Usize) (id : U32) (arguments : alloc.vec.Vec ssa.ValId),
      dest.val = site.block.val + 1 ∧ dest.val < site.state.bstart.val.length ∧
      site.state.ssa_of.val[dest.val]? = some id ∧ id ≠ BeamcCore.Lift.ssa.program.NONE ∧
      FnLift.edge_args site.state site.lifted.input dest none stop = ok (.Ok arguments) ∧
      site.original = { site.prefixRow with term := .Jump id arguments } := by
  obtain ⟨next, blockIn, blockOut, start, finish, path, run, width, suffix, started, walked, rest, last⟩ :=
    site.emission
  have finishEq := LiftCfgSim.EmissionSteps.at_end rest stopAt (by rw [atEnd])
  subst finishEq
  rw [atEnd] at last
  obtain ⟨dest, id, arguments, destV, room, idAt, named, edge, terminated⟩ :=
    block_end_jump stopAt site.active last rfl
  obtain ⟨rowOut, closedOut, lenOut, numsOut⟩ := terminate_row terminated site.active site.prefixAt
  -- the rows after this block leave the terminated row alone
  have frame := site.lifted.emitsIn_frame site.emission
  have outNumbers : blockOut.ssa_of = site.lifted.start.ssa_of := numsOut.trans frame.2.1
  have scheduled := (LiftEmissionGrowth.function_steps_grow site.lifted.schedule).2.2.length_le
  dsimp only at scheduled
  obtain ⟨range, distinct⟩ := site.lifted.startNumbers (by omega)
  have origin := LiftClosedRows.cursor_origin site.lifted site.emission site.active fits
  have inside : site.current.val < blockOut.blocks.val.length := (List.getElem?_eq_some_iff.mp rowOut).1
  have kept := (LiftClosedRows.function_steps_freeze suffix (c := site.current)
    (by rw [closedOut]; exact nofun) inside (by
      intro b id' later found present same
      subst same
      dsimp only at later found
      rw [outNumbers] at found
      rcases origin with own | fresh
      · have hb := (List.getElem?_eq_some_iff.mp found).1
        have hblock := (List.getElem?_eq_some_iff.mp own).1
        have := distinct b hb site.block.val hblock (found.trans own.symm) (by
          rw [found]
          intro equal
          exact present (Option.some.inj equal))
        omega
      · have := range _ (List.mem_of_getElem? found) present
        omega) fits).2
  rw [rowOut, site.originalAt] at kept
  exact ⟨dest, id, arguments, destV, room, idAt, named, edge, Option.some.inj kept⟩

/-- **The jump the placed block end fetches.** The terminated row's jump, remapped to the compacted
destination row, is the target instruction at the placement. -/
theorem FramePlacement.stop_fetch {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t) {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (located : CoreToFullSsa.ModuleFunctionAt core site.fn site.base)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {id : U32} {arguments : alloc.vec.Vec ssa.ValId}
    (shape : site.original = { site.prefixRow with term := .Jump id arguments })
    {destination : ssa.SsaBlock} (destRow : site.lifted.emitted.blocks.val[id.val]? = some destination)
    (destReached : LiftReachability.Reachable site.lifted.emitted.blocks id.val) :
    ∃ (dest : U32) (finalDest : ssa.SsaBlock),
      site.fn.blocks.val[dest.val]? = some finalDest ∧ finalDest.params = destination.params ∧
      program.fetch t.point = some (.reference (.control (.condBr (.constant (.bool true))
          ⟨CoreToFullSsa.blockPc site.fn site.base dest.val, (destination.params.val.zip arguments.val).map
            (fun (d, a) => (CoreToFullSsa.slot site.entry.params.val d, CoreToFullSsa.operand site.entry.params.val a))⟩
          ⟨CoreToFullSsa.blockPc site.fn site.base dest.val, (destination.params.val.zip arguments.val).map
            (fun (d, a) => (CoreToFullSsa.slot site.entry.params.val d, CoreToFullSsa.operand site.entry.params.val a))⟩))) := by
  obtain ⟨visited, ids, _, width, _, _, reachable, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits site.lifted.compaction
  obtain ⟨dense, moved, final, header, _, rank, remapped, row, _, _, finalTerm, instructions⟩ :=
    retained _ _ site.originalAt site.reachable
  have inside := (List.getElem?_eq_some_iff.mp site.originalAt).1
  have denseEq : dense.val = site.dense.val := by
    rw [rank, site.rank]
    apply reachable_rank_congr (by rw [width]; omega) (by rw [site.visitedWidth]; omega)
    intro i
    exact (reachable i).trans (site.visitedRows i).symm
  have finalEq : final = site.row := by
    rw [denseEq, site.rowAt] at row
    exact (Option.some.inj row).symm
  subst finalEq
  obtain ⟨dest, _, finalDest, _, destId, _, _, finalDestRow, _, params, _, _⟩ :=
    retained id.val destination destRow destReached
  have term : site.original.term = .Jump id arguments := by rw [shape]
  have remappedTerm := remapped.2.2.2
  rw [term] at remappedTerm
  obtain ⟨newId, numbered, newTerm⟩ := LiftEdges.remap_jump remappedTerm
  rw [BeamcProofs.Ssa.deref_val, destId] at numbered
  obtain rfl := Option.some.inj numbered
  obtain ⟨entry, tail, entryAt, translated, fetched, _⟩ :=
    LiftSsaExt.linked_rows_at projected site.lifted.installed located site.dense.val site.row site.rowAt
  rw [site.entryAt] at entryAt
  obtain rfl := Option.some.inj entryAt
  rw [finalTerm, newTerm] at translated
  by_cases arity : destination.params.val.length = arguments.val.length
  · simp [LiftSsaExt.termBlock, LiftSsaExt.term, CoreToFullSsa.term, CoreToFullSsa.edge, finalDestRow, params,
      arity] at translated
    obtain rfl := translated
    refine ⟨dest, finalDest, finalDestRow, params, ?_⟩
    have instrsEq : site.original.instrs = site.prefixRow.instrs := by rw [shape]
    have offset : site.offset = site.row.instrs.val.length := by
      have lower := site.widthLower
      rw [site.offsetEq, instrsEq]
      rw [instrsEq] at lower
      omega
    rw [site.targetPc, offset]
    exact fetched
  · simp [LiftSsaExt.termBlock, LiftSsaExt.term, CoreToFullSsa.term, CoreToFullSsa.edge, finalDestRow, params,
      arity] at translated

/-- **Named input `EDGE-ARGS-DEFINED` (C3 ruling 12-12; real fix G4-bsmatch: `RegistersAgree`
"mapped ⇒ defined on the source side").** At a placement, every value the lifter maps a register to
reads in the target frame. -/
def EdgeArgsDefined : Prop :=
  ∀ (core : ssa.SsaProgram) [ProgOf core] {s t : Frame} (site : FramePlacement core s t) (r : Nat)
    (id : ssa.ValId), site.state.regs.val[r]? = some (some id) →
    ((CoreToFullSsa.operand site.entry.params.val id).read t.regs).isSome

end BeamcProofs.Sim.BeamToSsa.LiftMixed
