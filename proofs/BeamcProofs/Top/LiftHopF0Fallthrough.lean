import BeamcProofs.Top.LiftHopF0BootEntry
import BeamcProofs.Sim.BeamToSsa.LiftEdgeLandings
import BeamcProofs.Sim.BeamToSsa.LiftClosedRows
import BeamcProofs.Sim.BeamToSsa.LiftEdgeProduction
import BeamcProofs.Sim.BeamToSsa.LiftSplitLabels

/-! **The fall-through jump at the end of an open block (Front C, `JUMP-PLACED-F0`,
`LIFT-EDGE-PLACEMENT`).** A placement standing on the end of its block (`bytecode = bend`) is at the
jump `lift_block` emits to the next block, with the edge arguments `edge_args` computes from the
current register map. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftF0Split

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok vidx_ok push_ok add1_ok)

/-- A block of `split_blocks` ends at a label inside the function, except the last block, which ends
at the function end. -/
def EndsAtLabels (code : alloc.vec.Vec beam.BeamInstr) (info : ssa.program.FuncInfo)
    (ends : alloc.vec.Vec Usize) : Prop :=
  ∀ (k : Nat) (p : Usize), ends.val[k]? = some p →
    (k + 1 = ends.val.length ∧ p.val = info.end.val) ∨
      (opAt code p.val = some beam.opcodes.OP_LABEL ∧ p.val < info.end.val)

/-- Block starts lie at or after the function start. -/
def StartsAfter (info : ssa.program.FuncInfo) (starts : alloc.vec.Vec Usize) : Prop :=
  ∀ (k : Nat) (p : Usize), starts.val[k]? = some p → info.start.val ≤ p.val

private theorem sub1_ok (k k1 : Usize) (h : k - 1#usize = ok k1) : k1.val = k.val - 1 := by
  have := UScalar.sub_equiv k 1#usize
  rw [h] at this; simp at this; omega

/-- Each block starts before it ends. -/
def StartsBeforeEnds (starts ends : alloc.vec.Vec Usize) : Prop :=
  ∀ (k : Nat) (p q : Usize), starts.val[k]? = some p → ends.val[k]? = some q → p.val < q.val

theorem split_ends_labels {self after : FnLift} {input : LiftInput} (empty : self.bend.val = [])
    (emptyStarts : self.bstart.val = [])
    (run : FnLift.split_blocks self input = ok (.Ok (), after)) :
    EndsAtLabels input.m.code self.fi after.bend ∧ StartsAfter self.fi after.bstart ∧
      after.bstart.val.length = after.bend.val.length ∧ StartsBeforeEnds after.bstart after.bend ∧
      after.bstart.val.length ≤ input.m.code.val.length := by
  unfold FnLift.split_blocks at run
  obtain ⟨⟨status, starts, ends, marks⟩, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨statusOk, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  subst statusOk
  unfold FnLift.split_blocks_loop at loopRun
  let Inv (state : alloc.vec.Vec Usize × alloc.vec.Vec Usize × alloc.vec.Vec U32 × Usize) : Prop :=
    EndsAtLabels input.m.code self.fi state.2.1 ∧ StartsAfter self.fi state.1 ∧
      self.fi.start.val ≤ state.2.2.2.val ∧ state.1.val.length = state.2.1.val.length ∧
      (∀ (k : Nat) (p : Usize), state.1.val[k]? = some p → p.val < state.2.2.2.val) ∧
      StartsBeforeEnds state.1 state.2.1 ∧
      state.1.val.length ≤ state.2.2.2.val ∧ state.1.val.length ≤ input.m.code.val.length
  let Goal (o : core.result.Result Unit beamc_core.CompileError × alloc.vec.Vec Usize × alloc.vec.Vec Usize ×
      alloc.vec.Vec U32) : Prop :=
    o.1 = .Ok () → EndsAtLabels input.m.code self.fi o.2.2.1 ∧ StartsAfter self.fi o.2.1 ∧
      o.2.1.val.length = o.2.2.1.val.length ∧ StartsBeforeEnds o.2.1 o.2.2.1 ∧
      o.2.1.val.length ≤ input.m.code.val.length
  have result := BeamcProofs.Opt.Escape.loop_success _ Inv Goal ?step ?finish _ _ ?initial loopRun
  · exact result rfl
  case initial =>
    refine ⟨fun k p found => by simp [empty] at found, fun k p found => by simp [emptyStarts] at found,
      le_refl _, by simp [empty, emptyStarts], fun k p found => by simp [emptyStarts] at found,
      fun k p q found => by simp [emptyStarts] at found, by simp [emptyStarts], by simp [emptyStarts]⟩
  case step =>
    rintro ⟨cur, ends1, labels1, i⟩ next ⟨held, startsHeld, low, sameLen, below, ordered, lenI, lenCode⟩ step
    change EndsAtLabels input.m.code self.fi ends1 at held
    change StartsAfter self.fi cur at startsHeld
    change self.fi.start.val ≤ i.val at low
    change cur.val.length = ends1.val.length at sameLen
    change ∀ (k : Nat) (p : Usize), cur.val[k]? = some p → p.val < i.val at below
    change StartsBeforeEnds cur ends1 at ordered
    change cur.val.length ≤ i.val at lenI
    change cur.val.length ≤ input.m.code.val.length at lenCode
    simp only [FnLift.split_blocks_loop.body] at step
    split at step
    · rename_i inside
      have insideVal : i.val < self.fi.end.val := by scalar_tac
      obtain ⟨bi, biAt, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨biInside, biEq⟩ := vidx_ok _ _ _ biAt
      have opHere : opAt input.m.code i.val = some bi.opcode := by
        simp [opAt, List.getElem?_eq_getElem biInside, biEq]
      split at step
      · rename_i isLabel
        obtain ⟨ba, baAt, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨v, vRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨lab, labRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, back⟩, backRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨number, numberRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨empty?, emptyRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨ends2, labels2⟩, pairRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨starts3, pushStart, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨ends3, pushEnd, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i', advance, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        simp only [alloc.vec.Vec.is_empty] at emptyRun
        obtain rfl := Result.ok_injective emptyRun
        have endsEq := BeamcProofs.Ssa.push_ok _ _ _ pushEnd
        have startsEq := BeamcProofs.Ssa.push_ok _ _ _ pushStart
        have nextIndex := add1_ok _ _ advance
        have startsNext : StartsAfter self.fi starts3 := by
          intro k p found
          rw [startsEq] at found
          by_cases before : k < cur.val.length
          · rw [List.getElem?_append_left before] at found
            exact startsHeld k p found
          · rw [List.getElem?_append_right (by omega)] at found
            have : k - cur.val.length = 0 := by
              have := (List.getElem?_eq_some_iff.mp found).1
              simp at this
              omega
            rw [this] at found
            obtain rfl := Option.some.inj found
            exact low
        -- every block before the new one now ends at this label
        have mid : ends2.val.length = ends1.val.length ∧ (∀ (k : Nat) (p : Usize), ends2.val[k]? = some p →
            opAt input.m.code p.val = some beam.opcodes.OP_LABEL ∧ p.val < self.fi.end.val) ∧
            ∀ (k : Nat) (q : Usize), ends2.val[k]? = some q → ends1.val[k]? = some q ∨ q.val = i.val := by
          split at pairRun
          · rename_i isEmpty
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective pairRun)
            have curEmpty : cur.val.length = 0 := by simpa [alloc.vec.Vec.length] using isEmpty
            refine ⟨rfl, fun k p found => ?_, fun k q found => .inl found⟩
            have := (List.getElem?_eq_some_iff.mp found).1
            omega
          · rename_i nonEmpty
            have curPos : cur.val.length ≠ 0 := by simpa [alloc.vec.Vec.length] using nonEmpty
            obtain ⟨last, lastRun, pairRun⟩ := (bind_eq_ok _ _ _).mp pairRun
            obtain ⟨⟨_, back1⟩, back1Run, pairRun⟩ := (bind_eq_ok _ _ _).mp pairRun
            obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ back1Run
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective pairRun)
            have lastVal : last.val = ends1.val.length - 1 := by
              have := sub1_ok _ _ lastRun
              simpa [alloc.vec.Vec.len_val, alloc.vec.Vec.length] using this
            refine ⟨by simp [alloc.vec.Vec.set_val_eq], fun k p found => ?_, fun k q found => ?_⟩
            rotate_left
            · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set] at found
              split at found
              · exact .inr (by rw [Option.some.inj found])
              · exact .inl found
            rw [alloc.vec.Vec.set_val_eq, List.getElem?_set] at found
            split at found
            · obtain rfl := Option.some.inj found
              exact ⟨by rw [opHere, isLabel], insideVal⟩
            · rename_i other
              have kIn := (List.getElem?_eq_some_iff.mp found).1
              rcases held k p found with ⟨isLast, -⟩ | labelled
              · exfalso
                apply other
                first | omega | exact ⟨by omega, by omega⟩
              · exact labelled
        obtain ⟨midLength, midLabels, midOrig⟩ := mid
        refine ⟨?_, startsNext, by simp only; omega, ?_, ?_, ?_, ?_, ?_⟩
        · intro k p found
          change ends3.val[k]? = some p at found
          rw [endsEq] at found
          by_cases before : k < ends2.val.length
          · rw [List.getElem?_append_left before] at found
            exact .inr (midLabels k p found)
          · rw [List.getElem?_append_right (by omega)] at found
            have : k - ends2.val.length = 0 := by
              have := (List.getElem?_eq_some_iff.mp found).1
              simp at this
              omega
            rw [this] at found
            obtain rfl := Option.some.inj found
            left
            refine ⟨?_, rfl⟩
            rw [endsEq]
            simp
            omega
        · change starts3.val.length = ends3.val.length
          rw [startsEq, endsEq]
          simp
          omega
        · intro k p found
          change starts3.val[k]? = some p at found
          change p.val < i'.val
          rw [startsEq] at found
          by_cases before : k < cur.val.length
          · rw [List.getElem?_append_left before] at found
            have := below k p found
            omega
          · rw [List.getElem?_append_right (by omega)] at found
            have : k - cur.val.length = 0 := by
              have := (List.getElem?_eq_some_iff.mp found).1
              simp at this
              omega
            rw [this] at found
            obtain rfl := Option.some.inj found
            omega
        · intro k p q hp hq
          rw [startsEq] at hp
          rw [endsEq] at hq
          by_cases before : k < cur.val.length
          · rw [List.getElem?_append_left before] at hp
            rw [List.getElem?_append_left (by omega)] at hq
            rcases midOrig k q hq with old | fresh
            · exact ordered k p q hp old
            · have := below k p hp
              omega
          · rw [List.getElem?_append_right (by omega)] at hp
            rw [List.getElem?_append_right (by omega)] at hq
            have k0 : k - cur.val.length = 0 := by
              have := (List.getElem?_eq_some_iff.mp hp).1
              simp at this
              omega
            have k0' : k - ends2.val.length = 0 := by omega
            rw [k0] at hp
            rw [k0'] at hq
            obtain rfl := Option.some.inj hp
            obtain rfl := Option.some.inj hq
            exact insideVal
        · change starts3.val.length ≤ i'.val
          rw [startsEq]; simp; omega
        · change starts3.val.length ≤ input.m.code.val.length
          rw [startsEq]; simp; omega
      · obtain ⟨empty?, emptyRun, step⟩ := (bind_eq_ok _ _ _).mp step
        split at step
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
        · obtain ⟨i', advance, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
          have nextIndex := add1_ok _ _ advance
          refine ⟨held, startsHeld, by simp only; omega, sameLen, fun k p found => ?_, ordered,
            by change cur.val.length ≤ i'.val; omega, lenCode⟩
          have := below k p found
          change p.val < i'.val
          omega
    · cases Result.ok_injective step
  case finish =>
    rintro ⟨cur, ends1, labels1, i⟩ out ⟨held, startsHeld, low, sameLen, -, ordered, -, lenCode⟩ step
    change EndsAtLabels input.m.code self.fi ends1 at held
    simp only [FnLift.split_blocks_loop.body] at step
    split at step
    · obtain ⟨bi, _, step⟩ := (bind_eq_ok _ _ _).mp step
      split at step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        split at step
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
          intro failed
          cases failed
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      intro _
      exact ⟨held, startsHeld, sameLen, ordered, lenCode⟩

end BeamcProofs.Sim.BeamToSsa.LiftF0Split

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
theorem block_end_jump {input : LiftInput} {block : Usize} {state out : FnLift} {stop index : Usize}
    {result : core.result.Result Unit beamc_core.CompileError} {current : U32}
    (stopAt : state.bend.val[block.val]? = some stop) (active : state.cur = some current)
    (past : stop.val ≤ index.val)
    (run : FnLift.lift_block_loop2.body input.atoms input.extra input.m input.mc input.lits block state index =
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
  have notLt : ¬ index < stop' := fun lt => by
    have : index.val < stop'.val := lt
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
      out.blocks.val.length = state.blocks.val.length ∧ out.ssa_of = state.ssa_of ∧
      ∀ j, j ≠ current.val → out.blocks.val[j]? = state.blocks.val[j]? := by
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
  refine ⟨?_, rfl, ?_, rfl, fun j other => ?_⟩
  · show rows'.val[current.val]? = _
    rw [shape, List.getElem?_set_self inside, rowEq]
  · show rows'.val.length = _
    rw [shape, List.length_set]
    rfl
  · show rows'.val[j]? = _
    rw [shape, List.getElem?_set_ne (Ne.symm other)]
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
    block_end_jump stopAt site.active (le_refl _) last rfl
  obtain ⟨rowOut, closedOut, lenOut, numsOut, -⟩ := terminate_row terminated site.active site.prefixAt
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

/-- **No placement on or past an open block end, when no instruction falls into a label.** If the
instruction before every label is `func_info`, `return` or `call_ext_only` (`F0NoFallthrough`), the
emitter closes each block before an inner label; and the last block, ending at the function end,
cannot stay open there (the emitter refuses to fall off the function). -/
theorem FramePlacement.not_at_stop {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t) {info : ssa.program.FuncInfo} {stop : Usize}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (past : stop.val ≤ site.bytecode.val)
    (ends : LiftF0Split.EndsAtLabels site.lifted.input.m.code info site.state.bend)
    (sameLen : site.state.bstart.val.length = site.state.bend.val.length)
    (ordered : LiftF0Split.StartsBeforeEnds site.state.bstart site.state.bend)
    (labels : LiftSplitLabels.AtLabels site.lifted.input.m.code site.state.bstart)
    (noFall : ∀ k, LiftF0Split.opAt site.lifted.input.m.code (k + 1) = some beam.opcodes.OP_LABEL →
      ∃ ins, site.lifted.input.m.code.val[k]? = some ins ∧
        (ins.opcode = 2#u16 ∨ ins.opcode = 19#u16 ∨ ins.opcode = 78#u16)) :
    False := by
  obtain ⟨next, blockIn, blockOut, start, finish, path, run, width, suffix, started, walked, rest, last⟩ :=
    site.emission
  obtain ⟨number, label, regs, hstack, numberAt, labelAt, startIndex, startShape, _⟩ :=
    block_start_shape started
  have open' : site.state.cur ≠ none := by rw [site.active]; exact Option.some_ne_none _
  have range := LiftHandlerEntry.open_dispatches walked open'
  have startsEq : site.state.bstart = blockIn.bstart := by
    rw [(LiftEmissionEffects.emission_frame walked).starts, startShape]
  have labelHere : site.state.bstart.val[site.block.val]? = some label := by rw [startsEq]; exact labelAt
  have labelBelow : label.val < stop.val := ordered _ _ _ labelHere stopAt
  rcases ends site.block.val stop stopAt with ⟨isLast, -⟩ | ⟨isLabel, -⟩
  · -- the last block cannot be open at the function end
    have finishEq := LiftCfgSim.EmissionSteps.at_end rest stopAt past
    subst finishEq
    obtain ⟨dest, _, _, destV, room, _⟩ := block_end_jump stopAt site.active past last rfl
    omega
  obtain ⟨ins, insAt, term⟩ := noFall (stop.val - 1) (by rw [show stop.val - 1 + 1 = stop.val by omega]; exact isLabel)
  by_cases atLabel : stop.val - 1 = label.val
  · obtain ⟨ins', at', op'⟩ := labels label (List.mem_of_getElem? labelHere)
    rw [← atLabel, insAt] at at'
    obtain rfl := Option.some.inj at'
    rw [op'] at term
    unfold beam.opcodes.OP_LABEL at term
    revert term; decide
  · have k : ∃ k : Usize, k.val = stop.val - 1 :=
      have hb : stop.val - 1 < 2 ^ UScalarTy.Usize.numBits := by have := stop.hBounds; omega
      ⟨UScalar.ofNatCore (stop.val - 1) hb, UScalar.ofNatCore_val_eq hb⟩
    obtain ⟨k, kv⟩ := k
    obtain ⟨ins', at', nonterm⟩ := range k (by rw [kv, startIndex]; omega)
      (by change k.val < site.bytecode.val; rw [kv]; omega)
    rw [kv, insAt] at at'
    obtain rfl := Option.some.inj at'
    rcases term with h | h | h <;> (rw [h] at nonterm; revert nonterm; decide)

/-- The split tables at a placement: block ends are inner labels or (last block) the function end,
there are as many starts as ends, each block starts before it ends, and every start is a label. -/
theorem FramePlacement.split_tables {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t) :
    ∃ info, LiftF0Split.EndsAtLabels site.lifted.input.m.code info site.state.bend ∧
      site.state.bstart.val.length = site.state.bend.val.length ∧
      LiftF0Split.StartsBeforeEnds site.state.bstart site.state.bend ∧
      LiftSplitLabels.AtLabels site.lifted.input.m.code site.state.bstart := by
  obtain ⟨info, prepared⟩ := site.lifted.prepared
  obtain ⟨labels, split, _, splitRun, _, _, sameStarts, sameEnds, _, _⟩ := LiftF0Split.prepared_frame prepared
  have tables := (LiftEdgeProduction.site_tables site.lifted site.emission).trans site.lifted.startTables
  have starts : site.state.bstart = site.lifted.ready.bstart := congrArg (fun x => x.2.2.1) tables
  have ends : site.state.bend = site.lifted.ready.bend := congrArg (fun x => x.2.2.2.1) tables
  obtain ⟨endsAt, -, sameLen, ordered, -⟩ := LiftF0Split.split_ends_labels
    (self := LiftFunction.initialState site.lifted.input info labels) rfl rfl splitRun
  have atLabels := LiftSplitLabels.split_labels
    (self := LiftFunction.initialState site.lifted.input info labels) rfl splitRun
  refine ⟨info, ?_, ?_, ?_, ?_⟩
  · rw [ends, sameEnds]; exact endsAt
  · rw [starts, ends, sameStarts, sameEnds]; exact sameLen
  · rw [starts, ends, sameStarts, sameEnds]; exact ordered
  · rw [starts, sameStarts]; exact atLabels

/-- Under `F0NoFallthrough`'s module form, a placement stands strictly inside its block. -/
theorem FramePlacement.before_stop {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t) {stop : Usize}
    (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (noFall : ∀ k, LiftF0Split.opAt site.lifted.input.m.code (k + 1) = some beam.opcodes.OP_LABEL →
      ∃ ins, site.lifted.input.m.code.val[k]? = some ins ∧
        (ins.opcode = 2#u16 ∨ ins.opcode = 19#u16 ∨ ins.opcode = 78#u16)) :
    site.bytecode < stop := by
  show site.bytecode.val < stop.val
  by_contra notBelow
  obtain ⟨info, ends, sameLen, ordered, labels⟩ := site.split_tables
  exact site.not_at_stop stopAt (by omega) ends sameLen ordered labels noFall

/-- **Named input `EDGE-ARGS-DEFINED` (C3 ruling 12-12; real fix G4-bsmatch: `RegistersAgree`
"mapped ⇒ defined on the source side").** At a placement, every value the lifter maps a register to
reads in the target frame. -/
def EdgeArgsDefined : Prop :=
  ∀ (core : ssa.SsaProgram) [ProgOf core] {s t : Frame} (site : FramePlacement core s t) (r : Nat)
    (id : ssa.ValId), site.state.regs.val[r]? = some (some id) →
    ((CoreToFullSsa.operand site.entry.params.val id).read t.regs).isSome

end BeamcProofs.Sim.BeamToSsa.LiftMixed
