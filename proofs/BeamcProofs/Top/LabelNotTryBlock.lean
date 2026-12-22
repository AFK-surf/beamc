import BeamcProofs.Sim.BeamToSsa.LiftExcRows
import BeamcProofs.Top.ExcEdgeLanding
import BeamcProofs.Top.NarrowLiterals
import BeamcProofs.Top.DecodeProj

/-! # A label that opens no `try` landing names a block without `GetException` (`LABEL-NOT-TRY`)

`NarrowLiterals.LabelNotTry` / `TryCaseAtLanding` are what `check_narrow`'s `module_labels_not_try` checks
of the bytecode. `label_not_try` is the fact the sites take about the compiled block
(`LiftHopGeneric.LabelNotTry`):

* `split_blocks` starts a block at every label, so a label's block has no other label inside
  (`split_inside`);
* a `try_case` in that block follows a label with only source markers between (`TryCaseAtLanding`), so it
  follows this one, which then opens a `try` landing;
* without a `try_case` the block's row gets no `GetException` (`LiftExcRows`), and no later block writes it.
-/

namespace BeamcProofs.Top.LabelNotTryBlock

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric

set_option maxHeartbeats 2000000

/-! ## The blocks of the split -/

/-- No label strictly between two code positions. -/
def NoLabel (code : alloc.vec.Vec beam.BeamInstr) (low high : Nat) : Prop :=
  ∀ (q : Nat) ins, low < q → q < high → code.val[q]? = some ins → ins.opcode ≠ beam.opcodes.OP_LABEL

/-- Every label starts a block: none lies between two block starts, nor after the last one. -/
theorem split_starts {self after : FnLift} {input : LiftInput} (empty : self.bstart.val = [])
    (run : FnLift.split_blocks self input = ok (.Ok (), after)) :
    (∀ (k : Nat) (p e : Usize), after.bstart.val[k]? = some p → after.bstart.val[k + 1]? = some e →
      NoLabel input.m.code p.val e.val) ∧
    ∀ p : Usize, after.bstart.val[after.bstart.val.length - 1]? = some p →
      NoLabel input.m.code p.val self.fi.end.val := by
  unfold FnLift.split_blocks at run
  obtain ⟨⟨status, starts, ends, marks⟩, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨statusOk, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  subst statusOk
  unfold FnLift.split_blocks_loop at loopRun
  let Inv (state : alloc.vec.Vec Usize × alloc.vec.Vec Usize × alloc.vec.Vec U32 × Usize) : Prop :=
    (∀ (k : Nat) (p e : Usize), state.1.val[k]? = some p → state.1.val[k + 1]? = some e →
      NoLabel input.m.code p.val e.val) ∧
    ∀ p : Usize, state.1.val[state.1.val.length - 1]? = some p → NoLabel input.m.code p.val state.2.2.2.val
  let Goal (o : core.result.Result Unit beamc_core.CompileError × alloc.vec.Vec Usize × alloc.vec.Vec Usize ×
      alloc.vec.Vec U32) : Prop :=
    o.1 = .Ok () → (∀ (k : Nat) (p e : Usize), o.2.1.val[k]? = some p → o.2.1.val[k + 1]? = some e →
      NoLabel input.m.code p.val e.val) ∧
    ∀ p : Usize, o.2.1.val[o.2.1.val.length - 1]? = some p → NoLabel input.m.code p.val self.fi.end.val
  have result := BeamcProofs.Opt.Escape.loop_success _ Inv Goal ?step ?finish _ _ ?initial loopRun
  · exact result rfl
  case initial =>
    exact ⟨fun k p e found => by simp [empty] at found, fun p found => by simp [empty] at found⟩
  case step =>
    rintro ⟨cur, ends1, labels1, i⟩ next ⟨pairs, last⟩ step
    dsimp only at pairs last
    simp only [FnLift.split_blocks_loop.body] at step
    split at step
    · obtain ⟨bi, biAt, step⟩ := (bind_eq_ok _ _ _).mp step
      split at step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨starts', push, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i', advance, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        have startsEq := BeamcProofs.Ssa.push_ok _ _ _ push
        have i'Val := BeamcProofs.Ssa.add1_ok _ _ advance
        refine ⟨fun k p e pAt eAt => ?_, fun p pAt => ?_⟩
        · dsimp only at pAt eAt
          rw [startsEq] at pAt eAt
          have eIn := (List.getElem?_eq_some_iff.mp eAt).1
          rw [List.length_append, List.length_singleton] at eIn
          rw [List.getElem?_append_left (by omega)] at pAt
          by_cases inner : k + 1 < cur.val.length
          · rw [List.getElem?_append_left inner] at eAt
            exact pairs k p e pAt eAt
          · rw [List.getElem?_append_right (by omega), show k + 1 - cur.val.length = 0 by omega] at eAt
            obtain rfl := Option.some.inj eAt
            exact last p (by rw [show cur.val.length - 1 = k by omega]; exact pAt)
        · dsimp only at pAt ⊢
          rw [startsEq, List.length_append, List.length_singleton, Nat.add_sub_cancel,
            List.getElem?_append_right (le_refl _), Nat.sub_self] at pAt
          obtain rfl := Option.some.inj pAt
          intro q ins low high
          omega
      · rename_i notLabel
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        split at step
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
        · obtain ⟨i', advance, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
          have i'Val := BeamcProofs.Ssa.add1_ok _ _ advance
          refine ⟨pairs, fun p pAt => ?_⟩
          intro q ins low high found
          dsimp only at high
          by_cases before : q < i.val
          · exact last p pAt q ins low before found
          · obtain rfl : q = i.val := by omega
            obtain ⟨inside, equal⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ biAt
            rw [List.getElem?_eq_getElem inside, ← equal] at found
            obtain rfl := Option.some.inj found
            exact notLabel
    · cases Result.ok_injective step
  case finish =>
    rintro ⟨cur, ends1, labels1, i⟩ out ⟨pairs, last⟩ step
    dsimp only at pairs last
    simp only [FnLift.split_blocks_loop.body] at step
    split at step
    · obtain ⟨bi, _, step⟩ := (bind_eq_ok _ _ _).mp step
      split at step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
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
    · rename_i past
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      intro _
      have ended : ¬ i.val < self.fi.end.val := past
      exact ⟨pairs, fun p pAt q ins low high found => last p pAt q ins low (by omega) found⟩

/-- **A block has no label after its first instruction.** -/
theorem split_inside {self after : FnLift} {input : LiftInput} (emptyStarts : self.bstart.val = [])
    (emptyEnds : self.bend.val = []) (run : FnLift.split_blocks self input = ok (.Ok (), after))
    {k : Nat} {p stop : Usize} (startAt : after.bstart.val[k]? = some p)
    (stopAt : after.bend.val[k]? = some stop) : NoLabel input.m.code p.val stop.val := by
  obtain ⟨pairs, last⟩ := split_starts emptyStarts run
  have contig := LiftF0Split.split_contiguous emptyEnds emptyStarts run
  have spans := LiftF0Split.split_spans emptyEnds emptyStarts run
  have inside := (List.getElem?_eq_some_iff.mp startAt).1
  by_cases inner : k + 1 < after.bstart.val.length
  · obtain ⟨e, eAt⟩ : ∃ e, after.bstart.val[k + 1]? = some e := ⟨_, List.getElem?_eq_getElem inner⟩
    have same := contig k e eAt
    rw [stopAt] at same
    obtain rfl := Option.some.inj same
    exact pairs k p stop startAt eAt
  · have isLast : k = after.bstart.val.length - 1 := by omega
    have ended := spans.2.2 (by rw [← spans.1]; omega) stop (by rw [← spans.1, ← isLast]; exact stopAt)
    rw [ended]
    exact last p (by rw [← isLast]; exact startAt)

/-! ## The block's row -/

/-- The dispatches of a block without `try_case` add no `GetException`. -/
theorem steps_rows {input : LiftInput} {block : Usize} {start finish : FnLift × Usize}
    (steps : LiftCfgSim.EmissionSteps input block start finish) {stop : Usize}
    (stopAt : start.1.bend.val[block.val]? = some stop)
    (other : ∀ (q : Nat) ins, start.2.val ≤ q → q < stop.val → input.m.code.val[q]? = some ins →
      ins.opcode.val ≠ 106) :
    LiftExcRows.effectTable finish.1 = LiftExcRows.effectTable start.1 ∧ start.2.val ≤ finish.2.val := by
  induction steps with
  | refl => exact ⟨rfl, le_refl _⟩
  | @next before after skip path loopStep dispatch width ih =>
    obtain ⟨kept, later⟩ := ih
    have bends : before.1.bend = start.1.bend :=
      congrArg (fun x => x.2.1) (LiftBoundsFields.emission_bounds path)
    -- the loop dispatched, so the position is before the block's end
    have inside : before.2.val < stop.val := by
      have step := loopStep
      unfold LiftCfgSim.blockBody FnLift.lift_block_loop2.body at step
      obtain ⟨limit, limitRead, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, limitEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ limitRead
      have limitIs : limit = stop := by
        have := (List.getElem?_eq_some_iff.mp (bends ▸ stopAt)).2
        rw [limitEq]; exact this
      split at step
      · rename_i within
        rw [← limitIs]; exact within
      · exfalso
        cases current : before.1.cur with
        | none => simp [current, core.option.Option.is_some] at step
        | some c =>
          simp only [current, core.option.Option.is_some] at step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          split at step
          · simp [bind_eq_ok] at step
          · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
            split at step
            · simp [bind_eq_ok] at step
            · obtain ⟨resolution, _, step⟩ := (bind_eq_ok _ _ _).mp step
              cases resolution <;>
                simp [Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch, bind_eq_ok] at step
    exact ⟨(LiftExcRows.lift_instr_rows (fun ins found => other _ ins later inside found) dispatch).trans kept,
      by omega⟩

/-- A decoded `label` has one operand, its number. -/
theorem decoded_label_args {core : ssa.SsaProgram} (real : RealLift core) {m : beam.BeamModule}
    (member : m ∈ real.beam.modules.val) {ins : beam.BeamInstr} (inCode : ins ∈ m.code.val)
    (op : ins.opcode = beam.opcodes.OP_LABEL) : ∃ w : U64, ins.args.val = [.Unsigned w] := by
  obtain ⟨bytes, decoded, decodes, rfl⟩ := real.decoded m member
  obtain ⟨dv, _, checked⟩ := Frontend.decode_module_operands decodes
  obtain ⟨oi, info, len, kinds⟩ := Frontend.check_instr_operands_facts (checked ins inCode)
  have kinds' : Loader.Kinds decoded ins oi.spec := by
    intro j hj
    obtain ⟨ha, k⟩ := kinds j hj
    exact ⟨by simpa using ha, by simpa using k⟩
  cases Loader.entry_of info (X := 1#u32) (by rw [op]; with_unfolding_all rfl) Frontend.opInfo_1
  obtain ⟨a0, h⟩ := Loader.len1 (by simpa using len)
  obtain ⟨w, rfl⟩ := Frontend.kind_unsigned (Loader.kindAt Frontend.spec_U kinds' 0 (by simp) _ rfl a0 (by simp [h]))
  exact ⟨w, h⟩

private theorem cast_usize_small {w : U64} (h : w.val < 2 ^ 32) : (UScalar.cast .Usize w).val = w.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  rcases System.Platform.numBits_eq with bits | bits <;>
    simp only [UScalarTy.Usize_numBits_eq, bits] <;> omega

/-- **The row of a label's block has no `GetException`**, when the label opens no `try` landing. -/
theorem label_row_plain {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
    (atLanding : NarrowLiterals.TryCaseAtLanding real.beam) {s t : Frame} (site : FramePlacement core s t)
    {destLabel : U32} (closed : ¬ NarrowLiterals.TryLanding site.lifted.input.m destLabel.val) {dest : Usize}
    {id : U32} (named : LiftHandlerAnalysis.LabelBlock site.state destLabel dest)
    (numbered : site.state.ssa_of.val[dest.val]? = some id) (present : id ≠ BeamcCore.Lift.ssa.program.NONE)
    {row : ssa.SsaBlock} (rowAt : site.lifted.emitted.blocks.val[id.val]? = some row) :
    row.instrs.val.filter LiftExcRows.isExc = [] := by
  have member := placement_module_mem setting site
  have width := site.bstart_width (codeFits _ member)
  obtain ⟨p, labIns, ba, v, startAt, code, op, arg, uv, cast⟩ := site.label_start named width
  -- the label's number
  obtain ⟨w, labArgs⟩ := decoded_label_args real member (List.mem_of_getElem? code) op
  have number : w.val = destLabel.val := by
    obtain ⟨bytes, d, decodedRun, hd⟩ := real.decoded _ member
    obtain ⟨dv, labelsOk, _⟩ := Frontend.decode_module_operands decodedRun
    obtain ⟨bounded, _⟩ := Frontend.check_labels_defs labelsOk
    have codeEq : site.lifted.input.m.code = d.code := by rw [hd]; rfl
    obtain ⟨w', argW, small⟩ := bounded _ _ (by rw [← codeEq]; exact code) op
    rw [labArgs] at argW arg
    simp only [List.getElem?_cons_zero, Option.some.injEq, beam.BeamArg.Unsigned.injEq] at argW arg
    subst argW arg
    have vw : v = w := by
      simp only [BeamcCore.Lift.ssa.lift.uval] at uv
      exact (Result.ok_injective uv).symm
    subst vw
    rw [← cast]
    exact (cast_usize_small (by have := d.label_count.hBounds; scalar_tac)).symm
  -- the block's span
  obtain ⟨info, prepared⟩ := site.lifted.prepared
  obtain ⟨labelsV, split, _, splitRun, _, _, sameStarts, sameEnds, _, sameFi, _⟩ :=
    LiftF0Split.prepared_frame prepared
  have tables := (LiftEdgeProduction.site_tables site.lifted site.emission).trans site.lifted.startTables
  have starts : site.state.bstart = site.lifted.ready.bstart := congrArg (fun x => x.2.2.1) tables
  have spans := LiftF0Split.split_spans
    (self := LiftFunction.initialState site.lifted.input info labelsV) rfl rfl splitRun
  have startSplit : split.bstart.val[dest.val]? = some p := by rw [← sameStarts, ← starts]; exact startAt
  have bInside := (List.getElem?_eq_some_iff.mp startSplit).1
  obtain ⟨stop, stopSplit⟩ : ∃ stop, split.bend.val[dest.val]? = some stop :=
    ⟨_, List.getElem?_eq_getElem (by rw [← spans.1]; exact bInside)⟩
  have noLabel := split_inside (self := LiftFunction.initialState site.lifted.input info labelsV) rfl rfl splitRun
    startSplit stopSplit
  -- a `try_case` in the block would follow this label
  have other : ∀ (q : Nat) ins, p.val + 1 ≤ q → q < stop.val → site.lifted.input.m.code.val[q]? = some ins →
      ins.opcode.val ≠ 106 := by
    intro q ins low high found is106
    have opTry : ins.opcode = beam.opcodes.OP_TRY_CASE :=
      UScalar.eq_of_val_eq (by rw [is106]; with_unfolding_all rfl)
    obtain ⟨k, lab, kq, labAt, labOp, markers⟩ := atLanding _ member q ins found opTry
    have pIn := (List.getElem?_eq_some_iff.mp code).1
    have notMarker : ¬ NarrowLiterals.SourceMarker beam.opcodes.OP_LABEL := by with_unfolding_all decide
    rcases Nat.lt_trichotomy k p.val with before | same | after
    · apply notMarker
      have marker := markers p.val pIn before (by omega)
      rw [(List.getElem?_eq_some_iff.mp code).2, op] at marker
      exact marker
    · subst same
      obtain rfl := Option.some.inj (code.symm.trans labAt)
      exact closed ⟨p.val, q, labIns, ins, w, code, op, labArgs, number, kq, markers, found, opTry⟩
    · exact noLabel k lab after (by omega) labAt labOp
  -- the block's emission, from its start
  obtain ⟨destination, destRow⟩ := site.numbered_row numbered present
  have room : dest.val < site.state.bstart.val.length := (List.getElem?_eq_some_iff.mp startAt).1
  obtain ⟨destState, label, index, before, destEmission, indexEq, labelAt, startsEq, numberedD, fresh, empty,
    _, _⟩ := site.next_block_start room numbered present destRow
  have labelEq : label = p := by
    rw [startsEq] at labelAt
    exact Option.some.inj (labelAt.symm.trans startAt)
  subst labelEq
  have stopState : destState.bend.val[dest.val]? = some stop := by
    have dt := (LiftEdgeProduction.site_tables site.lifted destEmission).trans site.lifted.startTables
    have e : destState.bend = site.lifted.ready.bend := congrArg (fun x => x.2.2.2.1) dt
    rw [e, sameEnds]; exact stopSplit
  have frame := site.lifted.emitsIn_frame destEmission
  have fits := site.lifted.rows
  have none32 : ssa.verify.NONE.val < 2 ^ 32 := by with_unfolding_all decide
  obtain ⟨next, blockIn, blockOut, start, finish, path, run, nextEq, suffix, started, walked, remaining, last⟩ :=
    destEmission
  obtain ⟨kept, _⟩ := steps_rows remaining stopState
    (fun q ins low high found => other q ins (by dsimp only at low; omega) high found)
  obtain ⟨finished, closedCur⟩ := LiftExcRows.block_finish_rows last
  have startEmpty : LiftExcRows.effectTable destState id.val = [] := by
    unfold LiftExcRows.effectTable LiftExcRows.excRows
    rw [fresh]
    simp [empty]
  have outEmpty : LiftExcRows.effectTable blockOut id.val = [] := by
    rw [finished, kept]; exact startEmpty
  -- no later block writes the row
  have grown := (LiftEmissionGrowth.emission_steps_grow remaining).trans (LiftEmissionGrowth.block_finish_grows last)
  have outInside : id.val < blockOut.blocks.val.length := by
    have := grown.rows.length_le
    have := (List.getElem?_eq_some_iff.mp fresh).1
    dsimp only at *
    omega
  have outNumbers : blockOut.ssa_of = site.lifted.start.ssa_of := grown.numbers.trans frame.2.1
  have scheduled := (LiftEmissionGrowth.function_steps_grow site.lifted.schedule).2.2.length_le
  dsimp only at scheduled
  obtain ⟨_, distinct⟩ := site.lifted.startNumbers (by omega)
  have own : site.lifted.start.ssa_of.val[dest.val]? = some id := by rw [← frame.2.1]; exact numberedD
  have final := (LiftClosedRows.function_steps_freeze suffix (c := id) (by dsimp only; rw [closedCur]; exact nofun)
    outInside (by
      intro b id' later found named' same
      subst same
      dsimp only at later found
      rw [outNumbers] at found
      have hb := (List.getElem?_eq_some_iff.mp found).1
      have hd := (List.getElem?_eq_some_iff.mp own).1
      have := distinct b hb dest.val hd (found.trans own.symm) (by
        rw [found]
        intro equal
        exact named' (Option.some.inj equal))
      omega) (by dsimp only; omega)).2
  dsimp only at final
  rw [rowAt] at final
  unfold LiftExcRows.effectTable LiftExcRows.excRows at outEmpty
  rw [← final] at outEmpty
  simpa using outEmpty

/-- **`LABEL-NOT-TRY` at a placement**, from the bytecode: a label that opens no `try` landing names a
block whose compacted row does not start with `GetException`. -/
theorem label_not_try {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
    (atLanding : NarrowLiterals.TryCaseAtLanding real.beam) {s t : Frame} (site : FramePlacement core s t)
    {destLabel : U32} (closed : ¬ NarrowLiterals.TryLanding site.lifted.input.m destLabel.val) :
    LiftHopGeneric.LabelNotTry site destLabel := by
  intro dest id dense final named numbered present reached rank finalAt d a rest starts
  obtain ⟨row, rowAt⟩ := site.numbered_row numbered present
  have plain := label_row_plain setting codeFits atLanding site closed named numbered present rowAt
  obtain ⟨ids, dense', moved, final', header, _, rank', finalAt', instrs, _, _, movedLen, same, _⟩ :=
    site.compacted_row rowAt reached
  have denseEq : dense' = dense := UScalar.eq_of_val_eq (by rw [rank', rank])
  subst denseEq
  obtain rfl := Option.some.inj (finalAt'.symm.trans finalAt)
  -- the instruction is in the compacted row, hence in the remapped one
  have inFinal : ssa.SsaInstr.Prim d .GetException a none ∈ final'.instrs.val := by
    have : ssa.SsaInstr.Prim d .GetException a none ∈ LiftSsaExt.afterReductionHeader final'.instrs.val := by
      rw [starts]; exact List.mem_cons_self
    exact (List.dropWhile_sublist _).subset this
  have inMoved : ssa.SsaInstr.Prim d .GetException a none ∈ moved.instrs.val := by
    rw [instrs] at inFinal
    unfold LiftCompaction.headerInstructions at inFinal
    split at inFinal
    · split at inFinal
      · rename_i whole
        rw [whole]; exact inFinal
      · rcases List.mem_cons.mp inFinal with bad | good
        · cases bad
        · exact good
    · exact inFinal
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp inMoved
  have iIn := (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨updated, updatedAt, remapped⟩ := same i _ (List.getElem?_eq_getElem (by omega))
  obtain rfl := Option.some.inj (at_.symm.trans updatedAt)
  have source : row.instrs.val[i]'(by omega) = .Prim d .GetException a none := by
    rcases remapped.1 with ⟨_, equal⟩ | ⟨_, _, _, edge, _⟩
    · exact equal.symm
    · have plainEdge : ssa.verify.instr_edge (.Prim d .GetException a none) = ok none := rfl
      rw [plainEdge] at edge
      cases Result.ok_injective edge
  have inRow : ssa.SsaInstr.Prim d .GetException a none ∈ row.instrs.val.filter LiftExcRows.isExc := by
    rw [List.mem_filter]
    exact ⟨source ▸ List.getElem_mem _, rfl⟩
  rw [plain] at inRow
  cases inRow

/-! ## The program's condition -/

/-- What `module_labels_not_try` (`check_narrow`) checks: no instruction but `try` and `jump` names a `try`
landing, and every `try_case` is at one. It looks at the operands of every instruction, whatever its opcode. -/
structure TryLabels (prog : BeamcCore.Lift.beam.BeamProgram) : Prop where
  landings : NarrowLiterals.TryCaseAtLanding prog
  labels : NarrowLiterals.LabelNotTry prog

theorem tryLabels_of_narrow {prog : BeamcCore.Lift.beam.BeamProgram} {core : ssa.SsaProgram}
    (narrow : BeamcCore.Lift.ssa.program.check_narrow prog core true = ok (.Ok ())) : TryLabels prog :=
  ⟨NarrowLiterals.tryCaseAtLanding_of_narrow narrow, NarrowLiterals.labelNotTry_of_narrow narrow⟩

/-- **The failure label of a placed instruction is not a `try` landing.** -/
theorem site_label_not_try {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
    (tries : TryLabels real.beam) {s t : Frame} (site : FramePlacement core s t) {ins : beam.BeamInstr}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (notTry : ins.opcode.val ≠ 104)
    (notJump : ins.opcode.val ≠ 61) {label : U32} (named : .Label label ∈ ins.args.val) :
    LiftHopGeneric.LabelNotTry site label :=
  label_not_try setting codeFits tries.landings site
    (tries.labels _ (placement_module_mem setting site) ins (List.mem_of_getElem? found)
      (fun same => notTry (by rw [same]; with_unfolding_all rfl))
      (fun same => notJump (by rw [same]; with_unfolding_all rfl)) label (.inl named))

end BeamcProofs.Top.LabelNotTryBlock
