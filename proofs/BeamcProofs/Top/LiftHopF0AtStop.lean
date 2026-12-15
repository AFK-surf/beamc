import BeamcProofs.Top.LiftHopF0Fallthrough
import BeamcProofs.Top.LiftHopF0JumpPlaced

/-! **Placements at the block end, without `F0NoFallthrough` (P2, widening batch 0).**

A placement never stands past its block end: while the block is open every dispatch consumes one
instruction (`LiftSkipFields.skip_closes`), and the emitter dispatches only below the end
(`FramePlacement.le_stop`). A placement on the block end stands on the label that starts the next
block (`FramePlacement.at_stop_label`): an inner block ends at a label, and the last block cannot
stay open at the function end. So a placement on any instruction other than `label` stands strictly
inside its block (`FramePlacement.before_stop_of_not_label`), whatever falls into the next label:
this replaces `F0NoFallthrough` for every family but `label`, which alone may stand on the block end
(the fall-through jump). -/

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt Spec FullMachine
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

private theorem body_open {input : LiftInput} {block : Usize} {before after : FnLift × Usize}
    (run : LiftCfgSim.blockBody input block before = ok (cont after)) : before.1.cur ≠ none := by
  rcases before with ⟨state, index⟩
  intro closed
  change state.cur = none at closed
  unfold LiftCfgSim.blockBody FnLift.lift_block_loop2.body at run
  obtain ⟨stop, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  split at run <;> simp [closed, core.option.Option.is_some] at run

/-- **While the block is open, the emission walk stays at or below the block end.** Each dispatch of
an open block consumes exactly one instruction (`skip_closes`), and the emitter dispatches only below
the end (`at_end`). -/
theorem LiftCfgSim.EmissionSteps.le_stop {input : LiftInput} {block : Usize}
    {start finish : FnLift × Usize} (steps : LiftCfgSim.EmissionSteps input block start finish)
    {stop : Usize} (stopAt : start.1.bend.val[block.val]? = some stop)
    (startLe : start.2.val ≤ stop.val) (open' : finish.1.cur ≠ none) : finish.2.val ≤ stop.val := by
  induction steps with
  | refl => exact startLe
  | @next before after skip prior body dispatch width ih =>
    have zero : skip.val = 0 := (LiftSkipFields.skip_closes dispatch).resolve_right open'
    have endsEq : before.1.bend = start.1.bend := by
      have bounds := LiftBoundsFields.emission_bounds prior
      change (before.1.bstart, before.1.bend, before.1.label_block, before.1.lit_base) =
        (start.1.bstart, start.1.bend, start.1.label_block, start.1.lit_base) at bounds
      exact congrArg (fun x => x.2.1) bounds
    have stopBefore : before.1.bend.val[block.val]? = some stop := by rw [endsEq]; exact stopAt
    have below := ih (body_open body)
    have lt : before.2.val < stop.val := by
      by_contra notLt
      rcases before with ⟨bs, bi⟩
      have single : LiftCfgSim.EmissionSteps input block (bs, bi) after := .next .refl body dispatch width
      have same := LiftCfgSim.EmissionSteps.at_end single stopBefore (by
        show stop.val ≤ bi.val
        simp only at notLt
        omega)
      rw [same] at width
      simp only at width
      omega
    omega

/-- **A placement never stands past its block end.** -/
theorem FramePlacement.le_stop {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t) {stop : Usize}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) : site.bytecode.val ≤ stop.val := by
  obtain ⟨next, blockIn, blockOut, start, finish, path, run, width, suffix, started, walked, rest, last⟩ :=
    site.emission
  obtain ⟨number, label, regs, hstack, numberAt, labelAt, startIndex, startShape, _⟩ :=
    block_start_shape started
  have open' : site.state.cur ≠ none := by rw [site.active]; exact Option.some_ne_none _
  have startsEq : site.state.bstart = blockIn.bstart := by
    rw [(LiftEmissionEffects.emission_frame walked).starts, startShape]
  have labelHere : site.state.bstart.val[site.block.val]? = some label := by
    rw [startsEq]; exact labelAt
  obtain ⟨info, ends, sameLen, ordered, labels⟩ := site.split_tables
  have labelBelow : label.val < stop.val := ordered _ _ _ labelHere stopAt
  have endsEq : start.1.bend = site.state.bend := by
    have bounds := LiftBoundsFields.emission_bounds walked
    change (site.state.bstart, site.state.bend, site.state.label_block, site.state.lit_base) =
      (start.1.bstart, start.1.bend, start.1.label_block, start.1.lit_base) at bounds
    exact (congrArg (fun x => x.2.1) bounds).symm
  exact LiftCfgSim.EmissionSteps.le_stop walked (by rw [endsEq]; exact stopAt)
    (by rw [startIndex]; omega) open'

/-- **A placement on its block end stands on a label** (the next block's): an inner block ends at a
label, and the last block cannot stay open at the function end. -/
theorem FramePlacement.at_stop_label {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t) {stop : Usize}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (atEnd : site.bytecode.val = stop.val) :
    LiftF0Split.opAt site.lifted.input.m.code stop.val = some beam.opcodes.OP_LABEL := by
  obtain ⟨info, ends, sameLen, ordered, labels⟩ := site.split_tables
  rcases ends site.block.val stop stopAt with ⟨isLast, -⟩ | ⟨isLabel, -⟩
  · exfalso
    have past : stop.val ≤ site.bytecode.val := by omega
    obtain ⟨next, blockIn, blockOut, start, finish, path, run, width, suffix, started, walked, rest, last⟩ :=
      site.emission
    have finishEq := LiftCfgSim.EmissionSteps.at_end rest stopAt past
    subst finishEq
    obtain ⟨dest, _, _, destV, room, _⟩ := block_end_jump stopAt site.active past last rfl
    omega
  · exact isLabel

/-- **Placement inside, from the instruction alone.** A placement on an instruction other than
`label` stands strictly inside its block (no `F0NoFallthrough`). -/
theorem FramePlacement.before_stop_of_not_label {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t) {stop : Usize}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) {ins : beam.BeamInstr}
    (code : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (notLabel : ins.opcode ≠ beam.opcodes.OP_LABEL) : site.bytecode < stop := by
  show site.bytecode.val < stop.val
  have le := site.le_stop stopAt
  by_contra notLt
  have atEnd : site.bytecode.val = stop.val := by omega
  have lab := site.at_stop_label stopAt atEnd
  unfold LiftF0Split.opAt at lab
  rw [← atEnd, code] at lab
  exact notLabel (Option.some.inj lab)

end BeamcProofs.Sim.BeamToSsa.LiftMixed

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa

/-- **Named input `FALLTHROUGH-SITE-F0` (P2, batch 0; a switch prerequisite).** Not consumed by the
narrow closure, which keeps `F0NoFallthrough` from `check_narrow`: this file is for the PR that drops
`falls_through` from `check_narrow`, which must close this input (and its sub-rows) in the same PR. A placement on
the block end (the label that starts the next block, `at_stop_label`), the source fetching
`jump (pc + 1)`, is a continuing site: the target stands on the fall-through `Jump` the emitter
closes the block with (`FramePlacement.stop_edge` / `stop_fetch`) and lands on the next block's label
(`LiftEdgeLandings.fallthrough_label_production`). `F0CodeFits real` bounds the block table width
(`entryLift_width`): the lifter's `split_blocks` casts block numbers to `u32` unchecked. -/
def FallthroughSiteF0 : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : State World)
    (ins : beamc_core.beam.BeamInstr) (stop : Usize),
    Setting runtime core real lifted folded → F0Only real → F0CodeFits real →
    (site : LiftMixed.FramePlacement core s.frame t.frame) →
    site.lifted.input.m.code.val[site.bytecode.val]? = some ins → ins.opcode.val = 1 →
    site.state.bend.val[site.block.val]? = some stop → site.bytecode.val = stop.val →
    folded.fetch s.frame.point = some (.reference (.jump (s.frame.point.pc + 1))) →
    LiftMixed.StatesAgree core lifted s t →
    ∃ width, LiftMixed.ContinuingSite runtime folded lifted core s t width

/-- `JumpPlacedF0` without `F0NoFallthrough`. -/
def JumpPlacedF0NF : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : State World)
    (ins : beamc_core.beam.BeamInstr),
    Setting runtime core real lifted folded → F0Only real → F0CodeFits real →
    (site : LiftMixed.FramePlacement core s.frame t.frame) →
    site.lifted.input.m.code.val[site.bytecode.val]? = some ins →
    ins.opcode.val ∈ [1, 3, 153] →
    folded.fetch s.frame.point = some (.reference (.jump (s.frame.point.pc + 1))) →
    LiftMixed.StatesAgree core lifted s t →
    ∃ width, LiftMixed.ContinuingSite runtime folded lifted core s t width

/-- **`JUMP-PLACED-F0` without `F0NoFallthrough`.** `int_code_end` and `line` are not labels, so they
stand inside their block (`before_stop_of_not_label`); a `label` inside its block is
`LocalStepSite.label`, on the block end it is the fall-through site. -/
theorem jumpPlacedF0NF_of (line : LinePlacedF0) (fall : FallthroughSiteF0) : JumpPlacedF0NF := by
  intro World runtime core _ real lifted folded s t ins setting allowed codeFits site code op fetched agree
  obtain ⟨stop, stopAt⟩ := site.stop_exists
  have member := placement_module_mem setting site
  have codeF0 : ∀ ins ∈ site.lifted.input.m.code.val, LiftF0Rows.F0Instr ins := allowed _ member
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at op
  rcases op with isLabel | isEnd | isLine
  · have opcode : ins.opcode = 1#u16 := UScalar.eq_of_val_eq (by rw [isLabel]; rfl)
    by_cases within : site.bytecode < stop
    · obtain ⟨i, modAt, ctxRun⟩ := site.contextOrigin _ setting.prog
      have offsets := moduleContext_offsets ctxRun
      have inside : site.bytecode.val < site.lifted.input.m.code.val.length :=
        (List.getElem?_eq_some_iff.mp code).1
      have pcEq : s.frame.point.pc = site.bytecode.val := by
        have pc := site.sourcePc
        rw [offsets, f0_offsets codeF0 (by omega)] at pc
        exact (Option.some.inj pc).symm
      have next : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1) := by
        rw [offsets, f0_offsets codeF0 (by omega), pcEq]
      exact ⟨none, .placed site (.label code opcode fetched stopAt within next)⟩
    · have le := site.le_stop stopAt
      have atEnd : site.bytecode.val = stop.val := by
        have : ¬ site.bytecode.val < stop.val := within
        omega
      exact fall runtime core real lifted folded s t ins stop setting allowed codeFits site code isLabel stopAt atEnd
        fetched agree
  · have notLabel : ins.opcode ≠ beamc_core.beam.opcodes.OP_LABEL := by
      intro h; rw [h] at isEnd; revert isEnd; with_unfolding_all decide
    have within := site.before_stop_of_not_label stopAt code notLabel
    exfalso
    obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
    exact LiftF0Rows.int_code_end_fails code (UScalar.eq_of_val_eq (by rw [isEnd]; rfl)) dispatch
  · have notLabel : ins.opcode ≠ beamc_core.beam.opcodes.OP_LABEL := by
      intro h; rw [h] at isLine; revert isLine; with_unfolding_all decide
    have within := site.before_stop_of_not_label stopAt code notLabel
    exact line runtime core real lifted folded s t ins stop setting allowed site code isLine stopAt within
      fetched agree

end BeamcProofs.Top.LiftHopGeneric
