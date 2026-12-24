import BeamcProofs.Top.LiftB0Arms

/-! Type tests at a frame placement (M1 tests/branches package, lift side): every unary type test
and the tuple-arity test (`liftUnaryGuard`: opcodes 45–58, 77, 114, 129, 156, 186) is a
`LocalStepSite.guardToLabel`, both arms closed (`LiftB0Arms.guard_arms`).

* `unary_edges`: the effect of a unary guard lists its fail label;
* `read_test_site`: the site of any test of one operand, over the linked test primitive `P` and its answer;
* `unary_guard_site`: the same for a unary guard;
* the families: `type_guard_site` (the decoded guards `is_atom`, `is_nil`, `is_nonempty_list`,
  `is_tuple`, `test_arity`, `LiftGuard.SourceGuard`), `type_test_site` (the reference `typeTest`
  instructions `is_integer`, `is_list`, `is_binary`, …, linked as the raw-Boolean `test`),
  `float_test_site` (`is_float`, linked as a reference primitive) and
  `is_map_site` (`is_map`, source `hasMapFields`). No `F0Only`, no opcode allowlist. -/

namespace BeamcProofs.Top.LiftB0TypeTests

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt Spec FullMachine
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput Eff)
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftSelectEdges
open BeamcProofs.Top
open BeamcProofs.Ssa (bind_eq_ok)

variable {World : Type} {funIndex : Option CoreToFullSsa.FunIndexTable}

open private unary_guard_dispatch_fields unary_guard_reads guardPrimitive liftUnaryGuard
  extended_guard_dispatch_fields readGuardArg extendGuard twoGuardArgs
  from BeamcProofs.Sim.BeamToSsa.LiftLiteral
open private primitiveBlock continuation_none from BeamcProofs.Sim.BeamToSsa.LiftSsaExt
open private mapGetMany from BeamcProofs.Spec.FullPrim
open private singletonArgument_values from BeamcProofs.Sim.BeamToSsa.LiftGuard

/-- **A unary guard's effect lists its fail label** (`unaryGuardOpcode`). -/
theorem unary_edges {s : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr}
    {kind : Option ssa.TypeTest} (atIndex : input.m.code.val[j.val]? = some ins)
    (opcode : ins.opcode = LiftLiteral.unaryGuardOpcode kind)
    {e0 : Eff} (run : FnLift.effect_of s input j = ok (.Ok e0))
    {a : beam.BeamArg} {label : U32} (failArg : ins.args.val[0]? = some a)
    (labelOf : ssa.lift.label_of a = ok label) : label ∈ e0.edges.val := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [opcode] at run
  cases kind
  · (
    dsimp only [LiftLiteral.unaryGuardOpcode] at run
    reduce_at run
    obtain ⟨a0, a0At, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨target, targetRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨v, push, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨e1, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
    refine LiftB0Arms.pushed_label a0At targetRun push ?_ failArg labelOf
    first
      | (unfold FnLift.effect_of_loop21 at loopRun
         exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop21.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop22 at loopRun
         exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop22.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop23 at loopRun
         exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop23.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop24 at loopRun
         exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop24.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop25 at loopRun
         exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop25.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop26 at loopRun
         exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop26.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop27 at loopRun
         exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop27.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop28 at loopRun
         exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop28.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop29 at loopRun
         exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop29.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop30 at loopRun
         exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop30.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop31 at loopRun
         exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop31.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop32 at loopRun
         exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop32.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop33 at loopRun
         exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop33.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop34 at loopRun
         exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop34.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop35 at loopRun
         exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop35.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop37 at loopRun
         exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop37.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop38 at loopRun
         exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop38.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop40 at loopRun
         exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop40.body at h; exact h)) loopRun))
  · rename_i test
    cases test <;> (
    dsimp only [LiftLiteral.unaryGuardOpcode] at run
    reduce_at run
    obtain ⟨a0, a0At, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨target, targetRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨v, push, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨e1, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
    refine LiftB0Arms.pushed_label a0At targetRun push ?_ failArg labelOf
    first
      | (unfold FnLift.effect_of_loop21 at loopRun
         exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop21.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop22 at loopRun
         exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop22.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop23 at loopRun
         exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop23.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop24 at loopRun
         exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop24.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop25 at loopRun
         exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop25.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop26 at loopRun
         exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop26.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop27 at loopRun
         exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop27.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop28 at loopRun
         exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop28.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop29 at loopRun
         exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop29.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop30 at loopRun
         exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop30.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop31 at loopRun
         exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop31.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop32 at loopRun
         exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop32.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop33 at loopRun
         exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop33.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop34 at loopRun
         exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop34.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop35 at loopRun
         exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop35.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop37 at loopRun
         exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop37.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop38 at loopRun
         exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop38.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop40 at loopRun
         exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop40.body at h; exact h)) loopRun))

/-- `unaryGuardOpcode` is neither a handler opcode nor a BIF opcode. -/
theorem unary_opcode_plain (kind : Option ssa.TypeTest) :
    LiftEffectFields.handlerOpcode (LiftLiteral.unaryGuardOpcode kind) = false ∧
      LiftBifFields.bifOpcode (LiftLiteral.unaryGuardOpcode kind) = false := by
  rcases kind with _ | test
  case' some => cases test
  all_goals exact ⟨by decide, by decide⟩

/-- **A test of one operand at a frame placement, both arms closed.** The lifter reads the subject
(`read_step`: a register emits nothing, an immediate one silent `move`), emits the test `op` on it into a
fresh boolean and closes the row with `branch_on` (`readRun`, `tested`). `lowers` links that test row to
the primitive `P` on the subject, `agree` gives `P`'s answer `passes`, and `sourceStep` the source's step
on the same answer. The test may update the process when it holds: the source advances on `sourceProcess`,
the target's test returns `targetProcess` of its current `reds`, and `processes` keeps them equal up to `reds`. -/
theorem read_test_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (siteOther : LiftEffectFields.handlerOpcode ins.opcode = false)
    (siteBif : LiftBifFields.bifOpcode ins.opcode = false)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (skipZero : skip = 0#usize)
    {subjectArg : beam.BeamArg} {subject : ssa.ValId} {readState : FnLift} {op : ssa.PrimOp} {label : U32}
    (readRun : FnLift.read site.state site.lifted.input subjectArg site.bytecode = ok (.Ok subject, readState))
    (tested : FnLift.test readState site.lifted.input op (LiftGuard.singletonArgument subject) label
      site.bytecode = ok (.Ok (), after))
    (listed : ∀ (st : FnLift) (e0 : Eff), FnLift.effect_of st site.lifted.input site.bytecode = ok (.Ok e0) →
      label ∈ e0.edges.val)
    (linked : LiftReadPrefix.ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (range : LiftReadPrefix.ArgInRange site.state subjectArg)
    {src : FullBeam.Src} {value : FullVal}
    (decoded : site.context.src subjectArg = some src) (read : src.read s.frame.regs = some value)
    {P : LiftSsaExt.Primitive} {passes : Bool} {failure : Nat}
    {sourceProcess : Process World} {targetProcess : Nat → Process World}
    (lowers : ∀ (cond : ssa.ValId) (instruction : ssa.SsaInstr),
      ssa.lift.result_primitive cond op (LiftGuard.singletonArgument subject) none = ok instruction →
      site.fn.val_types.val[cond.val]? = some .Bool →
      ∀ body, program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val instruction
        (CoreToFullSsa.programLink (funIndex := funIndex) core) = some body →
      LiftSsaExt.PrimitiveBlock P [CoreToFullSsa.operand site.entry.params.val subject]
        [CoreToFullSsa.slot site.entry.params.val cond] none body)
    (agree : ∀ (caller : Nat) reds, P.eval runtime caller { t.process with reds } [value] =
      .values [.bool passes] (targetProcess reds) [])
    (sourceStep : LiftGuard.sourceStep runtime source s =
      if passes then .next [] { s.advance with process := sourceProcess } else jump runtime s failure)
    (processes : ∀ reds, ({ s.process with reds := 0 } : Process World) = { t.process with reds := 0 } →
      ({ (if passes then sourceProcess else s.process) with reds := 0 } : Process World) =
        { targetProcess reds with reds := 0 })
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (argsRead : LiftHopGeneric.EdgeArgsRead)
    {real : LiftHopGeneric.RealLift core} (setting : LiftHopGeneric.Setting runtime core real program source)
    (codeFits : LiftHopGeneric.F0CodeFits real)
    (failPc : site.context.pc label.val = some failure) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  obtain ⟨rowsFit, typesKept, litsKept, valuesFit⟩ := LiftB0Test.dispatch_bounds site fits stopAt within dispatch
  -- the read keeps the frame and only grows the active row
  have first := LiftReadPrefix.read_mono readRun site.active
  have readActive : readState.cur = some site.current := first.fields.2.2.1.trans site.active
  obtain ⟨readRow, readRowAt, readGrown⟩ := first.row _ site.prefixAt
  -- the test and the branch
  obtain ⟨cond, instruction, instrs, cont, failureB, failureArgs, testedS, made, appended, condNum, targeted,
    contVal, moved, afterTypes, afterLits, closedAt, testedRegs, testedHstack, branchRun, contRow, contAt,
    contEmpty⟩ := LiftB0Test.test_shape tested valuesFit rowsFit readActive readRowAt
  have noEdge : ssa.verify.instr_edge instruction = ok none := by
    obtain ⟨_, rfl, _⟩ := LiftControl.result_primitive_spec made
    rfl
  have readTypes : readState.val_types.val <+: after.val_types.val := by
    rw [afterTypes]; exact List.prefix_append _ _
  have readLits : readState.new_lits.val <+: site.lifted.emitted.new_lits.val := by
    rw [← afterLits]; exact litsKept
  have final := LiftClosedRows.closed_row_final site.lifted site.emission site.active stopAt within dispatch
    (by
      rw [moved]; intro same
      have := (List.getElem?_eq_some_iff.mp readRowAt).1
      rw [Option.some.inj same] at contVal
      omega)
    (List.getElem?_eq_some_iff.mp closedAt).1 (by
      have := fits
      rw [BeamcProofs.Ssa.none_val] at this
      simp [U32.max, U32.numBits] at this
      omega)
  have rawAt := closedAt
  rw [← final, site.originalAt] at rawAt
  have readLater : readRow.instrs.val <+: site.original.instrs.val := by
    rw [Option.some.inj rawAt]; show readRow.instrs.val <+: instrs.val
    rw [appended]; exact List.prefix_append _ _
  have afterBelow : after.val_types.val.length < 2 ^ 32 := valuesFit
  -- the subject read
  obtain ⟨ready, readPrefix, done, subjectRead, grows⟩ :=
    LiftReadPrefix.read_step site projected unique fits (LiftReadPrefix.ReadDone.start site) readRun decoded
      read range linked readLits readRowAt readLater
      (LiftMixed.types_kept_of_prefix (readTypes.trans typesKept)) site.lifted.fits.2
      (by have := (first.types.trans readTypes).length_le; omega)
  -- the fail label
  obtain ⟨dest, named, numbered, present, edge⟩ := LiftB0Arms.target_label_edge targeted
  obtain ⟨_, _, regsAfter, paramsAfter, labelsAfter, numbersAfter, hstackAfter, _⟩ :=
    LiftB0Test.branch_on_fields branchRun
  have grown := LiftEmissionGrowth.lift_instr_grows dispatch
  have bounds := congrArg (fun table : LiftBoundsFields.EffectTable => table.2.2.1)
    (LiftBoundsFields.lift_instr_bounds dispatch)
  simp only [LiftBoundsFields.effectTable] at bounds
  have labels : testedS.label_block = site.state.label_block := labelsAfter.symm.trans bounds
  have params : testedS.param_regs = site.state.param_regs := paramsAfter.symm.trans grown.params
  have numbers : testedS.ssa_of = site.state.ssa_of := numbersAfter.symm.trans grown.numbers
  have regs : testedS.regs = site.state.regs := testedRegs.trans first.fields.1
  have named' : LiftHandlerAnalysis.LabelBlock site.state label dest := by
    obtain ⟨number, at_, ne, eq⟩ := named
    exact ⟨number, by rw [← labels]; exact at_, ne, eq⟩
  have numbered' : site.state.ssa_of.val[dest.val]? = some failureB := by rw [← numbers]; exact numbered
  -- the register facts of the final state
  have afterRegs : after.regs = site.state.regs := regsAfter.trans regs
  have afterHstack : after.hstack = site.state.hstack :=
    hstackAfter.trans (testedHstack.trans first.fields.2.2.2.2.1)
  have condType : site.fn.val_types.val[cond.val]? = some .Bool :=
    LiftMixed.types_kept_of_prefix typesKept cond .Bool (by rw [afterTypes, condNum]; simp)
  exact LiftB0Arms.guard_arms_process (terms := [value]) (sourceProcess := sourceProcess)
    (targetProcess := targetProcess ready.process.reds) site projected unique fits stopAt within found siteOther
    siteBif dispatch skipZero nextPc argsRead setting codeFits named' numbered' present
    (LiftB0Arms.edge_args_congr regs params edge) listed failPc readPrefix done
    (fun a small => grows.kept a small) first.types.length_le condNum appended noEdge closedAt contVal moved
    contAt contEmpty afterRegs afterHstack (lowers cond instruction made condType)
    (by simp [subjectRead]) (by rw [readPrefix.process]; exact agree _ _) sourceStep (processes _)

/-- **A unary type test at a frame placement, both arms closed.** The lifter reads the subject
(`read_step`: a register emits nothing, an immediate one silent `move`), emits the test
`guardPrimitive kind` on it into a fresh boolean and closes the row with `branch_on`. `lowers`
links that test row to the primitive `P` on the subject, `agree` gives `P`'s answer `passes`, and
`sourceStep` the source's step on the same answer. -/
theorem unary_guard_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} {kind : Option ssa.TypeTest} {failArg subjectArg : beam.BeamArg}
    {rest : List beam.BeamArg}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = LiftLiteral.unaryGuardOpcode kind)
    (args : ins.args.val = failArg :: subjectArg :: rest)
    (linked : LiftReadPrefix.ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (range : LiftReadPrefix.ArgInRange site.state subjectArg)
    {src : FullBeam.Src} {value : FullVal}
    (decoded : site.context.src subjectArg = some src) (read : src.read s.frame.regs = some value)
    {P : LiftSsaExt.Primitive} {passes : Bool} {failure : Nat}
    (lowers : ∀ (op : ssa.PrimOp) (cond subject : ssa.ValId) (instruction : ssa.SsaInstr),
      guardPrimitive kind (alloc.vec.Vec.deref ins.args) = ok op →
      ssa.lift.result_primitive cond op (LiftGuard.singletonArgument subject) none = ok instruction →
      site.fn.val_types.val[cond.val]? = some .Bool →
      ∀ body, program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val instruction
        (CoreToFullSsa.programLink (funIndex := funIndex) core) = some body →
      LiftSsaExt.PrimitiveBlock P [CoreToFullSsa.operand site.entry.params.val subject]
        [CoreToFullSsa.slot site.entry.params.val cond] none body)
    (agree : ∀ (caller : Nat) (proc : Process World), P.eval runtime caller proc [value] = .values [.bool passes] proc [])
    (sourceStep : LiftGuard.sourceStep runtime source s =
      if passes then .next [] s.advance else jump runtime s failure)
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (argsRead : LiftHopGeneric.EdgeArgsRead)
    {real : LiftHopGeneric.RealLift core} (setting : LiftHopGeneric.Setting runtime core real program source)
    (codeFits : LiftHopGeneric.F0CodeFits real)
    {label : U32} (labelOf : ssa.lift.label_of failArg = ok label)
    (failPc : site.context.pc label.val = some failure) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨skipZero, guard⟩ := unary_guard_dispatch_fields found opcode dispatch
  obtain ⟨arg, subject, readState, op, label', argAt, readRun, chosen, labelAt, tested⟩ :=
    unary_guard_reads guard
  have argIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 1#usize = ok subjectArg := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  obtain rfl := Result.ok_injective (argAt.symm.trans argIs)
  have labelIs : label' = label := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args] at labelAt
    exact Result.ok_injective (labelAt.symm.trans labelOf)
  subst label'
  have plain := unary_opcode_plain kind
  exact read_test_site site projected unique fits stopAt within found (opcode ▸ plain.1) (opcode ▸ plain.2)
    dispatch skipZero readRun tested (fun st e0 run => unary_edges found opcode run (by simp [args]) labelOf)
    linked range decoded read
    (fun cond instruction made condType => lowers op cond subject instruction chosen made condType)
    (sourceProcess := s.process) (targetProcess := fun reds => { t.process with reds })
    (fun caller _ => agree caller _) sourceStep
    (fun reds same => by simp only [ite_self]; exact same) nextPc argsRead setting codeFits failPc

/-! ### The families -/

/-- **`is_map` (156), closed (L5).** The source's `hasMapFields [m]`, the linked `isMap` row. -/
theorem is_map_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} {failArg subjectArg : beam.BeamArg}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode = 156#u16)
    (args : ins.args.val = [failArg, subjectArg])
    (linked : LiftReadPrefix.ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (range : LiftReadPrefix.ArgInRange site.state subjectArg)
    {src : FullBeam.Src} {value : FullVal} {failure : Nat}
    (decoded : site.context.src subjectArg = some src) (read : src.read s.frame.regs = some value)
    (fetched : source.fetch s.frame.point =
      some (.reference (.exec .hasMapFields [src] [] (some failure))))
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (argsRead : LiftHopGeneric.EdgeArgsRead)
    {real : LiftHopGeneric.RealLift core} (setting : LiftHopGeneric.Setting runtime core real program source)
    (codeFits : LiftHopGeneric.F0CodeFits real)
    {label : U32} (labelOf : ssa.lift.label_of failArg = ok label)
    (failPc : site.context.pc label.val = some failure) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  refine unary_guard_site site projected unique fits stopAt within (kind := some .Map) found opcode args
    linked range decoded read (P := .isMap) (passes := LiftB0Test.isMapValue value) ?_ ?_
    (LiftB0Test.is_map_source_step runtime source s fetched read) nextPc argsRead setting codeFits labelOf
    failPc
  · intro op cond subject instruction chosen made condType body lowered
    have opIs : op = .TypeTest .Map := by
      simp [guardPrimitive] at chosen
      exact chosen.symm
    subst opIs
    cases program with
    | reference old =>
      exfalso
      obtain ⟨dsts, rfl, _⟩ := LiftControl.result_primitive_spec made
      simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
    | extended tables code =>
      simp only [LiftSsaExt.Program.lowerInstr] at lowered
      rw [LiftB0Test.is_map_body made condType] at lowered
      rw [← Option.some.inj lowered]
      exact .extended _ _ _ _
  · intro caller proc
    cases value <;> rfl

/-- The source's reference type test (`Prim.typeTest`, opcodes 45–55, 77, 114, 129, …): it advances
when the test holds and jumps to the fail label when it does not. -/
theorem type_test_source_step (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (s : State World) {src : FullBeam.Src} {failure : Nat} {value : FullVal}
    {T : BeamcProofs.Spec.TypeTest} {passes : Bool}
    (fetched : source.fetch s.frame.point =
      some (.reference (.exec (.typeTest T) [src] [] (some failure))))
    (read : src.read s.frame.regs = some value) (checked : T.check [value] = some passes) :
    LiftGuard.sourceStep runtime source s =
      if passes then .next [] s.advance else jump runtime s failure := by
  have step := LiftGuard.source_fetch_reference runtime source s fetched
  have nilPrepend : ∀ x : TracedStep (State World), x.prepend [] = x := fun x => by cases x <;> rfl
  rw [step]
  cases passes <;>
    simp [FullBeam.exec, read, Prim.eval, checked, RegFile.writeMany, nilPrepend, State.withRegs,
      State.advance, State.atPc]

/-- The linked raw-Boolean test answers the same. -/
theorem type_test_eval (runtime : Runtime World) (caller : Nat) (process : Process World)
    {T : BeamcProofs.Spec.TypeTest} {value : FullVal} {passes : Bool} (checked : T.check [value] = some passes) :
    (LiftSsaExt.Primitive.test (.typeTest T) false).eval runtime caller process [value] =
      .values [.bool passes] process [] := by
  cases passes <;> simp [LiftSsaExt.Primitive.eval, FullSsa.ExtPrim.eval, Prim.eval, checked]

/-- The linked row of a type test the extended translation gives a raw-Boolean `test`
(`testPrim`: `is_integer`, `is_list`, `is_binary`, …). -/
theorem type_test_body {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {cond subject : ssa.ValId}
    {X : ssa.TypeTest} {T : BeamcProofs.Spec.TypeTest} {instruction : ssa.SsaInstr}
    (tested : LiftSsaExt.testPrim (.TypeTest X) = some (.typeTest T))
    (made : ssa.lift.result_primitive cond (.TypeTest X) (LiftGuard.singletonArgument subject) none = ok instruction)
    (condType : f.val_types.val[cond.val]? = some .Bool) :
    LiftSsaExt.instr names f base entry instruction link =
      some (.primitive (.test (.typeTest T) false) [CoreToFullSsa.operand entry subject]
        [CoreToFullSsa.slot entry cond] none) := by
  obtain ⟨dsts, rfl, outputs⟩ := LiftControl.result_primitive_spec made
  cases X <;> simp [LiftSsaExt.testPrim] at tested <;> subst tested <;>
    simp [LiftSsaExt.instr, LiftSsaExt.callEdge, primitiveBlock, CoreToFullSsa.instr, CoreToFullSsa.prim,
      LiftSsaExt.testPrim, LiftSsaExt.boolRep, outputs, condType, continuation_none,
      singletonArgument_values]

/-- **A reference type test, closed** (`is_integer`, `is_number`, `is_pid`, `is_reference`, `is_port`,
`is_binary`, `is_list`, `is_function`, `is_boolean`, `is_bitstring`, …): the source's `typeTest T`
and the linked raw-Boolean `test (typeTest T)`, where the extended translation maps the lifter's
`TypeTest X` to `T` (`testPrim`). -/
theorem type_test_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} {X : ssa.TypeTest} {T : BeamcProofs.Spec.TypeTest}
    {failArg subjectArg : beam.BeamArg}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = LiftLiteral.unaryGuardOpcode (some X))
    (args : ins.args.val = [failArg, subjectArg])
    (tested : LiftSsaExt.testPrim (.TypeTest X) = some (.typeTest T))
    (linked : LiftReadPrefix.ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (range : LiftReadPrefix.ArgInRange site.state subjectArg)
    {src : FullBeam.Src} {value : FullVal} {passes : Bool} {failure : Nat}
    (decoded : site.context.src subjectArg = some src) (read : src.read s.frame.regs = some value)
    (fetched : source.fetch s.frame.point =
      some (.reference (.exec (.typeTest T) [src] [] (some failure))))
    (checked : T.check [value] = some passes)
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (argsRead : LiftHopGeneric.EdgeArgsRead)
    {real : LiftHopGeneric.RealLift core} (setting : LiftHopGeneric.Setting runtime core real program source)
    (codeFits : LiftHopGeneric.F0CodeFits real)
    {label : U32} (labelOf : ssa.lift.label_of failArg = ok label)
    (failPc : site.context.pc label.val = some failure) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  refine unary_guard_site site projected unique fits stopAt within found opcode args
    linked range decoded read (P := .test (.typeTest T) false) (passes := passes) ?_
    (fun caller proc => type_test_eval runtime caller proc checked)
    (type_test_source_step runtime source s fetched read checked) nextPc argsRead setting codeFits labelOf
    failPc
  intro op cond subject instruction chosen made condType body lowered
  have opIs : op = .TypeTest X := by
    simp [guardPrimitive] at chosen
    exact chosen.symm
  subst opIs
  cases program with
  | reference old =>
    exfalso
    obtain ⟨dsts, rfl, _⟩ := LiftControl.result_primitive_spec made
    cases X <;> simp [LiftSsaExt.testPrim] at tested <;>
      simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
  | extended tables code =>
    simp only [LiftSsaExt.Program.lowerInstr] at lowered
    rw [type_test_body tested made condType] at lowered
    rw [← Option.some.inj lowered]
    exact .extended _ _ _ _

/-- The linked row of `is_float`: a reference primitive with the raw Boolean result. -/
theorem float_test_body {program : LiftSsaExt.Program} {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {cond subject : ssa.ValId}
    {instruction : ssa.SsaInstr} {body : LiftSsaExt.Block}
    (made : ssa.lift.result_primitive cond (.TypeTest .Float) (LiftGuard.singletonArgument subject) none =
      ok instruction)
    (condType : f.val_types.val[cond.val]? = some .Bool)
    (lowered : program.lowerInstr names f base entry instruction link = some body) :
    body = .reference (.prim ⟨.isFloat false, [CoreToFullSsa.operand entry subject],
      [CoreToFullSsa.slot entry cond], none⟩) := by
  have row := LiftControl.float_test_projection f base entry link cond subject _ instruction made
    (singletonArgument_values subject)
  have raw : CoreToFullSsa.boxedFor f [cond] = false := by simp [CoreToFullSsa.boxedFor, condType]
  rw [raw] at row
  obtain ⟨dsts, rfl, _⟩ := LiftControl.result_primitive_spec made
  rw [LiftSsaExt.Program.lower_reference row rfl] at lowered
  exact (Option.some.inj lowered).symm

/-- `is_float`'s reference primitive answers as the source's test. -/
theorem float_test_eval (runtime : Runtime World) (caller : Nat) (process : Process World) {value : FullVal}
    {passes : Bool} (checked : BeamcProofs.Spec.TypeTest.float.check [value] = some passes) :
    (LiftSsaExt.Primitive.reference (.isFloat false)).eval runtime caller process [value] =
      .values [.bool passes] process [] := by
  cases value <;> cases passes <;> first
    | rfl
    | (exfalso; simp [BeamcProofs.Spec.TypeTest.check, FullVal.typeTestOperand,
        BeamcProofs.Spec.TypeTest.nonTermAnswer] at checked)

/-- **`is_float` (46), closed**: the source's `typeTest float` and the linked reference row. -/
theorem float_test_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} {failArg subjectArg : beam.BeamArg}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 46#u16) (args : ins.args.val = [failArg, subjectArg])
    (linked : LiftReadPrefix.ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (range : LiftReadPrefix.ArgInRange site.state subjectArg)
    {src : FullBeam.Src} {value : FullVal} {passes : Bool} {failure : Nat}
    (decoded : site.context.src subjectArg = some src) (read : src.read s.frame.regs = some value)
    (fetched : source.fetch s.frame.point =
      some (.reference (.exec (.typeTest .float) [src] [] (some failure))))
    (checked : BeamcProofs.Spec.TypeTest.float.check [value] = some passes)
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (argsRead : LiftHopGeneric.EdgeArgsRead)
    {real : LiftHopGeneric.RealLift core} (setting : LiftHopGeneric.Setting runtime core real program source)
    (codeFits : LiftHopGeneric.F0CodeFits real)
    {label : U32} (labelOf : ssa.lift.label_of failArg = ok label)
    (failPc : site.context.pc label.val = some failure) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  refine unary_guard_site site projected unique fits stopAt within (kind := some .Float) found opcode args
    linked range decoded read (P := .reference (.isFloat false)) (passes := passes) ?_
    (fun caller proc => float_test_eval runtime caller proc checked)
    (type_test_source_step runtime source s fetched read checked) nextPc argsRead setting codeFits labelOf failPc
  intro op cond subject instruction chosen made condType body lowered
  have opIs : op = .TypeTest .Float := by
    simp [guardPrimitive] at chosen
    exact chosen.symm
  subst opIs
  rw [float_test_body made condType lowered]
  exact .reference _ _ _ _

/-- The lifter's test kind of a decoded type guard. -/
def guardKind : LiftGuard.TypeGuard → Option ssa.TypeTest
  | .atom => some .Atom
  | .nil => some .Nil
  | .nonemptyList => some .NonEmptyList
  | .tuple => some .Tuple
  | .tupleArity _ => none

/-- **A decoded type guard, closed** (`is_atom` 48, `is_nil` 52, `is_nonempty_list` 56, `is_tuple` 57,
`test_arity` 58; `LiftGuard.SourceGuard`): the source guard's step (`SourceGuard.step`) and the
linked `guard.primitive` row (`type_guard_instruction`). -/
theorem type_guard_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {test : LiftGuard.SourceGuard} (castSound : test.guard.CastSound)
    (fetched : source.fetch s.frame.point = some (.guard test))
    {ins : beam.BeamInstr} {failArg subjectArg : beam.BeamArg} {rest : List beam.BeamArg}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = test.guard.opcode)
    (args : ins.args.val = failArg :: subjectArg :: rest)
    (arity : ∀ a, test.guard = .tupleArity a → rest = [.Unsigned a])
    (linked : LiftReadPrefix.ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (range : LiftReadPrefix.ArgInRange site.state subjectArg)
    {value : FullVal}
    (decoded : site.context.src subjectArg = some test.subject) (read : test.subject.read s.frame.regs = some value)
    (defined : test.guard.defined value = true)
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (argsRead : LiftHopGeneric.EdgeArgsRead)
    {real : LiftHopGeneric.RealLift core} (setting : LiftHopGeneric.Setting runtime core real program source)
    (codeFits : LiftHopGeneric.F0CodeFits real)
    {label : U32} (labelOf : ssa.lift.label_of failArg = ok label)
    (failPc : site.context.pc label.val = some test.failure) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  have agree : ∀ (caller : Nat) (proc : Process World), test.guard.primitive.eval runtime caller proc [value] =
      .values [.bool (test.guard.test value)] proc [] := fun caller proc =>
    test.guard.target_eval castSound runtime caller proc value defined
  have sourceStep : LiftGuard.sourceStep runtime source s =
      if test.guard.test value then .next [] s.advance else jump runtime s test.failure := by
    rw [LiftGuard.source_fetch_guard runtime source s fetched]
    simp [LiftGuard.SourceGuard.step, read, defined]
  have opcode' : ins.opcode = LiftLiteral.unaryGuardOpcode (guardKind test.guard) := by
    rw [opcode]; cases test.guard <;> rfl
  refine unary_guard_site site projected unique fits stopAt within found opcode' args
    linked range decoded read (P := test.guard.primitive) (passes := test.guard.test value) ?_ agree sourceStep nextPc
    argsRead setting codeFits labelOf failPc
  intro op cond subject instruction chosen made condType body lowered
  have opIs : op = test.guard.operation := by
    cases hg : test.guard with
    | tupleArity a =>
      rw [hg] at chosen
      have restIs := arity a hg
      simp [guardKind, guardPrimitive, Slice.index_usize, alloc.vec.Vec.deref, args, restIs,
        BeamcCore.Lift.ssa.lift.uval, lift] at chosen
      exact chosen.symm
    | _ =>
      rw [hg] at chosen
      simp [guardKind, guardPrimitive] at chosen
      exact chosen.symm
  subst opIs
  cases program with
  | reference old =>
    exfalso
    obtain ⟨dsts, rfl, _⟩ := LiftControl.result_primitive_spec made
    cases hg : test.guard <;>
      simp [hg, LiftGuard.TypeGuard.operation, LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr,
        CoreToFullSsa.prim] at lowered
  | extended tables code =>
    simp only [LiftSsaExt.Program.lowerInstr] at lowered
    rw [LiftGuard.type_guard_instruction made condType] at lowered
    rw [← Option.some.inj lowered]
    exact .extended _ _ _ _

/-! ### L7: `has_map_fields` (157) -/

/-- One step of a slice operand-use loop of `effect_of` keeps the edges. -/
theorem slice_step_edges {self : FnLift} {l : Slice beam.BeamArg} {e : Eff} {k : Usize}
    {r : ControlFlow (Eff × Usize) Eff}
    (run : (if k < Slice.len l then do
        let ba ← Slice.index_usize l k
        let e1 ← FnLift.use_arg self e ba
        let k1 ← k + 1#usize
        ok (cont (e1, k1))
      else ok (done e) : Result (ControlFlow (Eff × Usize) Eff)) = ok r) :
    LiftB0Arms.EdgesKept e r := by
  split at run
  · obtain ⟨ba, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨e1, used, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨k1, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run
    exact LiftB0Arms.use_arg_edges used
  · obtain rfl := Result.ok_injective run
    rfl

/-- **`has_map_fields`' effect lists its fail label.** -/
theorem map_fields_edges {s : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr}
    (atIndex : input.m.code.val[j.val]? = some ins) (opcode : ins.opcode = 157#u16)
    {e0 : Eff} (run : FnLift.effect_of s input j = ok (.Ok e0))
    {a : beam.BeamArg} {label : U32} (failArg : ins.args.val[0]? = some a)
    (labelOf : ssa.lift.label_of a = ok label) : label ∈ e0.edges.val := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [opcode] at run
  reduce_at run
  obtain ⟨a0, a0At, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨target, targetRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨v, push, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨ba1, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨e1, used, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨ba2, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨l, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨e2, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
  refine LiftB0Arms.pushed_label a0At targetRun push ?_ failArg labelOf
  unfold FnLift.effect_of_loop46 at loopRun
  exact (LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => slice_step_edges (by
    dsimp only at h; unfold FnLift.effect_of_loop46.body at h; exact h)) loopRun).trans
    (LiftB0Arms.use_arg_edges used)

/-- **L7, closed: `has_map_fields` (157) on an X register, at a frame placement.** The lifter reads
the subject register (nothing emitted) and the key list (`read_prefix_list`: an immediate key is
one silent `move`), then emits the raw-Boolean `hasMapFields` test and its branch; both arms close
through `guard_arms`. -/
theorem map_fields_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} {failArg keysArg : beam.BeamArg} {r : U32} {keyArgs : Slice beam.BeamArg}
    {keySrcs : List FullBeam.Src} {m : FullVal} {keys : List FullVal} {failure : Nat}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode = 157#u16)
    (args : ins.args.val = [failArg, .XReg r, keysArg])
    (listed : BeamcCore.Lift.ssa.lift.list_of keysArg = ok keyArgs)
    (srcRange : r.val < site.state.lay.nx.val)
    (linked : LiftReadPrefix.ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (keysRange : ∀ a ∈ keyArgs.val, LiftReadPrefix.ArgInRange site.state a)
    (keysDecoded : keyArgs.val.mapM site.context.src = some keySrcs)
    (read : s.frame.regs r.val = some m)
    (keyValues : keySrcs.mapM (FullBeam.Src.read s.frame.regs) = some keys)
    (fetched : source.fetch s.frame.point =
      some (.reference (.exec .hasMapFields (.reg r.val :: keySrcs) [] (some failure))))
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (argsRead : LiftHopGeneric.EdgeArgsRead)
    {real : LiftHopGeneric.RealLift core} (setting : LiftHopGeneric.Setting runtime core real program source)
    (codeFits : LiftHopGeneric.F0CodeFits real)
    {label : U32} (labelOf : ssa.lift.label_of failArg = ok label)
    (failPc : site.context.pc label.val = some failure) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨rowsFit, typesKept, litsKept, valuesFit⟩ := LiftB0Test.dispatch_bounds site fits stopAt within dispatch
  obtain ⟨skipZero, mapArg, mapId, mapState, keysArg', keyArgs', keyIds, keysState, operands, failArg', label',
    mapAt, readMap, keysAt, listedAt, readKeys, operandsVal, failAt, labelAt, tested⟩ :=
    LiftB0Test.map_fields_dispatch found opcode dispatch
  have mapIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 1#usize = ok (.XReg r) := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  have keysIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 2#usize = ok keysArg := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  have failIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize = ok failArg := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  obtain rfl := Result.ok_injective (mapAt.symm.trans mapIs)
  obtain rfl := Result.ok_injective (keysAt.symm.trans keysIs)
  obtain rfl := Result.ok_injective (listedAt.symm.trans listed)
  have failEq := Result.ok_injective (failAt.symm.trans failIs)
  subst failArg'
  have labelEq := Result.ok_injective (labelAt.symm.trans labelOf)
  subst label'
  obtain ⟨rfl, binding⟩ := LiftB0Test.read_x readMap
  -- the key reads keep the frame and only grow the active row
  have keysLoop := readKeys
  simp only [FnLift.read_list] at keysLoop
  have grown := LiftReadPrefix.read_list_loop_mono _ _ _ _ _ _ _ _ _ _ site.active keysLoop
  have keysActive : keysState.cur = some site.current := grown.fields.2.2.1.trans site.active
  obtain ⟨keysRow, keysRowAt, keysGrown⟩ := grown.row _ site.prefixAt
  -- the test and the branch
  obtain ⟨cond, instruction, instrs, cont, failureB, failureArgs, testedS, made, appended, condNum, targeted,
    contVal, moved, afterTypes, afterLits, closedAt, testedRegs, testedHstack, branchRun, contRow, contAt,
    contEmpty⟩ := LiftB0Test.test_shape tested valuesFit rowsFit keysActive keysRowAt
  have noEdge : ssa.verify.instr_edge instruction = ok none := by
    obtain ⟨_, rfl, _⟩ := LiftControl.result_primitive_spec made
    rfl
  have final := LiftClosedRows.closed_row_final site.lifted site.emission site.active stopAt within dispatch
    (by
      rw [moved]; intro same
      have := (List.getElem?_eq_some_iff.mp keysRowAt).1
      rw [Option.some.inj same] at contVal
      omega)
    (List.getElem?_eq_some_iff.mp closedAt).1 (by
      have := fits
      rw [BeamcProofs.Ssa.none_val] at this
      simp [U32.max, U32.numBits] at this
      omega)
  have rawAt := closedAt
  rw [← final, site.originalAt] at rawAt
  have keysLater : keysRow.instrs.val <+: site.original.instrs.val := by
    rw [Option.some.inj rawAt]; show keysRow.instrs.val <+: instrs.val
    rw [appended]; exact List.prefix_append _ _
  have keysTypes : keysState.val_types.val <+: site.fn.val_types.val := by
    rw [afterTypes] at typesKept
    exact (List.prefix_append _ _).trans typesKept
  have condType : site.fn.val_types.val[cond.val]? = some .Bool :=
    LiftMixed.types_kept_of_prefix typesKept cond .Bool (by rw [afterTypes, condNum]; simp)
  -- the key prefix
  obtain ⟨ready, keysRun, keysDone, keysRead, keysKept⟩ :=
    LiftReadPrefix.read_prefix_list site projected unique fits readKeys keysDecoded keyValues keysRange linked
      (by rw [← afterLits]; exact litsKept) keysRowAt keysLater keysTypes
  have mapReady : (CoreToFullSsa.operand site.entry.params.val mapId).read ready.frame.regs = some m := by
    have bound : keysState.regs.val[r.val]? = some (some mapId) := by
      rw [keysDone.frame.2.1]; exact binding
    have agree := keysDone.registers.1 r.val (by rw [keysDone.frame.2.2.1]; exact srcRange) mapId bound
    show ready.frame.regs (CoreToFullSsa.slot site.entry.params.val mapId) = some m
    rw [← agree]
    exact read
  -- the fail label
  obtain ⟨dest, named, numbered, present, edge⟩ := LiftB0Arms.target_label_edge targeted
  obtain ⟨_, _, regsAfter, paramsAfter, labelsAfter, numbersAfter, hstackAfter, _⟩ :=
    LiftB0Test.branch_on_fields branchRun
  have grownAll := LiftEmissionGrowth.lift_instr_grows dispatch
  have bounds := congrArg (fun table : LiftBoundsFields.EffectTable => table.2.2.1)
    (LiftBoundsFields.lift_instr_bounds dispatch)
  simp only [LiftBoundsFields.effectTable] at bounds
  have labels : testedS.label_block = site.state.label_block := labelsAfter.symm.trans bounds
  have params : testedS.param_regs = site.state.param_regs := paramsAfter.symm.trans grownAll.params
  have numbers : testedS.ssa_of = site.state.ssa_of := numbersAfter.symm.trans grownAll.numbers
  have regs : testedS.regs = site.state.regs := testedRegs.trans grown.fields.1
  have named' : LiftHandlerAnalysis.LabelBlock site.state label dest := by
    obtain ⟨number, at_, ne, eq⟩ := named
    exact ⟨number, by rw [← labels]; exact at_, ne, eq⟩
  have numbered' : site.state.ssa_of.val[dest.val]? = some failureB := by rw [← numbers]; exact numbered
  have listedEdges : ∀ (st : FnLift) (e0 : Eff), FnLift.effect_of st site.lifted.input site.bytecode = ok (.Ok e0) →
      label ∈ e0.edges.val := fun st e0 run => map_fields_edges found opcode run (by simp [args]) labelOf
  have afterRegs : after.regs = site.state.regs := regsAfter.trans regs
  have afterHstack : after.hstack = site.state.hstack :=
    hstackAfter.trans (testedHstack.trans grown.fields.2.2.2.2.1)
  have lowers : ∀ body, program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val instruction
      (CoreToFullSsa.programLink (funIndex := funIndex) core) = some body →
      body = .primitive (.test .hasMapFields false)
        (operands.val.map (CoreToFullSsa.operand site.entry.params.val))
        [CoreToFullSsa.slot site.entry.params.val cond] none := by
    intro body lowered
    cases program with
    | reference old =>
      exfalso
      obtain ⟨_, rfl, _⟩ := LiftControl.result_primitive_spec made
      simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
    | extended tables code =>
      simp only [LiftSsaExt.Program.lowerInstr] at lowered
      rw [LiftB0Test.map_fields_body made condType] at lowered
      exact (Option.some.inj lowered).symm
  have targetRead : (operands.val.map (CoreToFullSsa.operand site.entry.params.val)).mapM
      (FullSsa.Operand.read ready.frame.regs) = some (m :: keys) := by
    rw [operandsVal, List.map_cons, List.mapM_cons, mapReady, keysRead]
    rfl
  exact LiftB0Arms.guard_arms site projected unique fits stopAt within found (by rw [opcode]; decide)
    (by rw [opcode]; decide) dispatch skipZero nextPc argsRead setting codeFits named' numbered' present
    (LiftB0Arms.edge_args_congr regs params edge) listedEdges failPc keysRun keysDone keysKept
    grown.types.length_le condNum appended noEdge closedAt contVal moved contAt contEmpty afterRegs afterHstack
    (LiftB0Arms.extended_row lowers) targetRead
    (LiftB0Test.map_fields_eval runtime ready.currentModule ready.process m keys)
    (LiftB0Test.map_fields_source_step runtime source s fetched (src := .reg r.val) read keyValues)

/-! ### `is_function2` (115) -/

/-- **`is_function2`'s effect lists its fail label.** -/
theorem function_arity_edges {s : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr}
    (atIndex : input.m.code.val[j.val]? = some ins) (opcode : ins.opcode = 115#u16)
    {e0 : Eff} (run : FnLift.effect_of s input j = ok (.Ok e0))
    {a : beam.BeamArg} {label : U32} (failArg : ins.args.val[0]? = some a)
    (labelOf : ssa.lift.label_of a = ok label) : label ∈ e0.edges.val := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [opcode] at run
  reduce_at run
  obtain ⟨a0, a0At, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨target, targetRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨v, push, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨e1, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
  refine LiftB0Arms.pushed_label a0At targetRun push ?_ failArg labelOf
  unfold FnLift.effect_of_loop36 at loopRun
  exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by
    dsimp only at h; unfold FnLift.effect_of_loop36.body at h; exact h)) loopRun

/-- **`is_function2` (115), source side.** `typeTest functionArity [f, n]` advances when `f` is a
function of arity `n` and jumps to the fail label otherwise. -/
theorem function_arity_source_step (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (s : State World) {fSrc nSrc : FullBeam.Src} {failure : Nat} {f n : FullVal} {passes : Bool}
    (fetched : source.fetch s.frame.point =
      some (.reference (.exec (.typeTest .functionArity) [fSrc, nSrc] [] (some failure))))
    (fRead : fSrc.read s.frame.regs = some f) (nRead : nSrc.read s.frame.regs = some n)
    (checked : BeamcProofs.Spec.TypeTest.functionArity.check [f, n] = some passes) :
    LiftGuard.sourceStep runtime source s =
      if passes then .next [] s.advance else jump runtime s failure := by
  have step := LiftGuard.source_fetch_reference runtime source s fetched
  have nilPrepend : ∀ x : TracedStep (State World), x.prepend [] = x := fun x => by cases x <;> rfl
  rw [step]
  cases passes <;>
    simp [FullBeam.exec, fRead, nRead, Prim.eval, checked, RegFile.writeMany, nilPrepend, State.withRegs,
      State.advance, State.atPc]

/-- The linked `is_function2` row: the raw-Boolean `functionArity` test on both operands. -/
theorem function_arity_body {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {cond first second : ssa.ValId}
    {instruction : ssa.SsaInstr}
    (made : ssa.lift.result_primitive cond .IsFunctionArity (twoGuardArgs first second) none = ok instruction)
    (condType : f.val_types.val[cond.val]? = some .Bool) :
    LiftSsaExt.instr names f base entry instruction link =
      some (.primitive (.test (.typeTest .functionArity) false)
        [CoreToFullSsa.operand entry first, CoreToFullSsa.operand entry second]
        [CoreToFullSsa.slot entry cond] none) := by
  have two : (twoGuardArgs first second).val = [first, second] := rfl
  obtain ⟨dsts, rfl, outputs⟩ := LiftControl.result_primitive_spec made
  simp [LiftSsaExt.instr, LiftSsaExt.callEdge, primitiveBlock, CoreToFullSsa.instr, CoreToFullSsa.prim,
    LiftSsaExt.testPrim, LiftSsaExt.boolRep, outputs, condType, continuation_none, two]

/-- **`is_function2` (115) at a frame placement, both arms closed.** The lifter reads the subject and
the arity operand (`read_step` each), emits the raw-Boolean `IsFunctionArity` test and its branch. -/
theorem function_arity_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} {failArg fArg nArg : beam.BeamArg}
    {fSrc nSrc : FullBeam.Src} {f n : FullVal} {passes : Bool} {failure : Nat}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode = 115#u16)
    (args : ins.args.val = [failArg, fArg, nArg])
    (linked : LiftReadPrefix.ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (fRange : LiftReadPrefix.ArgInRange site.state fArg)
    (nRange : LiftReadPrefix.ArgInRange site.state nArg)
    (fDecoded : site.context.src fArg = some fSrc) (nDecoded : site.context.src nArg = some nSrc)
    (fValue : fSrc.read s.frame.regs = some f) (nValue : nSrc.read s.frame.regs = some n)
    (fetched : source.fetch s.frame.point =
      some (.reference (.exec (.typeTest .functionArity) [fSrc, nSrc] [] (some failure))))
    (checked : BeamcProofs.Spec.TypeTest.functionArity.check [f, n] = some passes)
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (argsRead : LiftHopGeneric.EdgeArgsRead)
    {real : LiftHopGeneric.RealLift core} (setting : LiftHopGeneric.Setting runtime core real program source)
    (codeFits : LiftHopGeneric.F0CodeFits real)
    {label : U32} (labelOf : ssa.lift.label_of failArg = ok label)
    (failPc : site.context.pc label.val = some failure) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨rowsFit, typesKept, litsKept, valuesFit⟩ := LiftB0Test.dispatch_bounds site fits stopAt within dispatch
  obtain ⟨skipZero, guard⟩ := extended_guard_dispatch_fields (kind := .functionArity) found opcode dispatch
  obtain ⟨first, firstState, readF, rest⟩ := LiftLiteral.lift_continue_success guard
  simp only [extendGuard] at rest
  obtain ⟨second, secondState, readN, rest⟩ := LiftLiteral.lift_continue_success rest
  simp only [LiftLiteral.finishGuard] at rest
  obtain ⟨failArg', failAt, rest⟩ := (bind_eq_ok _ _ _).mp rest
  obtain ⟨label', labelAt, rest⟩ := (bind_eq_ok _ _ _).mp rest
  obtain ⟨_, testState, tested, finishRun⟩ := LiftLiteral.lift_continue_success rest
  have testEq : testState = after := by simpa using finishRun
  subst testState
  simp only [readGuardArg] at readF readN
  obtain ⟨fArg', fAt, readF⟩ := (bind_eq_ok _ _ _).mp readF
  obtain ⟨nArg', nAt, readN⟩ := (bind_eq_ok _ _ _).mp readN
  have fIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 1#usize = ok fArg := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  have nIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 2#usize = ok nArg := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  have failIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize = ok failArg := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  have fEq := Result.ok_injective (fAt.symm.trans fIs)
  subst fArg'
  have nEq := Result.ok_injective (nAt.symm.trans nIs)
  subst nArg'
  have failEq := Result.ok_injective (failAt.symm.trans failIs)
  subst failArg'
  have labelEq := Result.ok_injective (labelAt.symm.trans labelOf)
  subst label'
  -- the two reads keep the frame and only grow the active row
  have firstMono := LiftReadPrefix.read_mono readF site.active
  have fActive : firstState.cur = some site.current := firstMono.fields.2.2.1.trans site.active
  have secondMono := LiftReadPrefix.read_mono readN fActive
  have nActive : secondState.cur = some site.current := secondMono.fields.2.2.1.trans fActive
  obtain ⟨fRow, fRowAt, fGrown⟩ := firstMono.row _ site.prefixAt
  obtain ⟨nRow, nRowAt, nGrown⟩ := secondMono.row _ fRowAt
  -- the test and the branch
  obtain ⟨cond, instruction, instrs, cont, failureB, failureArgs, testedS, made, appended, condNum, targeted,
    contVal, moved, afterTypes, afterLits, closedAt, testedRegs, testedHstack, branchRun, contRow, contAt,
    contEmpty⟩ := LiftB0Test.test_shape tested valuesFit rowsFit nActive nRowAt
  have noEdge : ssa.verify.instr_edge instruction = ok none := by
    obtain ⟨_, rfl, _⟩ := LiftControl.result_primitive_spec made
    rfl
  have nTypes : secondState.val_types.val <+: after.val_types.val := by
    rw [afterTypes]; exact List.prefix_append _ _
  have nLits : secondState.new_lits.val <+: site.lifted.emitted.new_lits.val := by
    rw [← afterLits]; exact litsKept
  have final := LiftClosedRows.closed_row_final site.lifted site.emission site.active stopAt within dispatch
    (by
      rw [moved]; intro same
      have := (List.getElem?_eq_some_iff.mp nRowAt).1
      rw [Option.some.inj same] at contVal
      omega)
    (List.getElem?_eq_some_iff.mp closedAt).1 (by
      have := fits
      rw [BeamcProofs.Ssa.none_val] at this
      simp [U32.max, U32.numBits] at this
      omega)
  have rawAt := closedAt
  rw [← final, site.originalAt] at rawAt
  have nLater : nRow.instrs.val <+: site.original.instrs.val := by
    rw [Option.some.inj rawAt]; show nRow.instrs.val <+: instrs.val
    rw [appended]; exact List.prefix_append _ _
  have valuesBelow : ∀ st : FnLift, st.val_types.val <+: after.val_types.val →
      st.val_types.val.length < 2 ^ 32 := fun st kept => by
    have := kept.length_le
    omega
  -- the operand prefix
  obtain ⟨middle, leftRun, leftDone, leftRead, leftGrows⟩ :=
    LiftReadPrefix.read_step site projected unique fits (LiftReadPrefix.ReadDone.start site) readF fDecoded
      fValue fRange linked (secondMono.lits.trans nLits) fRowAt (nGrown.trans nLater)
      (LiftMixed.types_kept_of_prefix ((secondMono.types.trans nTypes).trans typesKept)) site.lifted.fits.2
      (valuesBelow _ ((firstMono.types.trans secondMono.types).trans nTypes))
  obtain ⟨ready, rightRun, rightDone, rightRead, rightGrows⟩ :=
    LiftReadPrefix.read_step site projected unique fits leftDone readN nDecoded nValue
      (LiftB0Test.argInRange_of_lay firstMono.fields.2.1 nRange) linked nLits nRowAt nLater
      (LiftMixed.types_kept_of_prefix (nTypes.trans typesKept)) site.lifted.fits.2
      (valuesBelow _ (secondMono.types.trans nTypes))
  have fReady : (CoreToFullSsa.operand site.entry.params.val first).read ready.frame.regs = some f := by
    show ready.frame.regs (CoreToFullSsa.slot site.entry.params.val first) = some f
    rw [rightGrows.kept first leftGrows.named]
    exact leftRead
  -- the fail label
  obtain ⟨dest, named, numbered, present, edge⟩ := LiftB0Arms.target_label_edge targeted
  obtain ⟨_, _, regsAfter, paramsAfter, labelsAfter, numbersAfter, hstackAfter, _⟩ :=
    LiftB0Test.branch_on_fields branchRun
  have grownAll := LiftEmissionGrowth.lift_instr_grows dispatch
  have bounds := congrArg (fun table : LiftBoundsFields.EffectTable => table.2.2.1)
    (LiftBoundsFields.lift_instr_bounds dispatch)
  simp only [LiftBoundsFields.effectTable] at bounds
  have labels : testedS.label_block = site.state.label_block := labelsAfter.symm.trans bounds
  have params : testedS.param_regs = site.state.param_regs := paramsAfter.symm.trans grownAll.params
  have numbers : testedS.ssa_of = site.state.ssa_of := numbersAfter.symm.trans grownAll.numbers
  have regs : testedS.regs = site.state.regs :=
    testedRegs.trans (secondMono.fields.1.trans firstMono.fields.1)
  have named' : LiftHandlerAnalysis.LabelBlock site.state label dest := by
    obtain ⟨number, at_, ne, eq⟩ := named
    exact ⟨number, by rw [← labels]; exact at_, ne, eq⟩
  have numbered' : site.state.ssa_of.val[dest.val]? = some failureB := by rw [← numbers]; exact numbered
  have listedEdges : ∀ (st : FnLift) (e0 : Eff), FnLift.effect_of st site.lifted.input site.bytecode = ok (.Ok e0) →
      label ∈ e0.edges.val := fun st e0 run => function_arity_edges found opcode run (by simp [args]) labelOf
  have afterRegs : after.regs = site.state.regs := regsAfter.trans regs
  have afterHstack : after.hstack = site.state.hstack :=
    hstackAfter.trans (testedHstack.trans (secondMono.fields.2.2.2.2.1.trans firstMono.fields.2.2.2.2.1))
  have readKept : ∀ a : ssa.ValId, a.val < site.state.val_types.val.length →
      ready.frame.regs (CoreToFullSsa.slot site.entry.params.val a) =
        t.frame.regs (CoreToFullSsa.slot site.entry.params.val a) := by
    intro a small
    have fSmall : a.val < firstState.val_types.val.length := by
      have := firstMono.types.length_le; omega
    rw [rightGrows.kept a fSmall, leftGrows.kept a small]
  have condType : site.fn.val_types.val[cond.val]? = some .Bool :=
    LiftMixed.types_kept_of_prefix typesKept cond .Bool (by rw [afterTypes, condNum]; simp)
  have lowers : ∀ body, program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val instruction
      (CoreToFullSsa.programLink (funIndex := funIndex) core) = some body →
      body = .primitive (.test (.typeTest .functionArity) false)
        [CoreToFullSsa.operand site.entry.params.val first, CoreToFullSsa.operand site.entry.params.val second]
        [CoreToFullSsa.slot site.entry.params.val cond] none := by
    intro body lowered
    cases program with
    | reference old =>
      exfalso
      obtain ⟨_, rfl, _⟩ := LiftControl.result_primitive_spec made
      simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
    | extended tables code =>
      simp only [LiftSsaExt.Program.lowerInstr] at lowered
      rw [function_arity_body made condType] at lowered
      exact (Option.some.inj lowered).symm
  have targetRead : [CoreToFullSsa.operand site.entry.params.val first,
      CoreToFullSsa.operand site.entry.params.val second].mapM (FullSsa.Operand.read ready.frame.regs) =
      some [f, n] := by
    simp [fReady, rightRead]
  have eval : (LiftSsaExt.Primitive.test (.typeTest .functionArity) false).eval runtime ready.currentModule
      ready.process [f, n] = .values [.bool passes] ready.process [] := by
    cases passes <;> simp [LiftSsaExt.Primitive.eval, FullSsa.ExtPrim.eval, Prim.eval, checked]
  exact LiftB0Arms.guard_arms site projected unique fits stopAt within found (by rw [opcode]; decide)
    (by rw [opcode]; decide) dispatch skipZero nextPc argsRead setting codeFits named' numbered' present
    (LiftB0Arms.edge_args_congr regs params edge) listedEdges failPc (leftRun.append rightRun) rightDone
    readKept (firstMono.types.trans secondMono.types).length_le condNum appended noEdge closedAt contVal
    moved contAt contEmpty afterRegs afterHstack (LiftB0Arms.extended_row lowers) targetRead eval
    (function_arity_source_step runtime source s fetched fValue nValue checked)

end BeamcProofs.Top.LiftB0TypeTests
