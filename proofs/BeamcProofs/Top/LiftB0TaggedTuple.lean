import BeamcProofs.Top.LiftB0TypeTests
import BeamcProofs.Top.LiftAtomSite

/-! M1 tests/branches row `is_tagged_tuple` (159) at a frame placement: a
`LocalStepSite.guardToLabel`, both arms closed (`LiftB0Arms.guard_arms`).

The source decodes `[fail, src, arity, tag]` (arity ≠ 0) to the reference type test
`typeTest (.taggedTuple arity tag)` with the fail label. The lifter (`lift_guard`, extended path)
reads the subject, maps the tag through the module's atom map (`global_atom`), casts the arity to
`u32`, and emits `test (IsTaggedTuple arity atom)` with `branch_on`; the extended translation links
it as the raw-Boolean `test (typeTest (.taggedTuple arity atom))`. The two tests agree when the
arity fits `u32` (`arityFits`) and the tag atom resolves through the linkage (`LiftAtomSite`). -/

namespace BeamcProofs.Top.LiftB0TaggedTuple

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

open private extended_guard_dispatch_fields extendGuard readGuardArg readGuardAtom
  from BeamcProofs.Sim.BeamToSsa.LiftLiteral
open private primitiveBlock continuation_none from BeamcProofs.Sim.BeamToSsa.LiftSsaExt
open private singletonArgument_values from BeamcProofs.Sim.BeamToSsa.LiftGuard


/-- **`is_tagged_tuple`'s effect lists its fail label.** -/
theorem tagged_edges {s : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr}
    (atIndex : input.m.code.val[j.val]? = some ins) (opcode : ins.opcode = 159#u16)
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
  unfold FnLift.effect_of_loop39 at loopRun
  exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges
    (by dsimp only at h; unfold FnLift.effect_of_loop39.body at h; exact h)) loopRun

/-- **`is_tagged_tuple` (159), the dispatch.** The lifter reads the subject, maps the tag atom
(no state change), casts the arity and emits `test (IsTaggedTuple arity atom)` on the subject
against the fail label; nothing is skipped. -/
theorem tagged_dispatch {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr} {failArg subjectArg : beam.BeamArg} {n : U64} {i : U32}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 159#u16)
    (args : ins.args.val = [failArg, subjectArg, .Unsigned n, .Atom i])
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧ ∃ subject readState atom label,
      FnLift.read state input subjectArg index = ok (.Ok subject, readState) ∧
      input.mc.atom_map.val[i.val]? = some atom ∧
      BeamcCore.Lift.ssa.lift.label_of failArg = ok label ∧
      FnLift.test readState input (.IsTaggedTuple (UScalar.cast .U32 n) atom)
        (LiftGuard.singletonArgument subject) label index = ok (.Ok (), after) := by
  obtain ⟨skipEq, guard⟩ := extended_guard_dispatch_fields (kind := .taggedTuple) found opcode run
  obtain ⟨subject, readState, readSubject, rest⟩ := LiftLiteral.lift_continue_success guard
  have argAt : ∀ (k : Usize) (a : beam.BeamArg), ins.args.val[k.val]? = some a →
      Slice.index_usize (alloc.vec.Vec.deref ins.args) k = ok a := fun k a h => by
    simp [Slice.index_usize, alloc.vec.Vec.deref, h]
  unfold readGuardArg at readSubject
  rw [argAt 1#usize subjectArg (by simp [args]), bind_ok] at readSubject
  simp only [extendGuard] at rest
  obtain ⟨atom, atomState, atomRun, rest⟩ := LiftLiteral.lift_continue_success rest
  unfold readGuardAtom at atomRun
  rw [argAt 3#usize (.Atom i) (by simp [args]), bind_ok] at atomRun
  obtain ⟨r, globalRun, atomRun⟩ := (bind_eq_ok _ _ _).mp atomRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective atomRun)
  simp only [FnLift.global_atom, lift, bind_ok] at globalRun
  obtain ⟨g, mapped, globalRun⟩ := (bind_eq_ok _ _ _).mp globalRun
  obtain rfl := core.result.Result.Ok.inj (Result.ok_injective globalRun).symm
  obtain ⟨inside, mappedVal⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ mapped
  rw [argAt 2#usize (.Unsigned n) (by simp [args]), bind_ok] at rest
  simp only [BeamcCore.Lift.ssa.lift.uval, bind_ok, lift] at rest
  unfold LiftLiteral.finishGuard at rest
  rw [argAt 0#usize failArg (by simp [args]), bind_ok] at rest
  obtain ⟨label, labelAt, rest⟩ := (bind_eq_ok _ _ _).mp rest
  obtain ⟨⟨⟩, next, tested, done⟩ := LiftLiteral.lift_continue_success rest
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  refine ⟨skipEq, subject, readState, _, label, readSubject, ?_, labelAt, tested⟩
  rw [List.getElem?_eq_getElem (by simpa [BeamcProofs.Ssa.cast_usize] using inside)]
  simpa [BeamcProofs.Ssa.cast_usize] using mappedVal.symm

/-- The linked `is_tagged_tuple` row: the raw-Boolean `taggedTuple` test on the subject. -/
theorem tagged_body {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {cond subject : ssa.ValId}
    {arity atom : U32} {instruction : ssa.SsaInstr}
    (made : ssa.lift.result_primitive cond (.IsTaggedTuple arity atom) (LiftGuard.singletonArgument subject) none =
      ok instruction)
    (condType : f.val_types.val[cond.val]? = some .Bool) :
    LiftSsaExt.instr names f base entry instruction link =
      some (.primitive (.test (.typeTest (.taggedTuple arity.val atom.val)) false)
        [CoreToFullSsa.operand entry subject] [CoreToFullSsa.slot entry cond] none) := by
  obtain ⟨dsts, rfl, outputs⟩ := LiftControl.result_primitive_spec made
  simp [LiftSsaExt.instr, LiftSsaExt.callEdge, primitiveBlock, CoreToFullSsa.instr, CoreToFullSsa.prim,
    LiftSsaExt.testPrim, LiftSsaExt.boolRep, outputs, condType, continuation_none, singletonArgument_values]

/-- **M1: `is_tagged_tuple` (159) at a frame placement, both arms closed.** The source's
`typeTest (.taggedTuple n tag)` on the subject and the linked raw-Boolean test agree: the lifter's
arity is `n` (it fits `u32`, `arityFits`) and its tag is the module atom's global id, the source's
`tag` (`LiftAtomSite.constAtoms`). -/
theorem is_tagged_tuple_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} {failArg subjectArg : beam.BeamArg} {n : U64} {i : U32}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode = 159#u16)
    (args : ins.args.val = [failArg, subjectArg, .Unsigned n, .Atom i])
    (arityFits : n.val < 2 ^ 32)
    (linked : LiftReadPrefix.ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (range : LiftReadPrefix.ArgInRange site.state subjectArg)
    {src : FullBeam.Src} {value : FullVal} {tag : Nat} {passes : Bool} {failure : Nat}
    (decoded : site.context.src subjectArg = some src) (read : src.read s.frame.regs = some value)
    (tagged : site.context.atom (.Atom i) = some tag)
    (fetched : source.fetch s.frame.point =
      some (.reference (.exec (.typeTest (.taggedTuple n.val tag)) [src] [] (some failure))))
    (checked : (BeamcProofs.Spec.TypeTest.taggedTuple n.val tag).check [value] = some passes)
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (argsRead : LiftHopGeneric.EdgeArgsRead)
    {real : LiftHopGeneric.RealLift core} (setting : LiftHopGeneric.Setting runtime core real program source)
    (codeFits : LiftHopGeneric.F0CodeFits real)
    {label : U32} (labelOf : ssa.lift.label_of failArg = ok label)
    (failPc : site.context.pc label.val = some failure) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨rowsFit, typesKept, litsKept, valuesFit⟩ := LiftB0Test.dispatch_bounds site fits stopAt within dispatch
  obtain ⟨skipZero, subject, readState, atom, label', readRun, mapped, labelAt, tested⟩ :=
    tagged_dispatch found opcode args dispatch
  have labelIs : label' = label := Result.ok_injective (labelAt.symm.trans labelOf)
  subst label'
  -- the arity and the tag agree with the source's
  have arityEq : (UScalar.cast .U32 n).val = n.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simpa [UScalarTy.U32_numBits_eq] using arityFits)
  have tagEq : atom.val = tag := by
    have linkedAtom := LiftAtomSite.constAtoms runtime core real program source s.frame t.frame setting site
      i.val atom mapped
    simp only [Frontend.Context.atom] at tagged
    exact Option.some.inj (linkedAtom.symm.trans tagged)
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
  have listed : ∀ (st : FnLift) (e0 : Eff), FnLift.effect_of st site.lifted.input site.bytecode = ok (.Ok e0) →
      label ∈ e0.edges.val := fun st e0 run => tagged_edges found opcode run (by simp [args]) labelOf
  have siteOther : LiftEffectFields.handlerOpcode ins.opcode = false := by rw [opcode]; decide
  have siteBif : LiftBifFields.bifOpcode ins.opcode = false := by rw [opcode]; decide
  have afterRegs : after.regs = site.state.regs := regsAfter.trans regs
  have afterHstack : after.hstack = site.state.hstack :=
    hstackAfter.trans (testedHstack.trans first.fields.2.2.2.2.1)
  have condType : site.fn.val_types.val[cond.val]? = some .Bool :=
    LiftMixed.types_kept_of_prefix typesKept cond .Bool (by rw [afterTypes, condNum]; simp)
  have lowers : ∀ body, program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val instruction
      (CoreToFullSsa.programLink core funIndex) = some body →
      body = .primitive (.test (.typeTest (.taggedTuple n.val tag)) false)
        [CoreToFullSsa.operand site.entry.params.val subject] [CoreToFullSsa.slot site.entry.params.val cond] none := by
    intro body lowered
    cases program with
    | reference old =>
      exfalso
      obtain ⟨dsts, rfl, _⟩ := LiftControl.result_primitive_spec made
      simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
    | extended tables code =>
      simp only [LiftSsaExt.Program.lowerInstr] at lowered
      rw [tagged_body made condType, arityEq, tagEq] at lowered
      exact (Option.some.inj lowered).symm
  exact LiftB0Arms.guard_arms site projected unique fits stopAt within found siteOther siteBif dispatch skipZero
    nextPc argsRead setting codeFits named' numbered' present (LiftB0Arms.edge_args_congr regs params edge)
    listed failPc readPrefix done (fun a small => grows.kept a small) first.types.length_le condNum appended
    noEdge closedAt contVal moved contAt contEmpty afterRegs afterHstack
    (LiftB0Arms.extended_row lowers) (by simp [subjectRead])
    (LiftB0TypeTests.type_test_eval runtime _ _ checked)
    (LiftB0TypeTests.type_test_source_step runtime source s fetched read checked)

end BeamcProofs.Top.LiftB0TaggedTuple
