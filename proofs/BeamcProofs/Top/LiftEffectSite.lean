import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftRecordFamily

/-! # A labelled primitive without a result (F5: `bs_skip_utf*`) -/

namespace BeamcProofs.Top.LiftEffectSite

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftExecOutcome
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim.BeamToSsa.LiftSelectEdges
open BeamcProofs.Top.LiftRecordFamily (OutcomeAgree)

variable {World : Type}

/-- The cases of an agreement on no result. -/
theorem _root_.BeamcProofs.Top.LiftRecordFamily.OutcomeAgree.cases_zero {left right : PrimOutcome World}
    (agree : OutcomeAgree 0 left right) :
    (∃ p q, left = .values [] p [] ∧ right = .values [] q [] ∧
      ({ p with reds := 0 } : Process World) = { q with reds := 0 }) ∨
    (∃ exc p q, left = .failed exc p [] ∧ right = .failed exc q [] ∧
      ({ p with reds := 0 } : Process World) = { q with reds := 0 }) ∨ left = .malformed := by
  cases agree with
  | values results p q len same =>
    obtain rfl := List.length_eq_zero_iff.mp len
    exact .inl ⟨p, q, rfl, rfl, same⟩
  | failed exc p q same => exact .inr (.inl ⟨exc, p, q, rfl, rfl, same⟩)
  | malformed => exact .inr (.inr rfl)

/-- **A primitive without a result, with a nonzero failure label, at a frame placement**
(`bs_skip_utf*`). As `LiftRecordFamily.label_prim_site_process`, but the lifter emits the row with
`prim0` and writes no register: the source and target registers stay as the operand read left them. -/
theorem label_effect_site (argsRead : EdgeArgsRead)
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (siteOther : LiftEffectFields.handlerOpcode ins.opcode = false)
    (siteBif : LiftBifFields.bifOpcode ins.opcode = false)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (skipZero : skip = 0#usize)
    {label : U32} (nonzero : label ≠ 0#u32)
    (listed : ∀ (st : FnLift) (e0 : BeamcCore.Lift.ssa.lift.Eff),
      FnLift.effect_of st site.lifted.input site.bytecode = ok (.Ok e0) → label ∈ e0.edges.val)
    (notTry : LabelNotTry site label) -- `LABEL-NOT-TRY` (LIFTHOP_OPEN, switch-gate)
    {readState : FnLift} (mono : LiftReadPrefix.Mono site.current site.state readState)
    (growsRead : LiftEmissionGrowth.Grows site.state readState)
    (labelsR : readState.label_block = site.state.label_block)
    (tables : LiftEmissionEffects.effectTable readState = LiftEmissionEffects.effectTable site.state)
    {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId}
    (body : LiftLiteral.continueLift (FnLift.fail_edge readState site.lifted.input (.Label label) site.bytecode)
      (fun edge ready => do
        let next ← FnLift.prim0 ready op args edge
        ok (.Ok (), next)) = ok (.Ok (), after))
    {sop : Prim}
    (lowerLabel : ∀ (dsts : alloc.vec.Vec ssa.ValId) (new : U32) (row : ssa.SsaBlock) (rowBody : LiftSsaExt.Block),
      site.fn.blocks.val[new.val]? = some row → row.params.val = [] →
      LiftSsaExt.exceptionTarget site.fn site.base new = none →
      program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val
        (.Prim dsts op args (some new)) (CoreToFullSsa.programLink core real.funTable) = some rowBody →
      rowBody = .reference (.prim ⟨sop, args.val.map (CoreToFullSsa.operand site.entry.params.val),
          dsts.val.map (CoreToFullSsa.slot site.entry.params.val),
          some (CoreToFullSsa.blockPc site.fn site.base new.val)⟩))
    {srcs : List FullBeam.Src} {values : List FullVal} {pc : Nat}
    (failPc : site.context.pc label.val = some pc)
    (fetched : source.fetch s.frame.point = some (.reference (.exec sop srcs [] (some pc))))
    (srcsRead : srcs.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (agrees : ∀ q : Process World, { s.process with reds := 0 } = { q with reds := 0 } →
      OutcomeAgree 0 (sop.eval runtime s.currentModule s.process values) (sop.eval runtime s.currentModule q values))
    (reads : ∀ readRow, readState.blocks.val[site.current.val]? = some readRow →
      readRow.instrs.val <+: site.original.instrs.val →
      readState.val_types.val <+: site.fn.val_types.val →
      readState.new_lits.val <+: site.lifted.emitted.new_lits.val →
      ∃ ready events, LiftBranchTrace.Prefix runtime program t ready events ∧
        LiftReadPrefix.ReadDone site readState readRow ready ∧
        (args.val.map (CoreToFullSsa.operand site.entry.params.val)).mapM
          (FullSsa.Operand.read ready.frame.regs) = some values ∧
        ∀ a : ssa.ValId, a.val < site.state.val_types.val.length →
          ready.frame.regs (CoreToFullSsa.slot site.entry.params.val a) =
            t.frame.regs (CoreToFullSsa.slot site.entry.params.val a))
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    (safe : sop.eval runtime s.currentModule s.process values ≠ .malformed) :
    ExecOutcome runtime source program core s t := by
  have fits := site.lifted.rows
  have none32 : ssa.verify.NONE.val < 2 ^ 32 := by with_unfolding_all decide
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  -- the lifter's steps: the trampoline, the primitive
  obtain ⟨edge, post, failRun, rest⟩ := LiftLiteral.lift_continue_success body
  obtain ⟨failBlock, rfl, trampRun⟩ := LiftB0BifTrampoline.fail_edge_label nonzero failRun
  obtain ⟨final, primRun, finished⟩ := (bind_eq_ok _ _ _).mp rest
  obtain ⟨_, finalEq⟩ := Prod.mk.inj (Result.ok_injective finished)
  subst final
  unfold FnLift.prim0 at primRun
  simp only [ssa.lift.effect_primitive, bind_ok] at primRun
  have emitRun : FnLift.emit post (.Prim (alloc.vec.Vec.new ssa.ValId) op args (some failBlock)) = ok after := primRun
  generalize dstsEq : alloc.vec.Vec.new ssa.ValId = dsts at emitRun
  have dstsVal : dsts.val = [] := by rw [← dstsEq]; rfl
  -- the states along the dispatch
  obtain ⟨regsR, layR, curR, bendR, hstackR, litBaseR⟩ := mono.fields
  have readyActive : readState.cur = some site.current := curR.trans site.active
  obtain ⟨rowF, rowAtF, grownF⟩ := mono.row _ site.prefixAt
  have preRows : site.state.blocks.val.length ≤ readState.blocks.val.length := growsRead.rows.length_le
  have rowsFinal := LiftB0BifCaught.dispatch_rows_le site stopAt within dispatch
  have trampGrow := LiftMixed.trampoline_rows_grow trampRun
  obtain ⟨emitShape, emitBlocks⟩ := LiftLiteral.emit_fields emitRun
  have emitLen : after.blocks.val.length = post.blocks.val.length := by
    revert emitBlocks
    cases post.cur with
    | none => intro h; rw [h]
    | some c => rintro ⟨_, _, _, h, _⟩; rw [h, List.length_set]
  have readyFits : readState.blocks.val.length < 2 ^ 32 := by omega
  obtain ⟨dest, id, edgeArgs, namedPre, numberedPre, present, edgePre, failVal, postShape, trow, postRows,
    trowParams, trowInstrs, trowTerm⟩ := LiftMixed.trampoline_shape trampRun readyFits
  have postActive : post.cur = some site.current := by rw [postShape]; exact readyActive
  rw [postActive] at emitBlocks
  obtain ⟨rowA, instrs, rowAAt, afterBlocks, instrsVal⟩ := emitBlocks
  have readInside := (List.getElem?_eq_some_iff.mp rowAtF).1
  have postRowAt : post.blocks.val[site.current.val]? = some rowF := by
    rw [postRows, List.getElem?_append_left readInside]; exact rowAtF
  have rowSame : rowA = rowF := by
    rw [postRowAt] at rowAAt
    exact (Option.some.inj rowAAt).symm
  subst rowA
  have nextAt : after.blocks.val[site.current.val]? = some { rowF with instrs } := by
    rw [afterBlocks, List.getElem?_set_self (by rw [postRows]; simp; omega)]
  have afterActive : after.cur = some site.current := by
    rw [emitShape]; exact postActive
  -- the row the dispatch leaves is a prefix of the placed row
  obtain ⟨next, nextWidth, afterEmission⟩ :=
    site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  have retainedRows := site.lifted.emitsIn_retained afterEmission
  obtain ⟨finalRow, finalAt, _, finalGrows⟩ := retainedRows.1 _ _ nextAt
  obtain rfl := Option.some.inj (finalAt.symm.trans site.originalAt)
  have rowShape : instrs.val = rowF.instrs.val ++ [.Prim dsts op args (some failBlock)] := instrsVal
  have laterF : rowF.instrs.val <+: site.original.instrs.val := by
    have := finalGrows
    change instrs.val <+: _ at this
    rw [rowShape] at this
    exact (List.prefix_append _ _).trans this
  have primAt : site.original.instrs.val[rowF.instrs.val.length]? =
      some (.Prim dsts op args (some failBlock)) := by
    obtain ⟨tail, whole⟩ := finalGrows
    change instrs.val ++ tail = _ at whole
    rw [← whole, rowShape, List.append_assoc]
    simp
  -- value types and literals
  obtain ⟨rowsFit, typesKept, litsKept, valuesFit⟩ := LiftB0Test.dispatch_bounds site fits stopAt within dispatch
  have postTypes : post.val_types = readState.val_types := by rw [postShape]
  have postLits : post.new_lits = readState.new_lits := by rw [postShape]
  have afterTypes : after.val_types = post.val_types := by rw [emitShape]
  have afterLits : after.new_lits = post.new_lits := by rw [emitShape]
  have typesF : readState.val_types.val <+: site.fn.val_types.val := by
    rw [← postTypes, ← afterTypes]; exact typesKept
  have litsF : readState.new_lits.val <+: site.lifted.emitted.new_lits.val := by
    rw [← postLits, ← afterLits]; exact litsKept
  -- the frame fields the reads keep
  have preParams : readState.param_regs = site.state.param_regs := congrArg (fun x => x.2.2.2.2.1) tables
  have preNumbers : readState.ssa_of = site.state.ssa_of := congrArg (fun x => x.2.2.2.2.2.1) tables
  -- the operand reads
  obtain ⟨ready, events, setup, done, targetRead, readKept⟩ := reads rowF rowAtF laterF typesF litsF
  -- the trampoline and the label it lands on
  have member := placement_module_mem setting site
  have width := site.bstart_width (codeFits _ member)
  obtain ⟨st0, entered⟩ := placementEntered core site
  have listedFinal := listed_final_of_listed site width entered stopAt within found siteBif listed
  have failNe : site.current.val ≠ failBlock.val := by
    have := (List.getElem?_eq_some_iff.mp rowAtF).1
    omega
  have postAfter : post.blocks.val.length ≤ after.blocks.val.length := by
    omega
  have closedRow : after.blocks.val[failBlock.val]? = post.blocks.val[failBlock.val]? := by
    rw [afterBlocks, List.getElem?_set_ne failNe]
  have away : after.cur ≠ some failBlock := by
    rw [afterActive]
    intro same
    exact failNe (congrArg UScalar.val (Option.some.inj same))
  have edgeOf : ssa.verify.instr_edge (.Prim dsts op args (some failBlock)) = ok (some failBlock) := rfl
  have failEdge := site.instr_edge_successor primAt edgeOf
  obtain ⟨pc', dense, landing, count, pcAt, rankDense, ⟨trowE, trowAt, _⟩, reachedT, ⟨rowD, rowDAt, rowDParams⟩,
    plainOf, landingPath, pending⟩ := trampoline_landing argsRead setting codeFits site stopAt within
      found siteOther listedFinal regsR preParams preNumbers labelsR preRows trampRun dispatch postAfter
      closedRow away failEdge ready.frame.regs readKept
  obtain rfl := Option.some.inj (pcAt.symm.trans failPc)
  -- the primitive at the read point
  have grown := done.grows.length_le
  obtain ⟨ids, updated, new, rowBody, step, newAt, newRank, lowered, atCode⟩ :=
    site.fetch_edge_instruction setting.links (LiftSsaExt.module_function_at_of_callee unique site.linked) fits
      (i := rowF.instrs.val.length - site.prefixRow.instrs.val.length)
      (by rw [Nat.add_sub_cancel' grown]; exact primAt) trowAt reachedT
  have updatedEq := LiftMixed.set_instr_edge_prim step (new := new) (by simpa using newAt)
  subst updatedEq
  have newDense : new = dense := UScalar.eq_of_val_eq (by rw [newRank, rankDense])
  subst newDense
  obtain rfl := lowerLabel dsts new rowD rowBody rowDAt rowDParams (plainOf notTry) lowered
  have writes : dsts.val.map (CoreToFullSsa.slot site.entry.params.val) = [] := by rw [dstsVal]; rfl
  have readyAt : program.fetch ready.frame.point = some (.reference (.prim ⟨sop,
      args.val.map (CoreToFullSsa.operand site.entry.params.val), dsts.val.map (CoreToFullSsa.slot site.entry.params.val),
      some (CoreToFullSsa.blockPc site.fn site.base new.val)⟩)) := by
    rw [done.point]; exact atCode
  have sameModule : s.currentModule = ready.currentModule := by
    show s.frame.point.modAtom = ready.frame.point.modAtom
    rw [done.point, site.sourceMod, site.functionMod, site.targetPc]
  have processReady : { s.process with reds := 0 } = { ready.process with reds := 0 } := by
    rw [process, setup.process]
  have agreed := agrees ready.process processReady
  have evalT : (LiftSsaExt.Primitive.reference sop).eval runtime ready.currentModule ready.process values =
      sop.eval runtime s.currentModule ready.process values := by
    simp only [LiftSsaExt.Primitive.eval]
    rw [← sameModule]
  rcases agreed.cases_zero with ⟨p, q, outcome, targetOutcome, processOut⟩ |
    ⟨exc, p, q, outcome, targetOutcome, processOut⟩ | outcome
  · -- the primitive returns: no destination
    rw [targetOutcome] at evalT
    have layoutA : after.lay = readState.lay := by rw [emitShape]; change post.lay = _; rw [postShape]
    have regsA : after.regs = readState.regs := by rw [emitShape]; change post.regs = _; rw [postShape]
    have stackA : after.hstack = site.state.hstack := by
      rw [emitShape]; change post.hstack = _; rw [postShape]; exact hstackR
    have targetPcA : ready.advance.frame.point =
        { t.frame.point with pc := t.frame.point.pc +
          (({ rowF with instrs } : ssa.SsaBlock).instrs.val.length - site.prefixRow.instrs.val.length) } := by
      have lenN : ({ rowF with instrs } : ssa.SsaBlock).instrs.val.length = rowF.instrs.val.length + 1 := by
        change instrs.val.length = _; rw [rowShape]; simp
      show { ready.frame.point with pc := ready.frame.point.pc + 1 } = _
      rw [done.point, lenN]
      simp only
      congr 1
      omega
    have handlersReady : FrameHandlersAgree site.context site.state s.frame ready.frame :=
      LiftB0MapSite.handlers_of_same site.handlers done.handlersTarget.1 done.handlersTarget.2
    have sizedA : LiftFrame.RegistersSized after := by
      have w := site.registerWidth
      unfold LiftFrame.RegistersSized at w ⊢
      rw [regsA, layoutA, regsR, layR]; exact w
    have resume : FrameSite core (s.advance.withRegs s.frame.regs).frame (ready.advance.withRegs ready.frame.regs).frame :=
      ⟨site.advance stopAt within dispatch nextWidth afterActive nextAt (by rw [nextWidth, skipZero]; exact nextPc)
        rfl targetPcA (done.registers.transport (by rw [regsA]) layoutA) sizedA
        (LiftPrimDispatchSites.handlers_advance handlersReady stackA)⟩
    exact .ofValues fetched srcsRead outcome rfl ⟨_, .placed site (.fallibleValues fetched srcsRead outcome rfl setup readyAt
      (.inl ⟨_, .reference _ _ _ _⟩) targetRead evalT rfl processOut
      (by simp [FullSsa.bindResults, writes]) resume)⟩
  · -- the primitive fails: the fail label
    rw [targetOutcome] at evalT
    let failPoint : Point := ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base new.val⟩
    have frameEq : (ready.atPc (CoreToFullSsa.blockPc site.fn site.base new.val)).frame =
        { t.frame with point := failPoint, regs := ready.frame.regs } := by
      have modEq : ready.frame.point.modAtom = site.fn.mod_atom.val := by rw [done.point, site.targetPc]
      obtain ⟨hh, hc⟩ := done.handlersTarget
      simp only [State.atPc]
      revert hh hc modEq
      generalize ready.frame = rf
      intro hh hc modEq
      obtain ⟨⟨m, q⟩, r, h, c⟩ := rf
      simp only at hh hc modEq
      subst hh hc modEq
      rfl
    exact .ofJump fetched srcsRead outcome ⟨_, .placed site (.fallibleJump fetched srcsRead outcome setup readyAt
      (.reference _ _ _ _) targetRead evalT rfl processOut (frameEq ▸ landingPath) (.inr pending))⟩
  · exact absurd outcome safe

end BeamcProofs.Top.LiftEffectSite
