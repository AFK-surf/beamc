import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftRecordFamily

/-! # A primitive without a result (F5: `bs_skip_utf*`, `bs_skip_bits2`)

The source runs `sop` and the target `top`, two primitives that evaluate alike (`evals`): a skip of a computed width
is the extended `bsSkipInteger` in the target.

* `label_effect_site`: a nonzero failure label;
* `handler_effect_site`: the failure label `0`, where a failure raises.
-/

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
open BeamcProofs.Top.LiftFloatSites (set_instr_edge_prim_none set_instr_edge_prim_some)
open private exception_edge_fields from BeamcProofs.Sim.BeamToSsa.LiftDirectCallSites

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
(`bs_skip_utf*`, `bs_skip_bits2`). As `LiftRecordFamily.label_prim_site_process`, but the lifter emits the row with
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
    (notTry : LabelNotTry site label) -- `LABEL-NOT-TRY`: `site_label_not_try`
    {readState : FnLift} (mono : LiftReadPrefix.Mono site.current site.state readState)
    (growsRead : LiftEmissionGrowth.Grows site.state readState)
    (labelsR : readState.label_block = site.state.label_block)
    (tables : LiftEmissionEffects.effectTable readState = LiftEmissionEffects.effectTable site.state)
    {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId}
    (body : LiftLiteral.continueLift (FnLift.fail_edge readState site.lifted.input (.Label label) site.bytecode)
      (fun edge ready => do
        let next ← FnLift.prim0 ready op args edge
        ok (.Ok (), next)) = ok (.Ok (), after))
    {sop : Prim} {top : LiftSsaExt.Primitive}
    (lowerLabel : ∀ (dsts : alloc.vec.Vec ssa.ValId) (new : U32) (row : ssa.SsaBlock) (rowBody : LiftSsaExt.Block),
      site.fn.blocks.val[new.val]? = some row → row.params.val = [] →
      LiftSsaExt.exceptionTarget site.fn site.base new = none →
      program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val
        (.Prim dsts op args (some new)) (CoreToFullSsa.programLink core real.funTable) = some rowBody →
      LiftSsaExt.PrimitiveBlock top (args.val.map (CoreToFullSsa.operand site.entry.params.val))
        (dsts.val.map (CoreToFullSsa.slot site.entry.params.val))
        (some (CoreToFullSsa.blockPc site.fn site.base new.val)) rowBody)
    {srcs : List FullBeam.Src} {values : List FullVal} {pc : Nat}
    (failPc : site.context.pc label.val = some pc)
    (fetched : source.fetch s.frame.point = some (.reference (.exec sop srcs [] (some pc))))
    (srcsRead : srcs.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (evals : ∀ q : Process World,
      top.eval runtime s.currentModule q values = sop.eval runtime s.currentModule q values)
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
  have shape := lowerLabel dsts new rowD rowBody rowDAt rowDParams (plainOf notTry) lowered
  have writes : dsts.val.map (CoreToFullSsa.slot site.entry.params.val) = [] := by rw [dstsVal]; rfl
  have readyAt : program.fetch ready.frame.point = some rowBody := by
    rw [done.point]; exact atCode
  have sameModule : s.currentModule = ready.currentModule := by
    show s.frame.point.modAtom = ready.frame.point.modAtom
    rw [done.point, site.sourceMod, site.functionMod, site.targetPc]
  have processReady : { s.process with reds := 0 } = { ready.process with reds := 0 } := by
    rw [process, setup.process]
  have agreed := agrees ready.process processReady
  have evalT : top.eval runtime ready.currentModule ready.process values =
      sop.eval runtime s.currentModule ready.process values := by
    rw [← sameModule]; exact evals _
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
    have resume : FrameSite core (s.advance.withRegs s.frame.regs).frame
        (ready.advance.withRegs ready.frame.regs).frame :=
      ⟨site.advance stopAt within dispatch nextWidth afterActive nextAt (by rw [nextWidth, skipZero]; exact nextPc)
        rfl targetPcA (done.registers.transport (by rw [regsA]) layoutA) sizedA
        (LiftPrimDispatchSites.handlers_advance handlersReady stackA)⟩
    exact .ofValues fetched srcsRead outcome rfl ⟨_, .placed site (.fallibleValues fetched srcsRead outcome rfl setup readyAt
      (.inl ⟨_, shape⟩) targetRead evalT rfl processOut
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
      shape targetRead evalT rfl processOut (frameEq ▸ landingPath) (.inr pending))⟩
  · exact absurd outcome safe

/-- **A primitive without a result, with the failure label `0`, at a frame placement** (`bs_skip_bits2`). As
`LiftRecordFamily.handler_prim_site_process`, but the lifter emits the row with `prim0` and writes no register. A
failure raises: with no handler it leaves the frame, under a handler it lands there. -/
theorem handler_effect_site
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame)
    (uncaught : s.frame.caught = none)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (skipZero : skip = 0#usize)
    {readState : FnLift} (mono : LiftReadPrefix.Mono site.current site.state readState)
    (growsRead : LiftEmissionGrowth.Grows site.state readState)
    (labelsR : readState.label_block = site.state.label_block)
    {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId}
    (body : LiftLiteral.continueLift (FnLift.fail_edge readState site.lifted.input (.Label 0#u32) site.bytecode)
      (fun edge ready => do
        let next ← FnLift.prim0 ready op args edge
        ok (.Ok (), next)) = ok (.Ok (), after))
    {sop : Prim} {top : LiftSsaExt.Primitive}
    (lowerOf : ∀ (dsts : alloc.vec.Vec ssa.ValId) (fail : Option ssa.BlockId) (rowBody : LiftSsaExt.Block),
      program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val
        (.Prim dsts op args fail) (CoreToFullSsa.programLink core real.funTable) = some rowBody →
      (fail = none → LiftSsaExt.PrimitiveBlock top
        (args.val.map (CoreToFullSsa.operand site.entry.params.val))
        (dsts.val.map (CoreToFullSsa.slot site.entry.params.val)) none rowBody) ∧
      (∀ edge handler, fail = some edge → LiftSsaExt.exceptionTarget site.fn site.base edge = some handler →
        rowBody = .caughtPrimitive top
          (args.val.map (CoreToFullSsa.operand site.entry.params.val))
          (dsts.val.map (CoreToFullSsa.slot site.entry.params.val)) handler))
    {srcs : List FullBeam.Src} {values : List FullVal}
    (fetched : source.fetch s.frame.point = some (.reference (.exec sop srcs [] none)))
    (srcsRead : srcs.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (evals : ∀ q : Process World,
      top.eval runtime s.currentModule q values = sop.eval runtime s.currentModule q values)
    (agrees : ∀ q : Process World, { s.process with reds := 0 } = { q with reds := 0 } →
      OutcomeAgree 0 (sop.eval runtime s.currentModule s.process values) (sop.eval runtime s.currentModule q values))
    (failKeeps : ∀ (q : Process World) exc proc trace,
      sop.eval runtime s.currentModule q values = .failed exc proc trace → proc = q)
    (reads : ∀ readRow, readState.blocks.val[site.current.val]? = some readRow →
      readRow.instrs.val <+: site.original.instrs.val →
      readState.val_types.val <+: site.fn.val_types.val →
      readState.new_lits.val <+: site.lifted.emitted.new_lits.val →
      ∃ ready events, LiftBranchTrace.Prefix runtime program t ready events ∧
        LiftReadPrefix.ReadDone site readState readRow ready ∧
        (args.val.map (CoreToFullSsa.operand site.entry.params.val)).mapM
          (FullSsa.Operand.read ready.frame.regs) = some values)
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    (safe : sop.eval runtime s.currentModule s.process values ≠ .malformed) :
    ExecOutcome runtime source program core s t := by
  have projected := setting.links
  have fits := site.lifted.rows
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  obtain ⟨edge, edged, excRun0, rest⟩ := LiftLiteral.lift_continue_success body
  have excRun := LiftB0BifCaught.fail_edge_zero excRun0
  obtain ⟨final, primRun, finished⟩ := (bind_eq_ok _ _ _).mp rest
  obtain ⟨_, finalEq⟩ := Prod.mk.inj (Result.ok_injective finished)
  subst final
  unfold FnLift.prim0 at primRun
  simp only [ssa.lift.effect_primitive, bind_ok] at primRun
  have emitRun : FnLift.emit edged (.Prim (alloc.vec.Vec.new ssa.ValId) op args edge) = ok after := primRun
  generalize dstsEq : alloc.vec.Vec.new ssa.ValId = dsts at emitRun
  have dstsVal : dsts.val = [] := by rw [← dstsEq]; rfl
  -- growth through the dispatch
  have rowsFinal := LiftB0BifCaught.dispatch_rows_le site stopAt within dispatch
  obtain ⟨rowsFit, typesKept, litsKept, valuesFit⟩ := LiftB0Test.dispatch_bounds site fits stopAt within dispatch
  have emittedFits : site.lifted.emitted.blocks.val.length < 2 ^ 32 - 1 := by
    have := fits
    rw [BeamcProofs.Ssa.none_val] at this
    simp [U32.max, U32.numBits] at this
    omega
  have wideOf : ∀ st : FnLift, LiftEmissionGrowth.Names (2 ^ 32) (LiftEmissionGrowth.count st) st.regs.val := by
    intro st _ v _
    have : v.val < 2 ^ 32 := by scalar_tac
    omega
  have heldOf : ∀ st : FnLift, LiftEmissionGrowth.Keeps (2 ^ 32) st st := fun st =>
    ⟨rfl, le_refl _, .refl _, ⟨wideOf st, rfl⟩, rfl, rfl, LiftEmissionGrowth.frozen_refl _, List.prefix_rfl,
      List.prefix_rfl⟩
  have excPost := LiftEmissionGrowth.Worker.exc_edge _ _ _ (heldOf readState) _ excRun
  have emitPost := LiftEmissionGrowth.Worker.emit _ _ excPost.1 _ emitRun
  have readyRows : readState.blocks.val.length < 2 ^ 32 := by
    have r0 := excPost.2.2
    have r2 := emitPost.2.2
    simp only [LiftEmissionGrowth.rows] at r0 r2
    omega
  obtain ⟨edgedShape, typesLe, _, rowsKept, noneIff⟩ := exception_edge_fields excRun readyRows
  obtain ⟨regsR, layR, curR, bendR, hstackR, litBaseR⟩ := mono.fields
  have readyActive : readState.cur = some site.current := curR.trans site.active
  obtain ⟨rowF, rowAtF, grownF⟩ := mono.row _ site.prefixAt
  -- the row
  have edgedCur : edged.cur = some site.current := by rw [edgedShape]; exact readyActive
  obtain ⟨emitShape, emitRow⟩ := LiftLiteral.emit_fields emitRun
  rw [edgedCur] at emitRow
  obtain ⟨rowA, instrsN, rowAAt, afterBlocks, instrsEq⟩ := emitRow
  have rowAEq : rowA = rowF := by
    rw [rowsKept _ _ rowAtF] at rowAAt
    exact (Option.some.inj rowAAt).symm
  subst rowA
  -- the row the dispatch leaves
  let nextRow : ssa.SsaBlock := { rowF with instrs := instrsN }
  have nextAt : after.blocks.val[site.current.val]? = some nextRow := by
    have inside : site.current.val < edged.blocks.val.length := (List.getElem?_eq_some_iff.mp rowAAt).1
    rw [afterBlocks, List.getElem?_set_self inside]
  have afterActive : after.cur = some site.current := by
    rw [emitShape]; exact edgedCur
  have instrsVal : instrsN.val = rowF.instrs.val ++
      [.Prim dsts op args edge] := instrsEq
  -- the row in the retained function
  obtain ⟨next, nextIdx, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  obtain ⟨final, atFinal, _, finalBody⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
  obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
  have located := LiftSsaExt.module_function_at_of_callee unique site.linked
  have grown := grownF.length_le
  have primAt : site.original.instrs.val[site.prefixRow.instrs.val.length +
      (rowF.instrs.val.length - site.prefixRow.instrs.val.length)]? =
      some (.Prim dsts op args edge) := by
    obtain ⟨suffix, complete⟩ := finalBody
    rw [Nat.add_sub_cancel' grown, ← complete]
    change (instrsN.val ++ suffix)[rowF.instrs.val.length]? = _
    rw [instrsVal]
    simp
  have laterF : rowF.instrs.val <+: site.original.instrs.val :=
    (show rowF.instrs.val <+: nextRow.instrs.val by
      change rowF.instrs.val <+: instrsN.val
      rw [instrsVal]; exact List.prefix_append _ _).trans finalBody
  have keptAfter := emitPost.1
  have typesF : readState.val_types.val <+: site.fn.val_types.val :=
    keptAfter.2.2.2.2.2.2.2.1.trans typesKept
  have litsF : readState.new_lits.val <+: site.lifted.emitted.new_lits.val :=
    keptAfter.2.2.2.2.2.2.2.2.trans litsKept
  obtain ⟨ready, events, setup, done, targetRead⟩ := reads rowF rowAtF laterF typesF litsF
  obtain ⟨ids, updated, rowBody, step, keptPrim, lowered, atCode⟩ :=
    LiftB0BifCaught.FramePlacement.installed_at site projected located fits primAt
  -- the source and target primitives, and their outcome
  have sameModule : s.currentModule = ready.currentModule := by
    show s.frame.point.modAtom = ready.frame.point.modAtom
    rw [done.point, site.sourceMod, site.functionMod, site.targetPc]
  have processReady : { s.process with reds := 0 } = { ready.process with reds := 0 } := by
    rw [process, setup.process]
  have writes : dsts.val.map (CoreToFullSsa.slot site.entry.params.val) =
      [] := by rw [dstsVal]; rfl
  have targetAtPc : program.fetch ready.frame.point = some rowBody := by
    rw [done.point]; exact atCode
  have evalT : top.eval runtime ready.currentModule ready.process values =
      sop.eval runtime s.currentModule ready.process values := by
    rw [← sameModule]; exact evals _
  have agreed := (agrees ready.process processReady).cases_zero
  -- a value resumes at the next bytecode
  have layoutA : after.lay = readState.lay := by rw [emitShape]; change edged.lay = _; rw [edgedShape]
  have regsA : after.regs = readState.regs := by rw [emitShape]; change edged.regs = _; rw [edgedShape]
  have stackA : after.hstack = site.state.hstack := by
    rw [emitShape]; change edged.hstack = _; rw [edgedShape]; exact hstackR
  have targetPcA : ready.advance.frame.point =
      { t.frame.point with
        pc := t.frame.point.pc + (nextRow.instrs.val.length - site.prefixRow.instrs.val.length) } := by
    have lenN : nextRow.instrs.val.length = rowF.instrs.val.length + 1 := by
      change instrsN.val.length = _; rw [instrsVal]; simp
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
  have resume : FrameSite core (s.advance.withRegs s.frame.regs).frame
      (ready.advance.withRegs ready.frame.regs).frame :=
    ⟨site.advance stopAt within dispatch nextIdx afterActive nextAt (by rw [nextIdx, skipZero]; exact nextPc)
      rfl targetPcA (done.registers.transport (by rw [regsA]) layoutA) sizedA
      (LiftPrimDispatchSites.handlers_advance handlersReady stackA)⟩
  -- the handler stack decides the edge
  cases edge with
  | none =>
    have emptyStack : site.state.hstack.val = [] := by rw [← hstackR]; exact noneIff.mp rfl
    have sourceClear : s.frame.handlers = [] := by
      have h := site.handlers.1
      rw [uncaught, emptyStack] at h
      simpa using h
    obtain rfl := set_instr_edge_prim_none step
    have shape := (lowerOf _ _ _ lowered).1 rfl
    rw [writes] at shape
    rcases agreed with ⟨p, q, outcome, ran, same⟩ | ⟨exc, p, q, outcome, ran, _⟩ | bad
    · exact .ofValues fetched srcsRead outcome rfl ⟨_, .placed site (.fallibleValues fetched srcsRead outcome rfl
        setup targetAtPc (.inl ⟨none, shape⟩) targetRead (evalT.trans ran) rfl same (by simp [FullSsa.bindResults])
        resume)⟩
    · obtain rfl := failKeeps _ _ _ _ outcome
      obtain rfl := failKeeps _ _ _ _ ran
      exact .raises (LiftBranchTrace.RaiseSource.primitive fetched srcsRead outcome)
        (LiftMixed.RaiseTarget.saved setup sourceClear site.handlers.2.1
          (LiftBranchTrace.RaiseInstruction.primitive targetAtPc shape targetRead (evalT.trans ran)))
    · exact absurd bad safe
  | some old =>
    -- a handler is active
    obtain ⟨handler, outer, sourceHandler⟩ : ∃ handler outer, s.frame.handlers = handler :: outer := by
      cases hs : s.frame.handlers with
      | cons handler outer => exact ⟨handler, outer, rfl⟩
      | nil =>
        exfalso
        have h := site.handlers.1
        rw [uncaught, hs] at h
        have empty : site.state.hstack.val = [] := by
          simpa using (List.forall₂_nil_left_iff.mp h)
        exact absurd (noneIff.mpr (by rw [hstackR]; exact empty)) (by simp)
    obtain ⟨new, rfl⟩ := set_instr_edge_prim_some step
    have growsTail : LiftEmissionGrowth.Grows edged after := LiftEmissionGrowth.grows_of_keeps fun _ held =>
      (LiftEmissionGrowth.Worker.emit _ _ held _ emitRun).1
    have primAtJ : site.original.instrs.val[rowF.instrs.val.length]? =
        some (.Prim dsts op args (some old)) := by
      rw [← Nat.add_sub_cancel' grown]; exact primAt
    have excOp : ExcEdgeOp site (site.offset + (rowF.instrs.val.length - site.prefixRow.instrs.val.length)) :=
      ⟨readState, edged, after, site.bytecode, site.block, next, old, rowF.instrs.val.length, _, excRun,
        growsRead, regsR, hstackR, labelsR, readyActive, growsTail, emission, primAtJ, rfl,
        by rw [site.offsetEq]; omega⟩
    obtain ⟨target, caught, -, meet⟩ := exc_edge_row_meets setting codeFits site excOp keptPrim (edge := new) rfl
      sourceHandler (tgt := ready.frame)
      (by have moved := congrArg Point.modAtom done.point; exact moved) done.startRegisters
    have rowEq := (lowerOf _ _ _ lowered).2 new target rfl caught
    rw [writes] at rowEq
    have caughtAt : program.fetch ready.frame.point = some (.caughtPrimitive top
        (args.val.map (CoreToFullSsa.operand site.entry.params.val))
        [] target) := by
      rw [targetAtPc, rowEq]
    rcases agreed with ⟨p, q, outcome, ran, same⟩ | ⟨exc, p, q, outcome, ran, _⟩ | bad
    · exact .ofValues fetched srcsRead outcome rfl ⟨_, .placed site (.fallibleValues fetched srcsRead outcome rfl
        setup caughtAt (.inr ⟨target, rfl⟩) targetRead (evalT.trans ran) rfl same (by simp [FullSsa.bindResults])
        resume)⟩
    · obtain rfl := failKeeps _ _ _ _ outcome
      obtain rfl := failKeeps _ _ _ _ ran
      exact .raises (LiftBranchTrace.RaiseSource.primitive fetched srcsRead outcome)
        (LiftMixed.RaiseTarget.current setup sourceHandler site.handlers.2.1
          (LiftBranchTrace.RaiseInstruction.caught caughtAt targetRead (evalT.trans ran)) meet)
    · exact absurd bad safe

end BeamcProofs.Top.LiftEffectSite
