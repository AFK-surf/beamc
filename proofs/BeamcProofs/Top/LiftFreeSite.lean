import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftEffectSite

/-! # A primitive row without a failure edge (F5: `bs_get_tail`, `bs_get_position`, `bs_set_position`, `no_fail`)

For these instructions the lifter emits the row with no edge, also under a handler. The source primitive returns
whenever it is defined (another operand is `.malformed`), so the row never fails and the handler stack plays no part.
The source may name a failure label (`bs_get_binary2` with the size `all` and the unit 1): it is not taken.

* `free_prim_site`: one destination register;
* `free_effect_site`: no destination.
-/

namespace BeamcProofs.Top.LiftFreeSite

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftExecOutcome
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

set_option maxHeartbeats 1000000

variable {World : Type}

/-- A register write changes the register map alone. -/
theorem write_shape {state next : FnLift} {input : LiftInput} {a : beam.BeamArg} {v : ssa.ValId} {index : Usize}
    (run : FnLift.write state input a v index = ok (.Ok (), next)) : next = { state with regs := next.regs } := by
  unfold FnLift.write at run
  obtain ⟨o, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases o with
  | none =>
    obtain ⟨_, _, bad⟩ := (bind_eq_ok _ _ _).mp run
    cases (Prod.mk.inj (Result.ok_injective bad)).1
  | some r =>
    simp only [lift, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    rfl

/-- **A primitive with one destination and no failure edge, at a frame placement.** After the operand reads (`reads`,
ending at `readState`) `primitiveWrite` emits the row without an edge and writes `dst`. The source runs `sop`, which
returns (`eval`); the linked row runs `top`, which returns the same (`target`). -/
theorem free_prim_site
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source)
    (site : FramePlacement core s.frame t.frame)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (skipZero : skip = 0#usize)
    {readState : FnLift} (mono : LiftReadPrefix.Mono site.current site.state readState)
    {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId}
    {operands : Slice beam.BeamArg} {destIndex : Usize} {dstArg : beam.BeamArg}
    {dst : LiftFrame.Register} (argD : Slice.index_usize operands destIndex = ok dstArg)
    (names : LiftDstNames.Names dstArg dst)
    (body : LiftLiteral.primitiveWrite readState site.lifted.input operands destIndex op args none site.bytecode =
      ok (.Ok (), after))
    (dstRange : dst.inRange site.state) (aliasFree : dst.unaliased site.state)
    {sop top : Prim}
    (lowerOf : ∀ dsts : alloc.vec.Vec ssa.ValId,
      program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val
        (.Prim dsts op args none) (CoreToFullSsa.programLink core real.funTable) =
      some (.reference (.prim ⟨top, args.val.map (CoreToFullSsa.operand site.entry.params.val),
        dsts.val.map (CoreToFullSsa.slot site.entry.params.val), none⟩)))
    {srcs : List FullBeam.Src} {values : List FullVal} {result : FullVal} {fail : Option Nat} {after' : Process World}
    (fetched : source.fetch s.frame.point = some (.reference (.exec sop srcs [dst.beamSlot] fail)))
    (srcsRead : srcs.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (eval : sop.eval runtime s.currentModule s.process values = .values [result] after' [])
    (target : ∀ q : Process World, { s.process with reds := 0 } = { q with reds := 0 } →
      ∃ q', top.eval runtime s.currentModule q values = .values [result] q' [] ∧
        ({ after' with reds := 0 } : Process World) = { q' with reds := 0 })
    (reads : ∀ readRow, readState.blocks.val[site.current.val]? = some readRow →
      readRow.instrs.val <+: site.original.instrs.val →
      readState.val_types.val <+: site.fn.val_types.val →
      readState.new_lits.val <+: site.lifted.emitted.new_lits.val →
      ∃ ready events, LiftBranchTrace.Prefix runtime program t ready events ∧
        LiftReadPrefix.ReadDone site readState readRow ready ∧
        (args.val.map (CoreToFullSsa.operand site.entry.params.val)).mapM
          (FullSsa.Operand.read ready.frame.regs) = some values)
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 }) :
    ExecOutcome runtime source program core s t := by
  have projected := setting.links
  have fits := site.lifted.rows
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  -- the parts of the emission
  unfold LiftLiteral.primitiveWrite at body
  obtain ⟨⟨d, emitted⟩, primRun, body⟩ := (bind_eq_ok _ _ _).mp body
  unfold LiftLiteral.writeResult at body
  simp only [argD, bind_ok] at body
  unfold LiftLiteral.writeOperand at body
  obtain ⟨⟨⟩, final, writeRun, finished⟩ := LiftLiteral.lift_continue_success body
  obtain ⟨_, finalEq⟩ := Prod.mk.inj (Result.ok_injective finished)
  subst final
  have writeKept := write_shape writeRun
  rw [names.write] at writeRun
  obtain ⟨rowsFit, typesKept, litsKept, valuesFit⟩ := LiftB0Test.dispatch_bounds site fits stopAt within dispatch
  have afterTypes : after.val_types.val = readState.val_types.val ++ [.Term] :=
    (congrArg (fun st : FnLift => st.val_types.val) writeKept).trans (LiftB0Test.prim1_types primRun)
  have readFits : readState.val_types.val.length < 2 ^ 32 := by
    have bound := valuesFit
    rw [afterTypes, List.length_append, List.length_singleton] at bound
    omega
  obtain ⟨regsR, layR, curR, bendR, hstackR, litBaseR⟩ := mono.fields
  have readyActive : readState.cur = some site.current := curR.trans site.active
  obtain ⟨rowF, rowAtF, grownF⟩ := mono.row _ site.prefixAt
  obtain ⟨instruction, instrsN, made, emittedEq, _, dVal, emittedBlocks, instrsVal⟩ :=
    LiftB0Test.prim1_shape primRun readFits readyActive rowAtF
  obtain ⟨dsts, rfl, dstsVal⟩ := LiftControl.result_primitive_spec made
  have emittedLay : emitted.lay = site.state.lay :=
    (congrArg (fun st : FnLift => st.lay) emittedEq).trans layR
  have emittedRegs : emitted.regs = site.state.regs :=
    (congrArg (fun st : FnLift => st.regs) emittedEq).trans regsR
  have emittedHstack : emitted.hstack = site.state.hstack :=
    (congrArg (fun st : FnLift => st.hstack) emittedEq).trans hstackR
  have emittedLits : emitted.new_lits = readState.new_lits :=
    congrArg (fun st : FnLift => st.new_lits) emittedEq
  have emittedCur : emitted.cur = some site.current :=
    (congrArg (fun st : FnLift => st.cur) emittedEq).trans readyActive
  have sizedE : LiftFrame.RegistersSized emitted := by
    have w := site.registerWidth
    unfold LiftFrame.RegistersSized at w ⊢
    rw [emittedRegs, emittedLay]; exact w
  have dstRangeE : dst.inRange emitted := by
    cases dst <;> simpa only [LiftFrame.Register.inRange, emittedLay] using dstRange
  obtain ⟨_, writeRegs⟩ := LiftF0Sites.write_register dstRangeE sizedE writeRun
  -- the row the dispatch leaves
  let nextRow : ssa.SsaBlock := { rowF with instrs := instrsN }
  have nextAt : after.blocks.val[site.current.val]? = some nextRow := by
    have inside : site.current.val < readState.blocks.val.length := (List.getElem?_eq_some_iff.mp rowAtF).1
    have blocks : after.blocks.val = readState.blocks.val.set site.current.val nextRow :=
      (congrArg (fun st : FnLift => st.blocks.val) writeKept).trans emittedBlocks
    rw [blocks, List.getElem?_set_self inside]
  have afterActive : after.cur = some site.current :=
    (congrArg (fun st : FnLift => st.cur) writeKept).trans emittedCur
  -- the row in the retained function
  obtain ⟨next, nextIdx, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  obtain ⟨final, atFinal, _, finalBody⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
  obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
  have located := LiftSsaExt.module_function_at_of_callee unique site.linked
  have grown := grownF.length_le
  have primAt : site.original.instrs.val[site.prefixRow.instrs.val.length +
      (rowF.instrs.val.length - site.prefixRow.instrs.val.length)]? = some (.Prim dsts op args none) := by
    obtain ⟨suffix, complete⟩ := finalBody
    rw [Nat.add_sub_cancel' grown, ← complete]
    change (instrsN.val ++ suffix)[rowF.instrs.val.length]? = _
    rw [instrsVal]
    simp
  have laterF : rowF.instrs.val <+: site.original.instrs.val :=
    (show rowF.instrs.val <+: nextRow.instrs.val by
      change rowF.instrs.val <+: instrsN.val
      rw [instrsVal]; exact List.prefix_append _ _).trans finalBody
  have typesF : readState.val_types.val <+: site.fn.val_types.val :=
    (show readState.val_types.val <+: after.val_types.val by
      rw [afterTypes]; exact List.prefix_append _ _).trans typesKept
  have litsF : readState.new_lits.val <+: site.lifted.emitted.new_lits.val := by
    have same : after.new_lits = readState.new_lits :=
      (congrArg (fun st : FnLift => st.new_lits) writeKept).trans emittedLits
    rw [← same]; exact litsKept
  obtain ⟨ready, events, setup, done, targetRead⟩ := reads rowF rowAtF laterF typesF litsF
  obtain ⟨rowBody, lowered, atCode⟩ := site.fetch_data_instruction projected located fits primAt rfl
  rw [lowerOf] at lowered
  obtain rfl := Option.some.inj lowered
  -- the target primitive
  have sameModule : s.currentModule = ready.currentModule := by
    show s.frame.point.modAtom = ready.frame.point.modAtom
    rw [done.point, site.sourceMod, site.functionMod, site.targetPc]
  have processReady : { s.process with reds := 0 } = { ready.process with reds := 0 } := by
    rw [process, setup.process]
  obtain ⟨q', ran, same⟩ := target ready.process processReady
  have evalT : (LiftSsaExt.Primitive.reference top).eval runtime ready.currentModule ready.process values =
      .values [result] q' [] := by
    simp only [LiftSsaExt.Primitive.eval]
    rw [← sameModule]; exact ran
  have targetAtPc : program.fetch ready.frame.point =
      some (.reference (.prim ⟨top, args.val.map (CoreToFullSsa.operand site.entry.params.val),
        [CoreToFullSsa.slot site.entry.params.val d], none⟩)) := by
    rw [done.point, atCode, dstsVal]; rfl
  -- a value resumes at the next bytecode
  have layoutA : after.lay = site.state.lay :=
    (congrArg (fun st : FnLift => st.lay) writeKept).trans emittedLay
  have liftSame : dst.liftSlot emitted = dst.liftSlot site.state := by
    cases dst <;> simp only [LiftFrame.Register.liftSlot, emittedLay]
  have writtenRegs : after.regs.val = readState.regs.val.set (dst.liftSlot site.state) (some d) := by
    rw [writeRegs, emittedRegs, liftSame, regsR]
  have stackA : after.hstack = site.state.hstack :=
    (congrArg (fun st : FnLift => st.hstack) writeKept).trans emittedHstack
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
  have resume : FrameSite core
      (s.advance.withRegs (s.frame.regs.write dst.beamSlot result)).frame
      (ready.advance.withRegs (ready.frame.regs.write (CoreToFullSsa.slot site.entry.params.val d) result)).frame :=
    LiftPrimDispatchSites.FramePlacement.prim_write_successor (value := result) site done
      stopAt within dispatch nextIdx afterActive nextAt (by rw [nextIdx, skipZero]; exact nextPc) targetPcA
      dstRange aliasFree layoutA writtenRegs stackA (le_of_eq dVal.symm) handlersReady
  exact .ofValues fetched srcsRead eval rfl ⟨_, .placed site (.fallibleValues fetched srcsRead eval rfl
    setup targetAtPc (.inl ⟨none, .reference _ _ _ _⟩) targetRead evalT rfl same
    (by simp [FullSsa.bindResults]) resume)⟩

/-- **A primitive without a result and without a failure edge, at a frame placement.** As `free_prim_site`, but the
lifter emits the row with `prim0` and writes no register. -/
theorem free_effect_site
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source)
    (site : FramePlacement core s.frame t.frame)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (skipZero : skip = 0#usize)
    {readState : FnLift} (mono : LiftReadPrefix.Mono site.current site.state readState)
    {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId}
    (body : FnLift.prim0 readState op args none = ok after)
    {sop top : Prim}
    (lowerOf : ∀ dsts : alloc.vec.Vec ssa.ValId,
      program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val
        (.Prim dsts op args none) (CoreToFullSsa.programLink core real.funTable) =
      some (.reference (.prim ⟨top, args.val.map (CoreToFullSsa.operand site.entry.params.val),
        dsts.val.map (CoreToFullSsa.slot site.entry.params.val), none⟩)))
    {srcs : List FullBeam.Src} {values : List FullVal} {fail : Option Nat} {after' : Process World}
    (fetched : source.fetch s.frame.point = some (.reference (.exec sop srcs [] fail)))
    (srcsRead : srcs.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (eval : sop.eval runtime s.currentModule s.process values = .values [] after' [])
    (target : ∀ q : Process World, { s.process with reds := 0 } = { q with reds := 0 } →
      ∃ q', top.eval runtime s.currentModule q values = .values [] q' [] ∧
        ({ after' with reds := 0 } : Process World) = { q' with reds := 0 })
    (reads : ∀ readRow, readState.blocks.val[site.current.val]? = some readRow →
      readRow.instrs.val <+: site.original.instrs.val →
      readState.val_types.val <+: site.fn.val_types.val →
      readState.new_lits.val <+: site.lifted.emitted.new_lits.val →
      ∃ ready events, LiftBranchTrace.Prefix runtime program t ready events ∧
        LiftReadPrefix.ReadDone site readState readRow ready ∧
        (args.val.map (CoreToFullSsa.operand site.entry.params.val)).mapM
          (FullSsa.Operand.read ready.frame.regs) = some values)
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 }) :
    ExecOutcome runtime source program core s t := by
  have projected := setting.links
  have fits := site.lifted.rows
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  unfold FnLift.prim0 at body
  simp only [ssa.lift.effect_primitive, bind_ok] at body
  have emitRun : FnLift.emit readState (.Prim (alloc.vec.Vec.new ssa.ValId) op args none) = ok after := body
  generalize dstsEq : alloc.vec.Vec.new ssa.ValId = dsts at emitRun
  have dstsVal : dsts.val = [] := by rw [← dstsEq]; rfl
  obtain ⟨_, typesKept, litsKept, _⟩ := LiftB0Test.dispatch_bounds site fits stopAt within dispatch
  obtain ⟨regsR, layR, curR, bendR, hstackR, litBaseR⟩ := mono.fields
  have readyActive : readState.cur = some site.current := curR.trans site.active
  obtain ⟨rowF, rowAtF, grownF⟩ := mono.row _ site.prefixAt
  obtain ⟨emitShape, emitRow⟩ := LiftLiteral.emit_fields emitRun
  rw [readyActive] at emitRow
  obtain ⟨rowA, instrsN, rowAAt, afterBlocks, instrsVal⟩ := emitRow
  obtain rfl := Option.some.inj (rowAtF.symm.trans rowAAt)
  -- the row the dispatch leaves
  let nextRow : ssa.SsaBlock := { rowF with instrs := instrsN }
  have nextAt : after.blocks.val[site.current.val]? = some nextRow := by
    have inside : site.current.val < readState.blocks.val.length := (List.getElem?_eq_some_iff.mp rowAtF).1
    rw [afterBlocks, List.getElem?_set_self inside]
  have afterActive : after.cur = some site.current :=
    (congrArg (fun st : FnLift => st.cur) emitShape).trans readyActive
  -- the row in the retained function
  obtain ⟨next, nextIdx, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  obtain ⟨final, atFinal, _, finalBody⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
  obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
  have located := LiftSsaExt.module_function_at_of_callee unique site.linked
  have grown := grownF.length_le
  have primAt : site.original.instrs.val[site.prefixRow.instrs.val.length +
      (rowF.instrs.val.length - site.prefixRow.instrs.val.length)]? = some (.Prim dsts op args none) := by
    obtain ⟨suffix, complete⟩ := finalBody
    rw [Nat.add_sub_cancel' grown, ← complete]
    change (instrsN.val ++ suffix)[rowF.instrs.val.length]? = _
    rw [instrsVal]
    simp
  have laterF : rowF.instrs.val <+: site.original.instrs.val :=
    (show rowF.instrs.val <+: nextRow.instrs.val by
      change rowF.instrs.val <+: instrsN.val
      rw [instrsVal]; exact List.prefix_append _ _).trans finalBody
  have typesF : readState.val_types.val <+: site.fn.val_types.val := by
    have same : after.val_types = readState.val_types := congrArg (fun st : FnLift => st.val_types) emitShape
    rw [← same]; exact typesKept
  have litsF : readState.new_lits.val <+: site.lifted.emitted.new_lits.val := by
    have same : after.new_lits = readState.new_lits := congrArg (fun st : FnLift => st.new_lits) emitShape
    rw [← same]; exact litsKept
  obtain ⟨ready, events, setup, done, targetRead⟩ := reads rowF rowAtF laterF typesF litsF
  obtain ⟨rowBody, lowered, atCode⟩ := site.fetch_data_instruction projected located fits primAt rfl
  rw [lowerOf] at lowered
  obtain rfl := Option.some.inj lowered
  -- the target primitive
  have sameModule : s.currentModule = ready.currentModule := by
    show s.frame.point.modAtom = ready.frame.point.modAtom
    rw [done.point, site.sourceMod, site.functionMod, site.targetPc]
  have processReady : { s.process with reds := 0 } = { ready.process with reds := 0 } := by
    rw [process, setup.process]
  obtain ⟨q', ran, same⟩ := target ready.process processReady
  have evalT : (LiftSsaExt.Primitive.reference top).eval runtime ready.currentModule ready.process values =
      .values [] q' [] := by
    simp only [LiftSsaExt.Primitive.eval]
    rw [← sameModule]; exact ran
  have targetAtPc : program.fetch ready.frame.point =
      some (.reference (.prim ⟨top, args.val.map (CoreToFullSsa.operand site.entry.params.val), [], none⟩)) := by
    rw [done.point, atCode, dstsVal]; rfl
  -- the next bytecode
  have layoutA : after.lay = readState.lay := congrArg (fun st : FnLift => st.lay) emitShape
  have regsA : after.regs = readState.regs := congrArg (fun st : FnLift => st.regs) emitShape
  have stackA : after.hstack = site.state.hstack :=
    (congrArg (fun st : FnLift => st.hstack) emitShape).trans hstackR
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
  exact .ofValues fetched srcsRead eval rfl ⟨_, .placed site (.fallibleValues fetched srcsRead eval rfl
    setup targetAtPc (.inl ⟨none, .reference _ _ _ _⟩) targetRead evalT rfl same
    (by simp [FullSsa.bindResults]) resume)⟩

end BeamcProofs.Top.LiftFreeSite
