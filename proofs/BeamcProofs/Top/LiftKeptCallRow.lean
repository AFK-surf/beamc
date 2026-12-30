import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftB0BifCaught
import BeamcProofs.Top.LiftB0FunCalls
import BeamcProofs.Top.LiftCallSites
import BeamcProofs.Top.LiftCalleeTables

/-! # A kept indirect call at a placement (G4 `call`)

The row of a non-tail closure call or `apply`, appended after the rows that read its operands. `kept_call_row` says
what the target fetches there: the plain call when no handler is open, and the caught call with a handler of the
source's active kind when one is; and that a returned value resumes both sides at the next bytecode.

`kept_call_matched` and `kept_call_stop` close the simulation for every callee, whatever the call resolves to.
-/

namespace BeamcProofs.Top.LiftKeptCallRow

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftReachableFrames
open BeamcProofs.Sim.BeamToSsa.LiftIndirect (Callee CallPair)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftFamilySites
open BeamcProofs.Top.LiftB0BifCaught (dispatch_rows_le)

set_option maxHeartbeats 2000000

/-! ## The row -/

/-- **An indirect call row** `mk edge`, whose plain form is linked to the terminator `call`. -/
structure CallRow (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId) (link : CoreToFullSsa.Link)
    (mk : Option ssa.BlockId → ssa.SsaInstr) (call : FullSsa.Term) : Prop where
  plain : ssa.verify.instr_edge (mk none) = ok none
  edge : ∀ e, ssa.verify.instr_edge (mk (some e)) = ok (some e)
  lowered : CoreToFullSsa.instr f base entry (mk none) link = some (.control call)
  unlinked : ∀ e, CoreToFullSsa.instr f base entry (mk (some e)) link = none
  callEdge : ∀ e, CoreToFullSsa.callEdge (mk (some e)) = some (mk none, e)
  moved : ∀ e ids updated, ssa.verify.set_instr_edge (mk (some e)) ids = ok updated →
    ∃ e', updated = mk (some e')

/-- An indirect call row whose edge is a handler landing is linked to the caught call. -/
theorem CallRow.caught {program : LiftSsaExt.Program} {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {mk : Option ssa.BlockId → ssa.SsaInstr}
    {call : FullSsa.Term} (row : CallRow f base entry link mk call) {e : ssa.BlockId}
    {target : LiftSsaExt.ExceptionTarget} {body : LiftSsaExt.Block}
    (landing : LiftSsaExt.exceptionTarget f base e = some target)
    (lowered : program.lowerInstr names f base entry (mk (some e)) link = some body) :
    body = .caughtCall call target := by
  cases program with
  | reference _ => simp [LiftSsaExt.Program.lowerInstr, row.unlinked e] at lowered
  | extended tables code =>
    simp [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, row.callEdge e, landing, row.lowered] at lowered
    exact lowered.symm

/-- The row of a closure call. -/
theorem closureRow {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {d closure : ssa.ValId} {vals : alloc.vec.Vec ssa.ValId} :
    CallRow f base entry link (fun edge => .CallFun d closure vals edge)
      (.callClosure (CoreToFullSsa.operand entry closure) (vals.val.map (CoreToFullSsa.operand entry))
        (.keep (CoreToFullSsa.slot entry d))) where
  plain := rfl
  edge _ := rfl
  lowered := by simp [CoreToFullSsa.instr]
  unlinked _ := by simp [CoreToFullSsa.instr]
  callEdge _ := rfl
  moved e ids updated step := by
    simp only [ssa.verify.set_instr_edge, lift, bind_ok] at step
    obtain ⟨found, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
    exact ⟨found, (Result.ok_injective step).symm⟩

/-- The row of an `apply`. -/
theorem applyRow {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {d m g : ssa.ValId} {vals : alloc.vec.Vec ssa.ValId} :
    CallRow f base entry link (fun edge => .CallApply d m g vals edge)
      (.callApply (CoreToFullSsa.operand entry m) (CoreToFullSsa.operand entry g)
        (vals.val.map (CoreToFullSsa.operand entry)) (.keep (CoreToFullSsa.slot entry d))) where
  plain := rfl
  edge _ := rfl
  lowered := by simp [CoreToFullSsa.instr]
  unlinked _ := by simp [CoreToFullSsa.instr]
  callEdge _ := rfl
  moved e ids updated step := by
    simp only [ssa.verify.set_instr_edge, lift, bind_ok] at step
    obtain ⟨found, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
    exact ⟨found, (Result.ok_injective step).symm⟩

/-! ## Its emission -/

/-- After its edge, a kept call row only grows the lifter's state. -/
theorem emission_grows {state after : FnLift} {input : LiftInput} {row : ssa.SsaInstr}
    (run : CallRowEmission state after input row) : LiftEmissionGrowth.Grows run.exceptional after := by
  refine LiftEmissionGrowth.grows_of_keeps fun floor held => ?_
  have a := LiftEmissionGrowth.Worker.new_val _ _ held _ run.fresh
  have e := LiftEmissionGrowth.Worker.emit _ _ a.2.1 _ run.emit
  have c := LiftEmissionGrowth.Worker.clobber_x _ e.1 _ run.clobber
  have named : run.dst.val < max floor (LiftEmissionGrowth.count run.clobbered) :=
    lt_of_lt_of_le a.1 (max_le_max (le_refl _) (le_trans e.2.1 c.2.1))
  refine Eq.mpr (congrArg (LiftEmissionGrowth.Keeps floor run.exceptional) run.finish) ?_
  refine LiftEmissionGrowth.keeps_regs c.1 (by simp) fun i id bound => ?_
  rw [alloc.vec.Vec.set_val_eq, List.getElem?_set] at bound
  split at bound
  · split at bound
    · obtain rfl := Option.some.inj (Option.some.inj bound)
      exact named
    · cases bound
  · exact c.1.names i id bound

/-- A kept call never removes a row. -/
theorem emission_rows {state after : FnLift} {input : LiftInput} {row : ssa.SsaInstr}
    (run : CallRowEmission state after input row) : state.blocks.val.length ≤ after.blocks.val.length := by
  obtain ⟨index, excRun⟩ := run.edge
  have wide : LiftEmissionGrowth.Names (2 ^ 32) (LiftEmissionGrowth.count state) state.regs.val := by
    intro _ v _
    have : v.val < 2 ^ 32 := by scalar_tac
    omega
  have held : LiftEmissionGrowth.Keeps (2 ^ 32) state state :=
    ⟨rfl, le_refl _, .refl _, ⟨wide, rfl⟩, rfl, rfl, LiftEmissionGrowth.frozen_refl _, List.prefix_rfl,
      List.prefix_rfl⟩
  have edged := (LiftEmissionGrowth.Worker.exc_edge _ _ _ held _ excRun).2.2
  have rest := (emission_grows run).rows.length_le
  simp only [LiftEmissionGrowth.rows] at edged
  omega

/-- A kept call keeps the value types and the literals, and only adds to them. -/
theorem emission_prefixes {state after : FnLift} {input : LiftInput} {row : ssa.SsaInstr}
    (run : CallRowEmission state after input row) :
    state.val_types.val <+: after.val_types.val ∧ state.new_lits.val <+: after.new_lits.val := by
  obtain ⟨index, excRun⟩ := run.edge
  have edged : LiftEmissionGrowth.Grows state run.exceptional :=
    LiftEmissionGrowth.grows_of_keeps fun _ held => (LiftEmissionGrowth.Worker.exc_edge _ _ _ held _ excRun).1
  have whole := edged.trans (emission_grows run)
  exact ⟨whole.types, whole.lits⟩

/-! ## The row at a placement -/

/-- What the target does at a kept call row: the plain call without a handler, else the caught call. -/
inductive KeptCall {World : Type} (core : ssa.SsaProgram) [ProgOf core] (program : LiftSsaExt.Program)
    (s u : State World) (dst : Nat) (call : FullSsa.Term) : Prop
  | plain : s.frame.handlers = [] → program.fetch u.frame.point = some (.reference (.control call)) →
      PairedModes core program s u (.keep 0) (.keep dst) → KeptCall core program s u dst call
  | caught (handler : Handler) (outer : List Handler) (target : LiftSsaExt.ExceptionTarget) :
      s.frame.handlers = handler :: outer → program.fetch u.frame.point = some (.caughtCall call target) →
      HandlersMeet core program handler outer target.handler s.frame u.frame →
      SavedFramesAgree core program ⟨s.advance.frame, 0, none, none⟩
        (LiftSsaExt.protectedContinuation u target dst none) →
      (∀ value, FrameSite core (s.advance.withRegs (s.frame.regs.write 0 value)).frame
        (u.advance.withRegs (u.frame.regs.write dst value)).frame) → KeptCall core program s u dst call

/-- **A kept call at a placement**, whatever rows the lifter emits before it. The exception edge is taken in the state
`edged`, before or after those rows; `readRow` is the row without the call, and the target stands at its end in `u`. -/
theorem kept_row {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {s t u : State World}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame) (uncaught : s.frame.caught = none)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    {after edged exceptional : FnLift} {readRow nextRow : ssa.SsaBlock} {index : Usize} {dst : ssa.ValId}
    {handler : Option ssa.BlockId} {mk : Option ssa.BlockId → ssa.SsaInstr}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok 0#usize, after))
    (grown : LiftEmissionGrowth.Grows site.state edged) (edgedRegs : edged.regs = site.state.regs)
    (edgedStack : edged.hstack = site.state.hstack)
    (labels : edged.label_block = site.state.label_block) (edgedActive : edged.cur = some site.current)
    (excRun : FnLift.exc_edge edged site.lifted.input index = ok (.Ok handler, exceptional))
    (rest : LiftEmissionGrowth.Grows exceptional after)
    (active : after.cur = some site.current) (hstack : after.hstack = site.state.hstack)
    (layout : after.lay = site.state.lay) (width : after.regs.val.length = site.state.regs.val.length)
    (nextAt : after.blocks.val[site.current.val]? = some nextRow)
    (rowGrows : site.prefixRow.instrs.val <+: readRow.instrs.val)
    (nextBody : nextRow.instrs.val = readRow.instrs.val ++ [mk handler])
    (xRegs : ∀ i < site.state.lay.nx.val, ∀ id, after.regs.val[i]? = some (some id) → i = 0 ∧ id = dst)
    (yRegs : ∀ i, 0 < i → site.state.lay.nx.val ≤ i → after.regs.val[i]? = site.state.regs.val[i]?)
    (newer : site.state.val_types.val.length ≤ dst.val)
    (protection : handler = none ↔ site.state.hstack.val = [])
    (point : u.frame.point = { t.frame.point with
      pc := t.frame.point.pc + (readRow.instrs.val.length - site.prefixRow.instrs.val.length) })
    (handlersTarget : u.frame.handlers = t.frame.handlers ∧ u.frame.caught = t.frame.caught)
    (slots : ∀ id : ssa.ValId, id.val < site.state.val_types.val.length →
      u.frame.regs (CoreToFullSsa.slot site.entry.params.val id) =
        t.frame.regs (CoreToFullSsa.slot site.entry.params.val id)) {call : FullSsa.Term}
    (shape : CallRow site.fn site.base site.entry.params.val (CoreToFullSsa.programLink core real.funTable) mk call) :
    KeptCall core lifted s u (CoreToFullSsa.slot site.entry.params.val dst) call := by
  have projected := setting.links
  have fits := site.lifted.rows
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  obtain ⟨next, nextIdx, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  obtain ⟨final, atFinal, _, finalBody⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
  obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
  have longer := rowGrows
  obtain ⟨pre, preEq⟩ := longer
  have preLen : readRow.instrs.val.length - site.prefixRow.instrs.val.length = pre.length := by
    have := congrArg List.length preEq
    simp only [List.length_append] at this
    omega
  have wide := layoutWide runtime core real lifted folded s.frame t.frame setting site
  have resume (value : FullVal) : FrameSite core (s.advance.withRegs (s.frame.regs.write 0 value)).frame
      (u.advance.withRegs (u.frame.regs.write (CoreToFullSsa.slot site.entry.params.val dst) value)).frame := by
    have resumed := call_resume site (pre := pre) (regs := u.frame.regs) (by simpa using nextIdx) emission active
      hstack layout width nextAt (by rw [nextBody, ← preEq]) finalBody xRegs yRegs newer nextPc (by omega) slots value
    have same : { t.advance.frame with
          point := { t.frame.point with pc := t.frame.point.pc + pre.length + 1 }
          regs := u.frame.regs.write (CoreToFullSsa.slot site.entry.params.val dst) value } =
        (u.advance.withRegs (u.frame.regs.write (CoreToFullSsa.slot site.entry.params.val dst) value)).frame := by
      have moved := point
      rw [preLen] at moved
      simp only [State.advance, State.atPc, State.withRegs, moved, handlersTarget.1, handlersTarget.2]
    rw [← same]
    exact resumed
  have clear : u.frame.handlers = [] := handlersTarget.1.trans site.handlers.2.1
  have stack := site.handlers.1
  rw [uncaught] at stack
  cases handler with
  | none =>
    have empty : site.state.hstack.val = [] := protection.mp rfl
    rw [empty] at stack
    have sourceClear : s.frame.handlers = [] := List.forall₂_nil_right_iff.mp stack
    have fetched := LiftB0Tuple.fetch_after_read site projected unique fits stopAt within dispatch nextAt rowGrows
      nextBody shape.plain shape.lowered
    rw [← point] at fetched
    refine .plain sourceClear fetched (.keep ⟨_, rfl, rfl, rfl, ?_, .clear sourceClear,
      .unprotected sourceClear clear rfl rfl⟩ resume)
    intro value
    rw [LiftSsaExt.Program.returnCaller_clear lifted _ clear]
    exact resume value
  | some raw =>
    have occupied : s.frame.handlers ≠ [] := by
      intro empty
      rw [empty] at stack
      have none : site.state.hstack.val = [] := by simpa using List.forall₂_nil_left_iff.mp stack
      exact nomatch protection.mpr none
    obtain ⟨sourceTop, outer, sourceHandler⟩ := List.exists_cons_of_ne_nil occupied
    have callAtJ : site.original.instrs.val[readRow.instrs.val.length]? = some (mk (some raw)) := by
      obtain ⟨suffix, complete⟩ := finalBody
      rw [← complete, nextBody, List.append_assoc]
      simp
    have callAt : site.original.instrs.val[site.prefixRow.instrs.val.length +
        (readRow.instrs.val.length - site.prefixRow.instrs.val.length)]? = some (mk (some raw)) := by
      rw [Nat.add_sub_cancel' rowGrows.length_le]
      exact callAtJ
    obtain ⟨ids, updated, body, step, keptCall, lowered, atCode⟩ := LiftB0BifCaught.FramePlacement.installed_at site
      projected (LiftSsaExt.module_function_at_of_callee unique site.linked) fits callAt
    obtain ⟨new, rfl⟩ := shape.moved _ _ _ step
    have op : ExcEdgeOp site
        (site.offset + (readRow.instrs.val.length - site.prefixRow.instrs.val.length)) :=
      ⟨edged, exceptional, after, index, site.block, next, raw, readRow.instrs.val.length, _, excRun, grown,
        edgedRegs, edgedStack, labels, edgedActive, rest, emission, callAtJ, shape.edge raw, by
          have := rowGrows.length_le
          rw [site.offsetEq]
          omega⟩
    obtain ⟨target, landing, kind, meet⟩ := exc_edge_row_meets setting codeFits site op keptCall
      (callEdge_edge (shape.callEdge new)) sourceHandler (tgt := u.frame)
      (by have moved := congrArg Point.modAtom point; exact moved)
      (site.registers.retarget fun _ id bound => slots id (site.lifted.emitsIn_bindings site.emission _ id bound))
    rw [shape.caught landing lowered, ← point] at atCode
    refine .caught sourceTop outer target sourceHandler atCode meet
      ⟨_, rfl, rfl, rfl, ?_, meet.saved sourceHandler rfl,
        .guarded sourceTop target.handler outer sourceHandler rfl kind rfl rfl⟩ resume
    intro value
    rw [LiftSsaExt.returnCaller_protected lifted u _ none atCode clear]
    exact resume value

/-- **A kept indirect call at a placement**, behind the rows that read its operands. -/
theorem kept_call_row {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {s t u : State World}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame) (uncaught : s.frame.caught = none)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    {after ready : FnLift} {readRow : ssa.SsaBlock}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok 0#usize, after))
    (grown : LiftEmissionGrowth.Grows site.state ready)
    (mono : LiftReadPrefix.Mono site.current site.state ready)
    (labels : ready.label_block = site.state.label_block)
    (done : LiftReadPrefix.ReadDone site ready readRow u)
    (slots : ∀ id : ssa.ValId, id.val < site.state.val_types.val.length →
      u.frame.regs (CoreToFullSsa.slot site.entry.params.val id) =
        t.frame.regs (CoreToFullSsa.slot site.entry.params.val id))
    {mk : Option ssa.BlockId → ssa.SsaInstr} {row : ssa.SsaInstr}
    (run : CallRowEmission ready after site.lifted.input row) (rowEq : row = mk run.handler) {call : FullSsa.Term}
    (shape : CallRow site.fn site.base site.entry.params.val (CoreToFullSsa.programLink core real.funTable) mk call) :
    KeptCall core lifted s u (CoreToFullSsa.slot site.entry.params.val run.dst) call := by
  have fits := site.lifted.rows
  obtain ⟨-, -, -, valuesFit⟩ := LiftB0Test.dispatch_bounds site fits stopAt within dispatch
  have rowsFinal := dispatch_rows_le site stopAt within dispatch
  have rowsReady := emission_rows run
  have readyRows : ready.blocks.val.length < 2 ^ 32 := by
    have := fits
    rw [BeamcProofs.Ssa.none_val] at this
    simp [U32.max, U32.numBits] at this
    omega
  have valuesReady : ready.val_types.val.length + 1 < 2 ^ 32 := lt_of_le_of_lt (run.values_grow readyRows) valuesFit
  obtain ⟨regsR, layR, curR, -, hstackR, -⟩ := mono.fields
  have readyActive : ready.cur = some site.current := curR.trans site.active
  obtain ⟨active, hstack, layout, width, ⟨nextRow, nextAt, nextBody⟩, xRegs, yRegs, newer, protection⟩ :=
    run.effects readyRows valuesReady readyActive done.rowAt
  obtain ⟨index, excRun⟩ := run.edge
  rw [rowEq] at nextBody
  exact kept_row setting codeFits site uncaught stopAt within nextPc dispatch grown regsR hstackR labels readyActive
    excRun (emission_grows run) active (hstack.trans hstackR) (layout.trans layR) (width.trans (by rw [regsR])) nextAt
    done.grows nextBody (by rw [← layR]; exact xRegs) (by rw [← layR, ← regsR]; exact yRegs)
    (le_trans mono.types.length_le newer) (by rw [← hstackR]; exact protection) done.point done.handlersTarget slots
    shape

/-! ## Its simulation -/

section Simulation

variable {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
  {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {s t u : State World} {values : List FullVal}
  {callee : Callee} {outcome : LiftIndirect.Outcome} {call : FullSsa.Term} {dst : Nat} {setup : Trace}

/-- **A kept indirect call that continues**, with or without a handler, whatever it resolves to. -/
theorem kept_call_matched (setting : Setting runtime core real lifted folded) (shape : ProgramShape real.beam)
    (bifs : LiftVisibleExports.BifFirstExactN real.link real.link.names)
    (row : KeptCall core lifted s u dst call) (prelude : LiftBranchTrace.Prefix runtime lifted t u setup)
    (goes : Goes runtime folded.tables.exports folded.tables.funs values callee outcome)
    (sourceCall : LiftGuard.sourceStep runtime folded s =
      callee.call runtime folded.tables.exports folded.tables.funs s values (.keep 0))
    (targetCall : ∀ v : State World, v.frame.regs = u.frame.regs → FullSsa.execTerm runtime lifted.tables v call =
      callee.call runtime lifted.tables.exports lifted.tables.funs v values (.keep dst))
    (pair : s.frame.handlers = [] → CallPair folded s u values (.keep 0) (.keep dst) callee call)
    (targetClear : t.frame.handlers = []) (sameModule : s.currentModule = u.currentModule)
    (agreement : StatesAgree core lifted s t) {trace : Trace} {s' : State World}
    (step : LiftGuard.sourceStep runtime folded s = .next trace s') :
    ∃ raw t', ObservedSteps core runtime folded lifted s t trace raw s' t' ∧
      EmissionSpan (LiftSsaExt.step runtime lifted) t raw t' ∧ StatesAgree core lifted s' t' := by
  obtain ⟨targetOutcome, paired, targetGoes⟩ := LiftCalleeTables.goes_transfer setting shape bifs goes
  cases row with
  | plain sourceClear fetched modes =>
    exact plain_callee_matched paired goes targetGoes prelude (pair sourceClear) fetched modes sourceClear targetClear
      sameModule agreement step
  | caught handler outer target active fetched kind saved resume =>
    obtain ⟨trace', s'', step', raw, t', steps, span, agrees⟩ := caught_callee_matched paired
      (by rw [sourceCall, goes.execute]) prelude fetched (fun v regs => by rw [targetCall v regs, targetGoes.execute])
      active targetClear kind sameModule agreement saved resume
    obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic step step'
    exact ⟨raw, t', steps, span, agrees⟩

/-- **A kept indirect call that ends the run.** -/
theorem kept_call_stop (setting : Setting runtime core real lifted folded) (shape : ProgramShape real.beam)
    (bifs : LiftVisibleExports.BifFirstExactN real.link real.link.names)
    (row : KeptCall core lifted s u dst call) (prelude : LiftBranchTrace.Prefix runtime lifted t u setup)
    (goes : Goes runtime folded.tables.exports folded.tables.funs values callee outcome)
    (sourceCall : LiftGuard.sourceStep runtime folded s =
      callee.call runtime folded.tables.exports folded.tables.funs s values (.keep 0))
    (targetCall : ∀ v : State World, v.frame.regs = u.frame.regs → FullSsa.execTerm runtime lifted.tables v call =
      callee.call runtime lifted.tables.exports lifted.tables.funs v values (.keep dst))
    (pair : s.frame.handlers = [] → CallPair folded s u values (.keep 0) (.keep dst) callee call)
    (targetClear : t.frame.handlers = []) (sameModule : s.currentModule = u.currentModule)
    (agreement : StatesAgree core lifted s t)
    (noNext : ∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s')
    (notStuck : LiftGuard.sourceStep runtime folded s ≠ .stuck) :
    LiftReverse.StopSite runtime lifted t (LiftGuard.sourceStep runtime folded s) := by
  obtain ⟨targetOutcome, paired, targetGoes⟩ := LiftCalleeTables.goes_transfer setting shape bifs goes
  cases row with
  | plain sourceClear fetched modes =>
    exact plain_callee_stop paired goes targetGoes prelude (pair sourceClear) fetched modes sourceClear targetClear
      sameModule agreement noNext notStuck
  | caught handler outer target active fetched kind saved resume =>
    obtain ⟨trace, s', step, -⟩ := caught_callee_matched paired
      (by rw [sourceCall, goes.execute]) prelude fetched (fun v regs => by rw [targetCall v regs, targetGoes.execute])
      active targetClear kind sameModule agreement saved resume
    exact (noNext trace s' step).elim

end Simulation

end BeamcProofs.Top.LiftKeptCallRow
