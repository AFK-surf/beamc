import Batteries.Tactic.OpenPrivate
import BeamcProofs.Sim.BeamToSsa.LiftDirectCallSites
import BeamcProofs.Top.ImportResolvesExport

/-! A non-tail `call_ext` (7) to a function of another module of the closed (whole) program, at a frame
placement, as `LocalStepSite.call (.resolved m f)`. Generic: any import the closed-world link
resolves to an exported function (`Callee.Direct`).

The source lowers `call_ext Arity Import` to `callExt m f [x0 .. x(arity-1)] (.keep 0)`. The lifter
(`lift_named_call` 7) reads the X argument prefix, takes the exception edge, allocates the result,
resolves the import to `Callee.Direct callee` (the closed-world link of an exported function of a
compiled module), appends `CallDirect [d] callee args handler` to the current row, clears the X
bank and binds x0 to `d`. With no active handler the linked row is `callImport m f args
(.keepMany [d])` (`directCall` of a boxed callee of another module).

What this file proves, independent of the link contract:
* `ext_call_run`: the dispatch inversion;
* `CallEmission.effects` and `call_resume` (shared with the local CALL, #1503): one call row
  appended, Y bindings and the handler stack kept, X cleared but x0 := d;
* `ExtCallCursor.placed`: both call rows with equal arguments and the saved frames
  (`SavedFramesAgree`): for every returned value, the resumed frames (x0 := value on the source,
  d := value on the target; Y frame, handlers and stack unchanged) are a `FrameSite` at the next row
  position. With no handler the saved frames are `.unprotected`, so a raise in the callee unwinds
  past both identically.

Export resolution is the single definition `ImportResolvesExport` (#1512): the export row `m:f/n`
names the callee, a function named `m:f` at its entry, and both export tables take `m:f/n` as that
function. It and the callee's `CalleeEntry` are the shared named input `IMPORT-RESOLVES-EXPORT`
(owner L1, discharged for every `.Direct` import of a real lifter output in ★2).

Scope: the cursor requires no active handler (`noHandler`, `uncaught`); a `call_ext` inside a `try`
(a protected call, `CallContinuationsAgree` over `SavedCallProtection.guarded`) is not covered here.
It follows the local CALL's protected branch (`DirectCallCursor.placed`'s `.guarded` case) and is
left to the try family (G4-try) once a closed program has one. -/

namespace BeamcProofs.Top.LiftB0CallExt

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftReachableFrames
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

variable {World : Type}

open private exception_edge_fields new_value_id installed_call lowered_call linked_call linked_row
  from BeamcProofs.Sim.BeamToSsa.LiftDirectCallSites
open private directCall from BeamcProofs.Opt.Extracted.CoreToFullSsa

/-- **Invert the dispatcher for `call_ext` (7)** to an import the lifter resolves to a direct
callee. -/
theorem ext_call_run {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr} {arity i : U64} {callee : ssa.FuncId}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 7#u16)
    (shape : ins.args.val = [.Unsigned arity, .Unsigned i])
    (imported : FnLift.import state input (.Unsigned i) = ok (.Direct callee))
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧ ∃ run : CallEmission state after input arity, run.callee = callee := by
  have count : Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize = ok (.Unsigned arity) := by
    simp [Slice.index_usize, shape]
  have target : Slice.index_usize (alloc.vec.Vec.deref ins.args) 1#usize = ok (.Unsigned i) := by
    simp [Slice.index_usize, shape]
  have dispatched : FnLift.lift_instr state input index block = (do
      let (r, next) ← FnLift.lift_named_call state input (alloc.vec.Vec.deref ins.args) 7#u16 index
      let flow ← core.result.Result.Insts.CoreOpsTry.branch r
      match flow with
      | .Continue _ => ok (core.result.Result.Ok 0#usize, next)
      | .Break residual =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Usize (core.convert.FromSame CompileError) residual
        ok (err, next)) := by
    rw [FnLift.lift_instr, LiftRegisters.indexed_of_getElem? input.m.code index ins found, bind_ok, opcode]
    rfl
  rw [dispatched] at run
  obtain ⟨⟨outcome, next⟩, call, run⟩ := (bind_eq_ok _ _ _).mp run
  cases outcome with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok value =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at run
    obtain ⟨rfl, rfl⟩ := run
    refine ⟨rfl, ?_⟩
    unfold FnLift.lift_named_call at call
    change Std.bind (Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize) _ = _ at call
    rw [count, bind_ok] at call
    simp only [BeamcCore.Lift.ssa.lift.uval, lift, bind_ok] at call
    obtain ⟨reads, arguments, call⟩ := (bind_eq_ok _ _ _).mp call
    cases reads with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at call
    | Ok args =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at call
      obtain ⟨⟨protection, exceptional⟩, edge, call⟩ := (bind_eq_ok _ _ _).mp call
      cases protection with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at call
      | Ok handler =>
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue handler)) _ = _ at call
        rw [bind_ok] at call
        obtain ⟨⟨dst, allocated⟩, fresh, call⟩ := (bind_eq_ok _ _ _).mp call
        have importedHere : FnLift.import allocated input (.Unsigned i) = ok (.Direct callee) := by
          simpa only [FnLift.import] using imported
        simp only [bind_ok, target] at call
        obtain ⟨c, importRun, call⟩ := (bind_eq_ok _ _ _).mp call
        rw [importedHere] at importRun
        obtain rfl := Result.ok_injective importRun
        simp only [FnLift.call_target, bind_ok] at call
        obtain ⟨instruction, built, call⟩ := (bind_eq_ok _ _ _).mp call
        obtain ⟨emitted, emit, call⟩ := (bind_eq_ok _ _ _).mp call
        obtain ⟨clobbered, clobber, call⟩ := (bind_eq_ok _ _ _).mp call
        obtain ⟨⟨_, put⟩, stored, call⟩ := (bind_eq_ok _ _ _).mp call
        obtain ⟨dsts, rfl, result⟩ := LiftCalls.direct_call_emission built
        obtain ⟨width, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ stored
        exact ⟨{ callee := callee, args := args, dsts := dsts, handler := handler, dst := dst,
                 exceptional := exceptional, allocated := allocated, emitted := emitted, clobbered := clobbered,
                 collected := collected_args arguments, edge := ⟨index, edge⟩, fresh := fresh,
                 result := result, emit := emit, clobber := clobber, width := width,
                 finish := ((Prod.mk.inj (Result.ok_injective call)).2).symm }, rfl⟩

/-- A boxed callee of another module that the export table names lowers to `callImport`. -/
theorem remote_call_lowered {caller : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {id : ssa.FuncId} {args : List ssa.ValId} {d : Nat} {g : ssa.SsaFunction} {pc : Nat}
    (found : link.callee id = some (g, pc)) (boxed : g.conv = .Boxed) (results : g.ret_types.val = [.Term])
    (arity : g.param_types.val.length = args.length) (remote : g.mod_atom.val ≠ caller)
    (exported : link.exportId g.mod_atom.val g.fun_atom.val args.length = some id) :
    directCall caller entry link id args (.keepMany [d]) =
      some (.callImport g.mod_atom.val g.fun_atom.val (args.map (CoreToFullSsa.operand entry)) (.keepMany [d])) := by
  unfold directCall
  simp [found, boxed, results, arity, remote, exported]

/-- A live paired frame at a non-tail `call_ext` (7) of a lifted program whose import the lifter
resolves to a direct callee of another module, with no active handler. -/
structure ExtCallCursor (source : LiftGuard.SourceProgram) (program : LiftSsaExt.Program)
    {core : ssa.SsaProgram} [ProgOf core] {s t : State World} (site : FramePlacement core s.frame t.frame) where
  external : Exports
  projected : LiftSsaExt.program core external = some program
  boxed : BoxedFunctions core
  uniqueFunctionIds : (core.functions.val.map (fun f => f.id.val)).Nodup
  fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val
  valuesFit : site.state.val_types.val.length + 1 < 2 ^ 32
  ins : beam.BeamInstr
  arity : U64
  importIndex : U64
  callee : ssa.FuncId
  m : Nat
  f : Nat
  bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins
  opcode : ins.opcode = 7#u16
  shape : ins.args.val = [.Unsigned arity, .Unsigned importIndex]
  imported : FnLift.import site.state site.lifted.input (.Unsigned importIndex) = ok (.Direct callee)
  byte : arity.val ≤ 255
  sourceAt : source.fetch s.frame.point =
    some (.reference (.callExt m f ((List.range arity.val).map .reg) (.keep 0)))
  /-- The callee is a function of another module. -/
  remote : ∀ g pc, (CoreToFullSsa.programLink core).callee callee = some (g, pc) →
    g.mod_atom.val ≠ site.fn.mod_atom.val
  /-- The import resolves to the program's export `m:f/arity` (`IMPORT-RESOLVES-EXPORT`). -/
  resolved : ∃ sourcePc targetPc, ImportResolvesExport core source program m f arity.val callee sourcePc targetPc
  resumePc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1)
  stop : Usize
  stopAt : site.state.bend.val[site.block.val]? = some stop
  within : site.bytecode < stop
  xBank : 0 < site.state.lay.nx.val ∧ arity.val ≤ site.state.lay.nx.val
  noHandler : s.frame.handlers = []
  uncaught : s.frame.caught = none

set_option maxHeartbeats 800000 in
/-- **The paired call rows and the saved frames of a placed `call_ext`.** The source calls `m:f`
with the X argument prefix keeping x0, the target calls the import with the same values keeping
`d`; for every returned value the resumed frames (x0 := value, d := value; Y frame, handlers and
stack unchanged) are a `FrameSite` at the next row position, and neither saved frame has a handler. -/
theorem ExtCallCursor.placed {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t s' : State World}
    {trace : Trace} {site : FramePlacement core s.frame t.frame}
    (cursor : ExtCallCursor source program site)
    (ran : LiftGuard.sourceStep runtime source s = .next trace s') :
    ∃ (dst : Nat) (operands : List FullSsa.Operand) (values : List FullVal),
      source.fetch s.frame.point = some (.reference
        ((CallSite.resolved cursor.m cursor.f).source 0 ((List.range cursor.arity.val).map .reg) (.keep 0))) ∧
      program.fetch t.frame.point = some (.reference (.control
        ((CallSite.resolved cursor.m cursor.f).target 0 operands (.keepMany [dst])))) ∧
      ((List.range cursor.arity.val).map FullBeam.Src.reg).mapM (FullBeam.Src.read s.frame.regs) = some values ∧
      operands.mapM (FullSsa.Operand.read t.frame.regs) = some values ∧
      SavedFramesAgree core program ⟨s.advance.frame, 0, none, none⟩ ⟨t.advance.frame, 0, some [dst], none⟩ := by
  have retained := site.lifted.emitsIn_retained site.emission
  have rowsFit : site.state.blocks.val.length < 2 ^ 32 := by
    have bound : ssa.verify.NONE.val < 2 ^ 32 := by scalar_tac
    have fits := cursor.fits
    by_contra large
    have last : site.lifted.emitted.blocks.val.length < site.state.blocks.val.length := by omega
    obtain ⟨_, beyond, _⟩ := retained.1 _ _ (List.getElem?_eq_getElem last)
    exact Nat.lt_irrefl _ (List.getElem?_eq_some_iff.mp beyond).1
  obtain ⟨skip, after, dispatch⟩ :=
    site.lifted.emitsIn_dispatch site.emission site.active cursor.stopAt cursor.within
  obtain ⟨rfl, run, named⟩ := ext_call_run cursor.bytecode cursor.opcode cursor.shape cursor.imported dispatch
  obtain ⟨active, hstack, layout, width, ⟨nextRow, nextAt, nextBody⟩, xRegs, yRegs, newer, protection⟩ :=
    run.effects rowsFit cursor.valuesFit site.active site.prefixAt
  obtain ⟨next, step, emission⟩ := site.lifted.emitsIn_successor site.emission site.active cursor.stopAt
    cursor.within dispatch
  have kept : nextRow.instrs.val <+: site.original.instrs.val := by
    obtain ⟨final, atFinal, _, body⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
    obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
    exact body
  have emitted : site.original.instrs.val[site.prefixRow.instrs.val.length]? =
      some (.CallDirect run.dsts run.callee run.args run.handler) := by
    obtain ⟨rest, complete⟩ := kept
    rw [← complete, nextBody]
    simp
  obtain ⟨installed, body, installation, installedAt, lowered, fetched⟩ := installed_call site cursor.projected
    (LiftSsaExt.module_function_at_of_callee cursor.uniqueFunctionIds site.linked) cursor.fits emitted
  -- no active handler: the call is unprotected on both sides
  have clear := site.handlers.2.1
  have activeHandlers := site.handlers.1
  rw [cursor.uncaught, cursor.noHandler] at activeHandlers
  have emptyStack : site.state.hstack.val = [] :=
    List.reverse_eq_nil_iff.mp (List.forall₂_nil_left_iff.mp activeHandlers)
  have none_installed : installed = none := installation.mpr (protection.mpr emptyStack)
  subst none_installed
  obtain ⟨ordinary, translated, annotated⟩ := lowered_call lowered
  obtain ⟨g, targetPc, linked, params⟩ := linked_call translated
  obtain ⟨boxed, results⟩ := cursor.boxed _ _ (linked_row linked)
  have remote := cursor.remote g targetPc (named ▸ linked)
  obtain ⟨_, _, exported, ⟨g', linked', sameModule, sameFunction⟩, _⟩ := cursor.resolved
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj ((named ▸ linked).symm.trans linked'))
  obtain ⟨argsWidth, _⟩ := collected_bindings run.collected
  rw [arity_cast cursor.byte] at argsWidth
  let dst := CoreToFullSsa.slot site.entry.params.val run.dst
  have call : directCall site.fn.mod_atom.val site.entry.params.val (CoreToFullSsa.programLink core) run.callee
      run.args.val (.keepMany [dst]) = some (.callImport cursor.m cursor.f
        (run.args.val.map (CoreToFullSsa.operand site.entry.params.val)) (.keepMany [dst])) := by
    rw [← sameModule, ← sameFunction]
    exact remote_call_lowered linked boxed results params remote
      (by rw [sameModule, sameFunction, argsWidth, named]; exact exported)
  obtain ⟨_, term, termEq, directEq⟩ := CoreToFullSsa.instr_callDirect translated
  have dstsEq : run.dsts.val.map (CoreToFullSsa.slot site.entry.params.val) = [dst] := by
    rw [run.result]; rfl
  rw [dstsEq, call] at directEq
  obtain rfl := Option.some.inj directEq
  change body = _ at annotated
  rw [annotated, termEq] at fetched
  have reads := collected_reads run.collected site.registers cursor.byte cursor.xBank.2
  obtain ⟨values, sourceRead⟩ : ∃ values, ((List.range cursor.arity.val).map FullBeam.Src.reg).mapM
      (FullBeam.Src.read s.frame.regs) = some values := by
    rw [LiftGuard.source_fetch_reference runtime source s cursor.sourceAt] at ran
    cases read : ((List.range cursor.arity.val).map FullBeam.Src.reg).mapM (FullBeam.Src.read s.frame.regs) with
    | some values => exact ⟨values, rfl⟩
    | none => simp only [FullBeam.exec, read] at ran; cases ran
  have resume (value : FullVal) :=
    call_resume site (pre := []) (regs := t.frame.regs) (by simpa using step) emission active hstack layout width
      nextAt (by simpa using nextBody) kept xRegs yRegs newer cursor.resumePc cursor.xBank.1 (fun _ _ => rfl) value
  refine ⟨dst, _, values, cursor.sourceAt, fetched, sourceRead, reads.trans sourceRead,
    dst, rfl, rfl, rfl, ?_, .unprotected (by simpa [State.advance, State.atPc] using cursor.noHandler)
      (by simpa [State.advance, State.atPc] using clear) rfl rfl⟩
  intro value
  rw [LiftSsaExt.Program.returnCaller_clear program ⟨t.advance.frame, 0, some [dst], none⟩ clear]
  exact resume value

private theorem mapM_length {α β : Type} {g : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM g = some ys → ys.length = xs.length
  | [], ys, mapped => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at mapped
    subst mapped; rfl
  | x :: rest, ys, mapped => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at mapped
    obtain ⟨_, _, tail, tailRun, rfl⟩ := mapped
    simp [mapM_length tailRun]

/-- **A placed non-tail `call_ext` to a function of another module is a continuing site**
(`LocalStepSite.call (.resolved m f)` with `CallContinuationsAgree.resume`): both export tables take
`m:f/arity` as the callee (`ImportResolvesExport`), and its entry is paired (`CalleeEntry`). -/
theorem ext_call_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    {s' : State World} {trace : Trace} {site : FramePlacement core s.frame t.frame} {width : Option Nat}
    (cursor : ExtCallCursor source program site)
    (ran : LiftGuard.sourceStep runtime source s = .next trace s')
    (entry : ∀ (sourcePc targetPc : Nat) (values : List FullVal),
      ImportResolvesExport core source program cursor.m cursor.f cursor.arity.val cursor.callee sourcePc targetPc →
      ((List.range cursor.arity.val).map FullBeam.Src.reg).mapM (FullBeam.Src.read s.frame.regs) = some values →
      CalleeEntry core program ⟨⟨cursor.m, sourcePc⟩, fun i => values[i]?, [], none⟩
        ⟨⟨cursor.m, targetPc⟩, fun i => values[i]?, [], none⟩ width) :
    ContinuingSite runtime source program core s t width := by
  obtain ⟨dst, operands, values, sourceAt, targetAt, sourceRead, targetRead, saved⟩ := cursor.placed ran
  obtain ⟨sourcePc, targetPc, resolved⟩ := cursor.resolved
  have count : values.length = cursor.arity.val := by
    rw [mapM_length sourceRead]; simp
  have resolves : (CallSite.resolved cursor.m cursor.f).resolves source.tables program.tables t sourcePc targetPc
      values.length := by
    rw [count]; exact ⟨resolved.2.2.1, resolved.2.2.2⟩
  have entry := entry sourcePc targetPc values resolved sourceRead
  exact .placed site (.call (.resolved cursor.m cursor.f) (sourcePc := sourcePc) (targetPc := targetPc)
    sourceAt targetAt sourceRead targetRead resolves (.resume dst saved) entry)

end BeamcProofs.Top.LiftB0CallExt
