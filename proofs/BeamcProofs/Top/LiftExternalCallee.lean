import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.DirectImports
import BeamcProofs.Top.ImplicitX
import BeamcProofs.Top.ImportResolvesExportTerm
import BeamcProofs.Top.LiftB0Apply
import BeamcProofs.Top.LiftCalleeTables
import BeamcProofs.Top.LiftDirectTails
import BeamcProofs.Top.LiftExportCalls
import BeamcProofs.Top.LiftKeptCallRow

/-! # The callee of an external call at a placement (`call_ext` 7, `call_ext_last` 8, `call_ext_only` 78)

* `lowered_external`: what the source calls, from the import table of its module.
* `external_names`: the lifter resolves the import to the same names, or to the function exported under them.
* `exported_callee`: that function, linked: its entries on both sides, its parameters and its callee entry.
* `named_call_run`: the row `call_ext` emits for a builtin and for a direct call.
* `atoms_ready`: the two atom rows in front of an `apply`, run on the target.
-/

namespace BeamcProofs.Top.LiftExternalCallee

set_option maxHeartbeats 2000000

/-! ## The source side -/

section Operands

open Aeneas Aeneas.Std beamc_core Spec
-- the front end's `callExt`, not the machine's
open BeamcProofs.Spec.FullMachine hiding callExt callLocal
open private lowerSingle callExt arguments from BeamcProofs.Frontend.DecodeInstructions

/-- The mode of an external call: only `call_ext` keeps its caller. -/
def externalMode (op : Nat) : CallMode := if op = 7 then .keep 0 else .tail

/-- An external call that lowers names an import of its arity, at most 255, and passes `x[0..n)`. -/
theorem lowered_external {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {is : List FullBeam.Instr}
    {op : Nat} (opcode : ins.opcode.val = op) (listed : op = 7 ∨ op = 8 ∨ op = 78)
    (ref : Frontend.lowerInstruction ctx pc ins = some is) :
    ∃ (n i : U64) (m f : Nat), ins.args.val[0]? = some (.Unsigned n) ∧ ins.args.val[1]? = some (.Unsigned i) ∧
      (op = 7 → ins.args.val = [.Unsigned n, .Unsigned i]) ∧ ctx.import i.val = some (m, f, n.val) ∧ n.val ≤ 255 ∧
      is = [.callExt m f ((List.range n.val).map FullBeam.Src.reg) (externalMode op)] := by
  rcases listed with rfl | rfl | rfl <;>
  · simp only [Frontend.lowerInstruction, opcode] at ref
    generalize ins.args.val = args at ref ⊢
    simp only [lowerSingle, callExt, arguments] at ref
    split at ref
    · -- `call_ext_last` has a third operand, its frame size
      first
        | (rename_i n i size; replace size : U64 := n)
        | rename_i n i
      cases hi : ctx.import i.val with
      | none => simp_all
      | some e =>
        obtain ⟨m, f, k⟩ := e
        by_cases hk : n.val = k <;> by_cases hb : k ≤ 255 <;> simp_all [externalMode]
    · simp at ref

end Operands

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftReachableFrames
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftFamilySites
open BeamcProofs.Top.LiftF0Import (prepared_imports apply_import_origin bif_import_origin import_read cast_index)
open BeamcProofs.Top.LiftKeptCallRow (CallRow)
open BeamcProofs.Ssa (bind_eq_ok)

variable {World : Type}

/-- `implicit_x` of an external call is its arity. -/
theorem implicit_x_external {ins : beam.BeamInstr} {n : U64}
    (op : ins.opcode = 7#u16 ∨ ins.opcode = 8#u16 ∨ ins.opcode = 78#u16)
    (h0 : ins.args.val[0]? = some (.Unsigned n)) :
    BeamcCore.Lift.ssa.lift.implicit_x ins = ok (UScalar.cast .U32 n) := by
  unfold BeamcCore.Lift.ssa.lift.implicit_x
  simp only [alloc.vec.Vec.is_empty, bind_ok]
  have len : ins.args.val.length ≠ 0 := by
    have := (List.getElem?_eq_some_iff.mp h0).1; omega
  split
  · rename_i hz; simp only [decide_eq_true_eq] at hz; exact absurd hz len
  · rw [LiftRegisters.indexed_of_getElem? ins.args 0#usize _ h0, bind_ok]
    simp only [BeamcCore.Lift.ssa.lift.uval, bind_ok]
    rcases op with o | o | o <;> rw [o] <;> rfl

/-- The source image of an external call is itself. -/
theorem image_external {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core} {point : Point} {m f : Nat}
    {args : List FullBeam.Src} {mode : CallMode} {instruction : LiftGuard.SourceInstruction}
    (image : SourceImage real point (.reference (.callExt m f args mode)) instruction) :
    instruction = .reference (.callExt m f args mode) := by
  rw [image]
  simp [LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction, LiftSourceNames.resolveRecords]

/-! ## What the import resolves to -/

section Names

variable {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
  {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}

/-- **The lifter's callee has the names of the source's import**: an atom pair under the same linked names, or the
function the program exports under them. -/
theorem external_names (setting : Setting runtime core real lifted folded) {s t : Frame}
    (site : FramePlacement core s t) {i : U64} {m f a : Nat} (imports : site.context.import i.val = some (m, f, a))
    {callee : ssa.program.Callee}
    (imported : FnLift.import site.state site.lifted.input (.Unsigned i) = ok callee) :
    match callee with
    | .Bif ma fa => ma.val = m ∧ fa.val = f
    | .Apply ma fa => ma.val = m ∧ fa.val = f
    | .Direct id => (CoreToFullSsa.programLink (funIndex := none) core).exportId m f a = some id := by
  -- the placement's module and context in the prepared plan
  obtain ⟨plan, info, prepared, _, atModule, atCtx, -⟩ := site.lifted.origin real.source setting.prog
  change BeamcCore.Lift.ssa.program.lift_prepare real.beam = _ at prepared
  change real.beam.modules.val[info.module.val]? = _ at atModule
  have samePlan : plan = real.plan := by
    rw [real.prepares] at prepared
    have e := Result.ok_injective prepared
    injection e with e
    exact e.symm
  subst samePlan
  have kInside : info.module.val < real.beam.modules.val.length := (List.getElem?_eq_some_iff.mp atModule).1
  obtain ⟨keys, deferred, before, resolvedAll⟩ := prepared_imports real.prepares
  obtain ⟨mod, mc0, changed, modAt, _, changedAt, resolved, sameMap⟩ := resolvedAll info.module.val kInside
  rw [atModule] at modAt
  obtain rfl := Option.some.inj modAt
  rw [atCtx] at changedAt
  obtain rfl := Option.some.inj changedAt
  -- the source context's import entry `i`
  obtain ⟨index, _, context⟩ := site.contextOrigin real.source setting.prog
  have ctxModule : site.context.module = site.lifted.input.m := LiftHopGeneric.moduleContext_module context
  have ctxLink : site.context.link = real.link := by
    unfold Frontend.moduleContext at context
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at context
    obtain ⟨_, _, h⟩ := context
    rw [← h]
    rfl
  change (site.context.module.imports.val[i.val]?).bind (fun e =>
    (Frontend.atomId site.context.link site.context.module e.mod_atom.val).bind fun modAtom =>
      (Frontend.atomId site.context.link site.context.module e.fun_atom.val).bind fun funAtom =>
        some (modAtom, funAtom, e.arity.val)) = some (m, f, a) at imports
  rw [ctxModule, ctxLink] at imports
  simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at imports
  obtain ⟨entry, entryAt, modAtom, modNamed, funAtom, funNamed, rfl, rfl, arityEq⟩ := imports
  have iInside : i.val < site.lifted.input.m.imports.val.length := (List.getElem?_eq_some_iff.mp entryAt).1
  have read := import_read imported
  rw [cast_index iInside] at read
  cases callee with
  | Direct id =>
    obtain ⟨e, mg, fg, eAt, mgAt, fgAt, selected⟩ := DirectImports.directImports_of_lift real info.module.val
      site.lifted.input.m site.lifted.input.mc atModule atCtx i.val id read
    rw [entryAt] at eAt
    obtain rfl := Option.some.inj eAt
    have mLinked := real.atomMap_linked real.linkNames atModule atCtx mgAt
    have fLinked := real.atomMap_linked real.linkNames atModule atCtx fgAt
    rw [modNamed] at mLinked
    rw [funNamed] at fLinked
    obtain rfl := Option.some.inj mLinked
    obtain rfl := Option.some.inj fLinked
    rw [arityEq] at selected
    exact selected
  | Apply ma fa =>
    obtain ⟨tu, tuVal, resolution⟩ := resolved i.val _ read
    obtain ⟨imp, impAt, modMapped, funMapped⟩ := apply_import_origin resolution
    rw [tuVal, entryAt] at impAt
    obtain rfl := Option.some.inj impAt
    rw [← sameMap] at modMapped funMapped
    have modLinked := real.atomMap_linked real.linkNames atModule atCtx modMapped
    have funLinked := real.atomMap_linked real.linkNames atModule atCtx funMapped
    rw [modNamed] at modLinked
    rw [funNamed] at funLinked
    exact ⟨(Option.some.inj modLinked).symm, (Option.some.inj funLinked).symm⟩
  | Bif ma fa =>
    obtain ⟨tu, tuVal, resolution⟩ := resolved i.val _ read
    obtain ⟨imp, _, _, _, _, impAt, modMapped, funMapped, -⟩ := bif_import_origin resolution
    rw [tuVal, entryAt] at impAt
    obtain rfl := Option.some.inj impAt
    rw [← sameMap] at modMapped funMapped
    have modLinked := real.atomMap_linked real.linkNames atModule atCtx modMapped
    have funLinked := real.atomMap_linked real.linkNames atModule atCtx funMapped
    rw [modNamed] at modLinked
    rw [funNamed] at funLinked
    exact ⟨(Option.some.inj modLinked).symm, (Option.some.inj funLinked).symm⟩

/-- **The function a program exports as `m:f/a`, linked**: boxed, of `a` parameters and one result, with an entry on
each side; a call of it is a callee entry. -/
theorem exported_callee (setting : Setting runtime core real lifted folded) (shape : ProgramShape real.beam)
    (bifs : LiftVisibleExports.BifFirstExactN real.link real.link.names) {m f a : Nat} {id : ssa.FuncId}
    (selected : (CoreToFullSsa.programLink (funIndex := none) core).exportId m f a = some id) :
    ∃ (g : ssa.SsaFunction) (spc tpc : Nat),
      (CoreToFullSsa.programLink (funIndex := none) core).callee id = some (g, tpc) ∧ g.conv = .Boxed ∧
      g.param_types.val.length = a ∧ g.ret_types.val.length = 1 ∧ g.mod_atom.val = m ∧ g.fun_atom.val = f ∧
      runtime.isApply m f a = false ∧ folded.tables.exports m f a = .function spc ∧
      lifted.tables.exports m f a = .function tpc ∧
      ∀ values : List FullVal, values.length = a →
        CalleeEntry core lifted ⟨⟨m, spc⟩, fun i => values[i]?, [], none⟩
          ⟨⟨m, tpc⟩, fun i => values[i]?, [], none⟩ := by
  obtain ⟨spc, tpc, resolves⟩ :=
    importResolvesExport_real uniqueIds setting (exportsNotBuiltin_of_shape real shape bifs) selected
  have entered := calleeEntry_real (exportEntryF0_of atomMapLinkedF0 BootExportNarrow.labelsUniqueF0) uniqueIds setting
    shape.codeFits resolves
  obtain ⟨-, ⟨g, calleeAt, gMod, gFun⟩, sourceExport, targetExport⟩ := resolves
  obtain ⟨gAt, -, -⟩ := programLink_callee_parts calleeAt
  obtain ⟨boxed, results⟩ := BoxedFunctions.of_program real.lifts id g gAt
  have notApply : runtime.isApply m f a = false := by
    have exported := sourceExport
    rw [setting.fold] at exported
    change real.raw.tables.exports _ _ _ = .function spc at exported
    apply Runtime.isApply_false_of_names (setting.atoms.names.trans real.linkNames)
    rw [← real.linkNames]
    exact BootEntryNarrow.source_export_not_apply real.projects exported
  -- the callee's parameters are the export's arity
  obtain ⟨_, info, _, _, _, _, infoAt⟩ := export_function_named_of_lift real.lifts real.prepares selected
  have infoArity := export_arity_of_lift BootExportNarrow.labelsUniqueF0 real.lifts real.prepares real.decoded
    (by have := shape.modulesFit; omega) (LiftFunctionCount.lift_program_ids_nodup real.lifts) selected infoAt
  obtain ⟨index, indexVal⟩ : ∃ index : Usize, index.val = id.val :=
    ⟨UScalar.cast .Usize id, BeamcProofs.Ssa.cast_usize id⟩
  obtain ⟨plan', prepared', _, lifted', _⟩ := LiftProgram.lift_program_tables real.lifts
  obtain rfl : real.plan = plan' := by
    have h := real.prepares.symm.trans prepared'
    exact Std.core.result.Result.Ok.inj (Result.ok_injective h)
  obtain ⟨_, _, gRun, _⟩ := (LiftProgram.lift_program_functions_rows lifted').2 index g (by rw [indexVal]; exact gAt)
  obtain ⟨info', _, _, info'At, _, _, _, _, _, _, _, params, _⟩ := LiftFunction.lift_function_metadata gRun
  have castC : (UScalar.cast .U32 index).val = id.val := by
    rw [UScalar.cast_val_eq, indexVal]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  rw [castC, infoAt] at info'At
  obtain rfl := Option.some.inj info'At
  exact ⟨g, spc, tpc, calleeAt, boxed, by rw [params, List.length_replicate, infoArity], by rw [results]; rfl, gMod,
    gFun, notApply, sourceExport, targetExport, entered⟩

end Names

/-! ## The rows -/

section Rows

open private directCall from BeamcProofs.Opt.Extracted.CoreToFullSsa

variable {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link}

/-- The row of a kept builtin call. -/
theorem bifRow {d : ssa.ValId} {m n : U32} {vals : alloc.vec.Vec ssa.ValId} :
    CallRow f base entry link (fun edge => .CallBif d m n vals edge)
      (.callImport m.val n.val (vals.val.map (CoreToFullSsa.operand entry)) (.keep (CoreToFullSsa.slot entry d))) where
  plain := rfl
  edge _ := rfl
  lowered := by simp [CoreToFullSsa.instr]
  unlinked _ := by simp [CoreToFullSsa.instr]
  callEdge _ := rfl
  moved _ _ _ step := LiftB0BifCaught.set_instr_edge_callBif_some step

/-- The terminator a direct call is linked to: a call of the entry in the callee's own module, else an import. -/
def directTerm (f g : ssa.SsaFunction) (pc : Nat) (ops : List FullSsa.Operand) (mode : CallMode) : FullSsa.Term :=
  if g.mod_atom.val = f.mod_atom.val then .callDirect pc ops mode
  else .callImport g.mod_atom.val g.fun_atom.val ops mode

/-- The row of a kept direct call of an exported boxed function. -/
theorem directRow {d : ssa.ValId} {dsts vals : alloc.vec.Vec ssa.ValId} {id : ssa.FuncId} {g : ssa.SsaFunction}
    {pc : Nat} (single : dsts.val = [d]) (found : link.callee id = some (g, pc)) (boxed : g.conv = .Boxed)
    (params : g.param_types.val.length = vals.val.length) (results : g.ret_types.val.length = 1)
    (exported : link.exportId g.mod_atom.val g.fun_atom.val vals.val.length = some id) :
    CallRow f base entry link (fun edge => .CallDirect dsts id vals edge)
      (directTerm f g pc (vals.val.map (CoreToFullSsa.operand entry)) (.keepMany [CoreToFullSsa.slot entry d])) where
  plain := rfl
  edge _ := rfl
  lowered := by
    by_cases same : g.mod_atom.val = f.mod_atom.val
    · simp [CoreToFullSsa.instr, directCall, found, params, results, boxed, same, directTerm, single]
    · simp [CoreToFullSsa.instr, directCall, found, params, results, boxed, same, directTerm, single, exported]
  unlinked _ := by simp [CoreToFullSsa.instr]
  callEdge _ := rfl
  moved e ids updated step := by
    simp only [ssa.verify.set_instr_edge, lift, bind_ok] at step
    obtain ⟨moved, _, step⟩ := (bind_eq_ok _ _ _).mp step
    exact ⟨moved, (Result.ok_injective step).symm⟩

end Rows

/-! ## The emission of `call_ext` -/

/-- **Invert the dispatcher for `call_ext` (7)**: it reads the X arguments and resolves the import. For a builtin and
for a function of the program it emits one call row. -/
theorem named_call_run {state after : FnLift} {input : LiftInput} {index block skip : Usize} {ins : beam.BeamInstr}
    {arity i : U64} (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 7#u16)
    (shape : ins.args.val = [.Unsigned arity, .Unsigned i])
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧ ∃ args callee, FnLift.x_args state input (UScalar.cast .U32 arity) index = ok (.Ok args) ∧
      FnLift.import state input (.Unsigned i) = ok callee ∧
      match callee with
      | .Bif m f => ∃ (row : ssa.SsaInstr) (e : CallRowEmission state after input row),
          row = .CallBif e.dst m f args e.handler
      | .Direct id => ∃ (row : ssa.SsaInstr) (e : CallRowEmission state after input row)
          (dsts : alloc.vec.Vec ssa.ValId), dsts.val = [e.dst] ∧ row = .CallDirect dsts id args e.handler
      | .Apply _ _ => True := by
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
          Usize (core.convert.FromSame beamc_core.CompileError) residual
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
        simp only [bind_ok, target] at call
        obtain ⟨callee, importRun, call⟩ := (bind_eq_ok _ _ _).mp call
        have imported : FnLift.import state input (.Unsigned i) = ok callee := by
          simpa only [FnLift.import] using importRun
        refine ⟨args, callee, arguments, imported, ?_⟩
        cases callee with
        | Apply _ _ => trivial
        | Bif m f =>
          obtain ⟨⟨tgt, targeted⟩, targetRun, call⟩ := (bind_eq_ok _ _ _).mp call
          simp only [FnLift.call_target] at targetRun
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective targetRun)
          obtain ⟨instruction, built, call⟩ := (bind_eq_ok _ _ _).mp call
          have made : instruction = .CallBif dst m f args handler := by
            simpa [ssa.lift.call_instr] using (Result.ok_injective built).symm
          obtain ⟨emitted, emit, call⟩ := (bind_eq_ok _ _ _).mp call
          obtain ⟨clobbered, clobber, call⟩ := (bind_eq_ok _ _ _).mp call
          obtain ⟨⟨_, put⟩, stored, call⟩ := (bind_eq_ok _ _ _).mp call
          obtain ⟨width, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ stored
          exact ⟨instruction, ⟨handler, dst, exceptional, allocated, emitted, clobbered, ⟨index, edge⟩, fresh, emit,
            clobber, width, ((Prod.mk.inj (Result.ok_injective call)).2).symm⟩, made⟩
        | Direct id =>
          obtain ⟨⟨tgt, targeted⟩, targetRun, call⟩ := (bind_eq_ok _ _ _).mp call
          simp only [FnLift.call_target] at targetRun
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective targetRun)
          obtain ⟨instruction, built, call⟩ := (bind_eq_ok _ _ _).mp call
          obtain ⟨dsts, made, single⟩ := LiftCalls.direct_call_emission built
          obtain ⟨emitted, emit, call⟩ := (bind_eq_ok _ _ _).mp call
          obtain ⟨clobbered, clobber, call⟩ := (bind_eq_ok _ _ _).mp call
          obtain ⟨⟨_, put⟩, stored, call⟩ := (bind_eq_ok _ _ _).mp call
          obtain ⟨width, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ stored
          exact ⟨instruction, ⟨handler, dst, exceptional, allocated, emitted, clobbered, ⟨index, edge⟩, fresh, emit,
            clobber, width, ((Prod.mk.inj (Result.ok_injective call)).2).symm⟩, dsts, single, made⟩

/-! ## The atoms of an `apply` -/

/-- **The two atom rows in front of an `apply`** run silently: they write the module and the function, and keep every
earlier value. -/
theorem atoms_ready {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {program : LiftSsaExt.Program}
    {external : Exports} {funIndex : Option CoreToFullSsa.FunIndexTable} {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val) {mv fv : ssa.ValId} {m f : U32}
    (first : site.original.instrs.val[site.prefixRow.instrs.val.length + 0]? = some (.ConstAtom mv m))
    (second : site.original.instrs.val[site.prefixRow.instrs.val.length + 1]? = some (.ConstAtom fv f))
    (mvNew : site.state.val_types.val.length ≤ mv.val) (fvNew : fv.val = mv.val + 1) :
    ∃ u : State World, LiftBranchTrace.Prefix runtime program t u [] ∧
      u.frame.point = { t.frame.point with pc := t.frame.point.pc + 2 } ∧
      (u.frame.handlers = t.frame.handlers ∧ u.frame.caught = t.frame.caught) ∧
      (∀ id : ssa.ValId, id.val < site.state.val_types.val.length →
        u.frame.regs (CoreToFullSsa.slot site.entry.params.val id) =
          t.frame.regs (CoreToFullSsa.slot site.entry.params.val id)) ∧
      (CoreToFullSsa.operand site.entry.params.val mv).read u.frame.regs = some (.atom m.val) ∧
      (CoreToFullSsa.operand site.entry.params.val fv).read u.frame.regs = some (.atom f.val) := by
  have located := LiftSsaExt.module_function_at_of_callee unique site.linked
  let entry := site.entry.params.val
  let mvSlot := CoreToFullSsa.slot entry mv
  let fvSlot := CoreToFullSsa.slot entry fv
  obtain ⟨b0, l0, f0⟩ := site.fetch_data_instruction projected located fits (i := 0) first rfl
  obtain ⟨b1, l1, f1⟩ := site.fetch_data_instruction projected located fits (i := 1) second rfl
  rw [LiftSsaExt.Program.lower_reference LiftB0Apply.constAtom_lowered rfl] at l0
  rw [LiftSsaExt.Program.lower_reference LiftB0Apply.constAtom_lowered rfl] at l1
  obtain rfl := Option.some.inj l0
  obtain rfl := Option.some.inj l1
  let u1 := t.advance.withRegs (t.frame.regs.write mvSlot (.atom m.val))
  let u2 := u1.advance.withRegs (u1.frame.regs.write fvSlot (.atom f.val))
  have p1 : LiftBranchTrace.Prefix runtime program t u1 [] :=
    LiftBranchTrace.Prefix.primitive (values := [.atom m.val]) (results := [.atom m.val])
      (by simpa using f0) (.reference _ _ _ _) (by simp [FullSsa.Operand.read]) rfl
      (by simp [FullSsa.bindResults] <;> rfl)
  have p2 : LiftBranchTrace.Prefix runtime program u1 u2 [] :=
    LiftBranchTrace.Prefix.primitive (values := [.atom f.val]) (results := [.atom f.val])
      (by simpa [u1, State.advance, State.atPc, State.withRegs] using f1) (.reference _ _ _ _)
      (by simp [FullSsa.Operand.read]) rfl (by simp [FullSsa.bindResults] <;> rfl)
  have mvfv : mvSlot ≠ fvSlot := by
    intro same
    have equal : mv.val = fv.val := congrArg (fun x : ssa.ValId => x.val) (CoreToFullSsa.slot_injective _ same)
    omega
  refine ⟨u2, p1.append p2, rfl, ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro id small
    have n1 : CoreToFullSsa.slot entry id ≠ mvSlot := by
      intro same
      have equal : id.val = mv.val := congrArg (fun x : ssa.ValId => x.val) (CoreToFullSsa.slot_injective _ same)
      omega
    have n2 : CoreToFullSsa.slot entry id ≠ fvSlot := by
      intro same
      have equal : id.val = fv.val := congrArg (fun x : ssa.ValId => x.val) (CoreToFullSsa.slot_injective _ same)
      omega
    change u2.frame.regs (CoreToFullSsa.slot entry id) = t.frame.regs (CoreToFullSsa.slot entry id)
    simp [u2, u1, State.advance, State.atPc, State.withRegs, RegFile.write, n1.symm, n2.symm]
  · have h1 : ¬ fvSlot = CoreToFullSsa.slot entry mv := fun h => mvfv h.symm
    have h2 : mvSlot = CoreToFullSsa.slot entry mv := rfl
    change (CoreToFullSsa.operand entry mv).read u2.frame.regs = _
    simp [u2, u1, CoreToFullSsa.operand, FullSsa.Operand.read, State.advance, State.atPc, State.withRegs,
      RegFile.write, h1, h2]
  · have h3 : fvSlot = CoreToFullSsa.slot entry fv := rfl
    change (CoreToFullSsa.operand entry fv).read u2.frame.regs = _
    simp [u2, u1, CoreToFullSsa.operand, FullSsa.Operand.read, State.advance, State.atPc, State.withRegs,
      RegFile.write, h3]

end BeamcProofs.Top.LiftExternalCallee
