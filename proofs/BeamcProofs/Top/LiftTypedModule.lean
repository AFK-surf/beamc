import BeamcProofs.Frontend.LabelsUnique
import BeamcProofs.Sim.BeamToSsa.LiftPlanRows
import BeamcProofs.Top.LiftCleanEntry
import BeamcProofs.Top.LiftClosureTables
import BeamcProofs.Top.LiftTypedFunction
import BeamcProofs.Top.LiftTypedRegs
import BeamcProofs.Top.TailSitesF0

/-! # The rows and the functions of a real module

`ModuleAt` gives the source pieces of one module of a real lifter output, laid end to end, and `RowAt` one
instruction's row. `FnAt` gives the analyses of one function of the module, with its register areas. The functions
of a module cover its code from the first one's start, one after the other; every point after a `func_info` is
covered, and entered with no facts. -/

set_option maxHeartbeats 3000000

namespace BeamcProofs.Top.LiftTypedModule

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Spec BeamcProofs.Spec.FullMachine
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top.LiftHopGeneric (RealLift RegisterBelow)
open BeamcProofs.Top.LiftTypedFunction (Passes StartsLabel Flow Bare)
open BeamcProofs.Top.LiftTypedRegs (Small)

variable {program : BeamcCore.Opt.ssa.SsaProgram}

/-! ## The pieces of a module -/

/-- What the folded source fetches where the module's row has the piece `p`. -/
noncomputable def image (real : RealLift program) (point : Point) (p : LiftGuard.SourceInstruction) :
    LiftGuard.SourceInstruction :=
  LiftIndirect.foldInstruction real.canonical real.tailSites point
    (LiftSourceNames.canonicalInstruction real.names (LiftSourceNames.resolveRecords real.records p))

/-- Module `mi` of the program: its context and its lowered pieces, which the folded source fetches. -/
structure ModuleAt (real : RealLift program) (mi : Nat) (m : beam.BeamModule) (ctx : Frontend.Context)
    (pieces : List (List LiftGuard.SourceInstruction)) : Prop where
  at' : real.beam.modules.val[mi]? = some m
  context : Frontend.moduleContext real.link m (moduleLiterals real.link real.beam.modules.val mi) = some ctx
  run : LiftGuard.sourcePieces ctx = some pieces
  fetch : ∀ pc, real.folded.fetch ⟨ctx.modAtom, pc⟩ = (pieces.flatten[pc]?).map (image real ⟨ctx.modAtom, pc⟩)

section
variable {real : RealLift program} {mi : Nat} {m : beam.BeamModule} {ctx : Frontend.Context}
  {pieces : List (List LiftGuard.SourceInstruction)}

theorem ModuleAt.member (here : ModuleAt real mi m ctx pieces) : m ∈ real.beam.modules.val :=
  List.mem_of_getElem? here.at'

theorem ModuleAt.module (here : ModuleAt real mi m ctx pieces) : ctx.module = m :=
  LiftHopGeneric.moduleContext_module here.context

theorem ModuleAt.offsets (here : ModuleAt real mi m ctx pieces) :
    ctx.offsets = Frontend.instructionOffsets ctx.module := by
  rw [here.module]
  exact LiftHopGeneric.moduleContext_offsets here.context

end

/-- The plan is cut from the program itself. -/
theorem plan_program (real : RealLift program) : real.plan.prog = real.beam :=
  LiftProgram.prepared_program (deferOnLoad := false) real.prepares

/-- **Every module of the program** is laid out, under its context's atom, with its own tables. -/
theorem module_at (real : RealLift program) {k : Nat} (inside : k < real.beam.modules.val.length) :
    ∃ (m : beam.BeamModule) (mc : ssa.program.ModCtx) (ctx : Frontend.Context)
      (pieces : List (List LiftGuard.SourceInstruction)) (src : LiftGuard.SourceProgram),
      ModuleAt real k m ctx pieces ∧ real.plan.ctx.mods.val[k]? = some mc ∧ ctx.modAtom = mc.mod_atom.val ∧
      LiftGuard.projectSource real.link m (moduleLiterals real.link real.beam.modules.val k) = some src ∧
      real.raw.tables.funs ctx.modAtom = src.tables.funs ctx.modAtom ∧
      ∀ f a, real.raw.tables.exports ctx.modAtom f a =
        if LiftSourceNames.bifShadowed real.link ctx.modAtom f a then
          (if real.link.builtin ctx.modAtom f a then .builtin else .undefined)
        else src.tables.exports ctx.modAtom f a := by
  have inside' : k < real.plan.prog.modules.val.length := by rw [plan_program real]; exact inside
  obtain ⟨⟨atom, src, table⟩, prep⟩ := LiftHopGeneric.prepared_of_projects real.projects inside'
  obtain ⟨m, mc, modAt, mcAt, -, named, srcProjected, forward, backward⟩ := LiftClosureTables.prepared_unfold prep
  obtain ⟨rawFuns, rawExports, -, rawFetch⟩ :=
    LiftSourceNames.project_module_at real.projects modAt mcAt named srcProjected forward backward
  obtain ⟨ctx, context, atomIs⟩ := LiftClosureTables.context_of_named
    (moduleLiterals real.link real.beam.modules.val k) named
  obtain ⟨pieces, run, fetchEq⟩ := LiftHopGeneric.projectSource_fetch_eq srcProjected context
  rw [plan_program real] at modAt
  rw [← atomIs] at rawFuns rawExports rawFetch
  refine ⟨m, mc, ctx, pieces, src, ⟨modAt, context, run, fun pc => ?_⟩, mcAt, atomIs, srcProjected, rawFuns,
    rawExports⟩
  rw [RealLift.folded, LiftHopGeneric.folded_fetch_eq, RealLift.canonical, LiftSourceNames.canonical_fetch,
    rawFetch, fetchEq]
  cases pieces.flatten[pc]? <;> rfl

/-- Two modules under one atom are one module. -/
theorem module_unique {real : RealLift program} {i j : Nat} {m n : beam.BeamModule} {ctx ctx' : Frontend.Context}
    {pieces pieces' : List (List LiftGuard.SourceInstruction)} (left : ModuleAt real i m ctx pieces)
    (right : ModuleAt real j n ctx' pieces') (same : ctx.modAtom = ctx'.modAtom) :
    i = j ∧ m = n ∧ ctx = ctx' ∧ pieces = pieces' := by
  have named : ∀ {k : Nat} {m : beam.BeamModule} {ctx : Frontend.Context}
      {pieces : List (List LiftGuard.SourceInstruction)}, ModuleAt real k m ctx pieces →
      Frontend.atomId real.link m 0 = some ctx.modAtom := by
    intro k m ctx pieces here
    have run := here.context
    unfold Frontend.moduleContext at run
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at run
    obtain ⟨a, named, rfl⟩ := run
    exact named
  have index : i = j := LiftHopGeneric.projected_atoms_distinct real.projects
    (by rw [plan_program real]; exact left.at') (by rw [plan_program real]; exact right.at') (named left)
    (by rw [same]; exact named right)
  subst index
  have modules : m = n := Option.some.inj (left.at'.symm.trans right.at')
  subst modules
  have contexts : ctx = ctx' := Option.some.inj (left.context.symm.trans right.context)
  subst contexts
  exact ⟨rfl, rfl, rfl, Option.some.inj (left.run.symm.trans right.run)⟩

/-- Row `i` of a module: its instruction, the source point it starts at, and its pieces. -/
structure RowAt (ctx : Frontend.Context) (pieces : List (List LiftGuard.SourceInstruction)) (i : Nat)
    (ins : beam.BeamInstr) (base : Nat) (row : List LiftGuard.SourceInstruction) : Prop where
  code : ctx.module.code.val[i]? = some ins
  start : ctx.offsets[i]? = some base
  lowered : LiftGuard.lowerSource ctx base ins = some row
  flat : ∀ q < row.length, pieces.flatten[base + q]? = row[q]?
  next : ctx.offsets[i + 1]? = some (base + row.length)
  filled : 0 < row.length

theorem width_filled (m : beam.BeamModule) (ins : beam.BeamInstr) : 0 < Frontend.instructionWidth m ins := by
  unfold Frontend.instructionWidth
  split <;> omega

theorem row_widths {ctx : Frontend.Context} {pieces : List (List LiftGuard.SourceInstruction)}
    (run : LiftGuard.sourcePieces ctx = some pieces) :
    List.Forall₂ (fun ins r => r.length = Frontend.instructionWidth ctx.module ins) ctx.module.code.val pieces := by
  unfold LiftGuard.sourcePieces at run
  have rel := List.mapM_eq_some_iff_forall₂.mp run
  rw [← List.zipIdx_map_fst 0 ctx.module.code.val, List.forall₂_map_left_iff]
  refine LiftHopGeneric.forall₂_imp_mem rel fun ⟨ins, i⟩ _ r h => ?_
  obtain ⟨_, -, low⟩ := Option.bind_eq_some_iff.mp h
  exact LiftHopGeneric.lowerSource_width low

theorem row_at {ctx : Frontend.Context} {pieces : List (List LiftGuard.SourceInstruction)}
    (run : LiftGuard.sourcePieces ctx = some pieces) (offsets : ctx.offsets = Frontend.instructionOffsets ctx.module)
    {i : Nat} {ins : beam.BeamInstr} (code : ctx.module.code.val[i]? = some ins) :
    ∃ base row, RowAt ctx pieces i ins base row := by
  have widths := row_widths run
  unfold LiftGuard.sourcePieces at run
  have rel := List.mapM_eq_some_iff_forall₂.mp run
  have atZip : ctx.module.code.val.zipIdx[i]? = some (ins, i) := by
    rw [List.getElem?_zipIdx, code]
    simp
  obtain ⟨row, atRow, produced⟩ := LiftHopGeneric.forall₂_getElem? rel atZip
  obtain ⟨base, start, low⟩ := Option.bind_eq_some_iff.mp produced
  have width := LiftHopGeneric.lowerSource_width low
  obtain ⟨off, scan, inside⟩ := LiftHopGeneric.flatten_scanl _ widths (start := 0) atRow
  have start' := start
  rw [offsets] at start'
  simp only [Frontend.instructionOffsets, List.getElem?_toArray] at start'
  rw [scan, Nat.zero_add] at start'
  have baseIs := Option.some.inj start'
  rw [baseIs] at scan inside
  have next := LiftHopGeneric.scanl_succ
    (fun pc ins => pc + Frontend.instructionWidth ctx.module ins) (xs := ctx.module.code.val) (start := 0) (j := i)
    (b := base) (by rw [scan, Nat.zero_add]) code
  refine ⟨base, row, code, start, low, inside, ?_, by rw [width]; exact width_filled _ _⟩
  rw [offsets]
  simp only [Frontend.instructionOffsets, List.getElem?_toArray]
  rw [next, width]

theorem scanl_end {α β : Type} (w : α → Nat) {xs : List α} {rows : List (List β)}
    (rel : List.Forall₂ (fun x r => r.length = w x) xs rows) :
    ∀ start, (xs.scanl (fun pc x => pc + w x) start)[xs.length]? = some (start + rows.flatten.length) := by
  induction rel with
  | nil => intro start; simp
  | @cons x r xs rows here _ ih =>
    intro start
    have width : r.length = w x := here
    rw [List.scanl_cons, List.length_cons, List.getElem?_cons_succ, ih, List.flatten_cons, List.length_append,
      width, Nat.add_assoc]

/-- Nothing is fetched after the module's last row. -/
theorem ModuleAt.fetch_end {real : RealLift program} {mi : Nat} {m : beam.BeamModule} {ctx : Frontend.Context}
    {pieces : List (List LiftGuard.SourceInstruction)} (here : ModuleAt real mi m ctx pieces) {t : Nat}
    (last : ctx.offsets[m.code.val.length]? = some t) : real.folded.fetch ⟨ctx.modAtom, t⟩ = none := by
  have total := scanl_end _ (row_widths here.run) 0
  rw [here.offsets, here.module] at last
  rw [here.module] at total
  simp only [Frontend.instructionOffsets, List.getElem?_toArray] at last
  rw [total, Nat.zero_add] at last
  obtain rfl := Option.some.inj last
  rw [here.fetch]
  exact congrArg (Option.map _) (List.getElem?_eq_none (le_refl _))

/-! ## Labels -/

/-- Every label instruction carries a small label, and no label twice. -/
def LabelsDefined (m : beam.BeamModule) : Prop :=
  (∀ (k : Nat) (ins : beam.BeamInstr), m.code.val[k]? = some ins → ins.opcode = beam.opcodes.OP_LABEL →
    ∃ w : U64, ins.args.val[0]? = some (.Unsigned w) ∧ w.val < m.label_count.val) ∧
  ∀ (i j : Nat) (ins ins' : beam.BeamInstr) (w : U64),
    m.code.val[i]? = some ins → ins.opcode = beam.opcodes.OP_LABEL → ins.args.val[0]? = some (.Unsigned w) →
    m.code.val[j]? = some ins' → ins'.opcode = beam.opcodes.OP_LABEL → ins'.args.val[0]? = some (.Unsigned w) →
    i = j

theorem real_labels (real : RealLift program) {m : beam.BeamModule} (member : m ∈ real.beam.modules.val) :
    LabelsDefined m := by
  obtain ⟨bytes, decoded, run, rfl⟩ := real.decoded m member
  obtain ⟨dv, labels, _⟩ := Frontend.decode_module_operands run
  have defs := Frontend.check_labels_defs labels
  exact defs

theorem cast_label {w : U64} (small : w.val < 2 ^ 32) : (UScalar.cast .Usize w).val = w.val := by
  rw [UScalar.cast_val_eq]
  cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *] <;> omega

theorem label_opcode {ins : beam.BeamInstr} (op : ins.opcode.val = 1) : ins.opcode = beam.opcodes.OP_LABEL :=
  UScalar.eq_of_val_eq (by rw [op]; simp [beam.opcodes.OP_LABEL])

theorem label_value {ins : beam.BeamInstr} (op : ins.opcode = beam.opcodes.OP_LABEL) : ins.opcode.val = 1 := by
  rw [op]
  simp [beam.opcodes.OP_LABEL]

theorem starts_of {m : beam.BeamModule} {p : Nat} {ins : beam.BeamInstr} {w : U64} {label : U32}
    (code : m.code.val[p]? = some ins) (op : ins.opcode = beam.opcodes.OP_LABEL)
    (arg : ins.args.val[0]? = some (.Unsigned w)) (same : w.val = label.val) : StartsLabel m p label := by
  have small : w.val < 2 ^ 32 := by
    rw [same]
    scalar_tac
  exact ⟨ins, .Unsigned w, w, code, op, arg, rfl, (cast_label small).trans same⟩

theorem starts_parts {m : beam.BeamModule} (labels : LabelsDefined m) {p : Nat} {label : U32}
    (starts : StartsLabel m p label) : ∃ ins w, m.code.val[p]? = some ins ∧ ins.opcode = beam.opcodes.OP_LABEL ∧
      ins.args.val[0]? = some (.Unsigned w) ∧ w.val = label.val := by
  obtain ⟨ins, arg, v, code, op, found, value, same⟩ := starts
  obtain ⟨w, found', small⟩ := labels.1 p ins code op
  have argIs : arg = .Unsigned w := Option.some.inj (found.symm.trans found')
  subst argIs
  have valueIs : w = v := Result.ok_injective value
  subst valueIs
  have count : m.label_count.val < 2 ^ 32 := by scalar_tac
  have wide : w.val < 2 ^ 32 := lt_trans small count
  exact ⟨ins, w, code, op, found, (cast_label wide).symm.trans same⟩

/-- A label starts one row. -/
theorem starts_unique {m : beam.BeamModule} (labels : LabelsDefined m) {p q : Nat} {label : U32}
    (left : StartsLabel m p label) (right : StartsLabel m q label) : p = q := by
  obtain ⟨ins, w, code, op, arg, same⟩ := starts_parts labels left
  obtain ⟨ins', w', code', op', arg', same'⟩ := starts_parts labels right
  have equal : w' = w := UScalar.eq_of_val_eq (same'.trans same.symm)
  rw [equal] at arg'
  exact labels.2 p q ins ins' w code op arg code' op' arg'

/-- A label the decoder resolves starts the row at its point. -/
theorem target_starts {ctx : Frontend.Context} {v : U32} {t : Nat} (resolved : ctx.pc v.val = some t) :
    ∃ p, StartsLabel ctx.module p v ∧ ctx.offsets[p]? = some t := by
  obtain ⟨p, ins, code, labelled, offset⟩ := Frontend.resolved_pc_is_label resolved
  unfold Frontend.labelAt at labelled
  split at labelled
  · rename_i w op args
    exact ⟨p, starts_of code (label_opcode op) (by rw [args]; rfl) (Option.some.inj labelled), offset⟩
  · cases labelled

theorem jump_label {ctx : Frontend.Context} {b : beam.BeamArg} {t : Nat} (goes : ctx.jumpTarget b = some t) :
    ∃ v : U32, b = .Label v ∧ v ≠ 0#u32 ∧ ctx.pc v.val = some t := by
  cases b with
  | Label v =>
    simp only [Frontend.Context.jumpTarget] at goes
    split at goes
    · cases goes
    · rename_i nonzero
      exact ⟨v, rfl, fun zero => nonzero (by simp [zero]), goes⟩
  | _ => simp [Frontend.Context.jumpTarget] at goes

/-! ## The functions of a module -/

/-- The analyses of one function. -/
structure Analyses where
  info : ssa.program.FuncInfo
  input : LiftInput
  layout : FnLift
  base : FnLift
  pruned : FnLift
  fin : FnLift
  ready : FnLift

/-- `F` are the analyses of a planned function of module `mi`, whose register areas hold every operand. -/
structure FnAt (real : RealLift program) (mi : Nat) (m : beam.BeamModule) (F : Analyses) : Prop where
  member : F.info ∈ real.plan.ctx.funcs.val
  module : F.info.module.val = mi
  same : F.input.m = m
  passes : Passes F.input F.info F.layout F.base F.pruned F.fin F.ready
  small : Small F.base.lay
  inside : ∀ (j : Nat) (ins : beam.BeamInstr), F.info.start.val ≤ j → j < F.info.end.val →
    m.code.val[j]? = some ins → ∀ a ∈ ins.args.val, RegisterBelow F.base.lay a

/-- The function's code holds instruction `i`. -/
def Covers (F : Analyses) (i : Nat) : Prop := F.info.start.val ≤ i ∧ i < F.info.end.val

/-- What the functions of a program need of its bytecode: its sizes, and ranges the lifter accepts. -/
structure Fits (real : RealLift program) : Prop where
  plain : LiftCleanEntry.PlainBytecode real.beam
  ranges : ∀ m ∈ real.beam.modules.val, LiftFuncRows.FunctionRanges m

/-- The scanned row a planned function was cut from. -/
structure CutFrom (m : beam.BeamModule) (rows : List (Usize × Usize)) (info : ssa.program.FuncInfo) (f : Nat)
    (hf : f < rows.length) : Prop where
  start : info.start = rows[f].1
  index : info.info_idx = rows[f].2
  stop : info.end.val = LiftFuncRows.rowEnd m rows f
  ended : ssa.program.check_function_end m info.end = ok (.Ok ())
  operands : ∃ localName, ssa.program.func_info_operands m info.info_idx = ok (.Ok (localName, info.arity))

theorem planned_cut {real : RealLift program} (fits : Fits real) {mi : Nat} {m : beam.BeamModule}
    (at' : real.beam.modules.val[mi]? = some m) {info : ssa.program.FuncInfo}
    (member : info ∈ real.plan.ctx.funcs.val) (module : info.module.val = mi) :
    ∃ rows : alloc.vec.Vec (Usize × Usize), ssa.program.scan_functions m = ok (.Ok rows) ∧
      ∃ f hf, CutFrom m rows.val info f hf := by
  obtain ⟨mi', m', rows, f, hf, atM', moduleIs, scanned, start, index, stop, ended, operands⟩ :=
    LiftFuncRows.prepared_rows (d := false) real.prepares info member
  have few := fits.plain.modulesFit
  have inside : mi' < real.beam.modules.val.length := (List.getElem?_eq_some_iff.mp atM').1
  have index' : mi' = mi := by rw [← module, moduleIs]; exact (Nat.mod_eq_of_lt (by omega)).symm
  subst index'
  have modules : m' = m := Option.some.inj (atM'.symm.trans at')
  subst modules
  exact ⟨rows, scanned, f, hf, start, index, stop, ended, operands⟩

/-- A planned function with prepared analyses is one of `FnAt`. -/
theorem fn_at {real : RealLift program} (fits : Fits real) {mi : Nat} {m : beam.BeamModule}
    (at' : real.beam.modules.val[mi]? = some m) {info : ssa.program.FuncInfo}
    (member : info ∈ real.plan.ctx.funcs.val) (module : info.module.val = mi) {input : LiftInput}
    (same : input.m = m) {ready : FnLift} (prepared : LiftFunction.Prepared input info ready) :
    ∃ F : Analyses, F.info = info ∧ F.input = input ∧ F.ready = ready ∧ FnAt real mi m F := by
  subst same
  have inModule := List.mem_of_getElem? at'
  obtain ⟨layout, base, pruned, fin, passes⟩ :=
    LiftTypedFunction.prepared_passes (fits.plain.codeFits _ inModule) prepared
  obtain ⟨split, splitFi, run⟩ := passes.sized
  obtain ⟨rows, scanned, f, hf, cut⟩ := planned_cut fits at' member module
  obtain ⟨localName, operands⟩ := cut.operands
  have marker := LiftScan.scanned_function_marker scanned (List.getElem_mem hf)
  rw [← cut.index] at marker
  have opcode : ∃ ins, input.m.code.val[info.info_idx.val]? = some ins ∧
      ins.opcode = beamc_core.beam.opcodes.OP_FUNC_INFO := by
    unfold LiftScan.opcodeAt at marker
    exact Option.map_eq_some_iff.mp marker
  have arity := NarrowRegisters.arity_le_of_implicit operands opcode fun _ member =>
    DecoderFacts.decoded_implicit real inModule member
  have nx := LayoutNarrow.compute_layout_nx_le (by rw [splitFi]; exact arity) (fun j ins _ _ found =>
    ⟨fun a arg => (DecoderFacts.decoded_keeps real inModule (List.mem_of_getElem? found) a arg).1,
      DecoderFacts.decoded_implicit real inModule (List.mem_of_getElem? found)⟩) run
  have ny := LayoutNarrow.compute_layout_ny_le (fun j ins found =>
    ⟨fun a arg => (DecoderFacts.decoded_keeps real inModule (List.mem_of_getElem? found) a arg).2,
      DecoderFacts.decoded_alloc real inModule (List.mem_of_getElem? found)⟩) run
  have below := (LiftHopGeneric.SharedRegisters.compute_layout_spec split input layout run).2
  rw [passes.lay] at nx ny below
  rw [splitFi] at below
  refine ⟨⟨info, input, layout, base, pruned, fin, ready⟩, rfl, rfl, rfl, {
    member := member
    module := module
    same := rfl
    passes := passes
    small := ⟨nx, le_trans ny (by decide)⟩
    inside := fun j ins low high found a arg => below j low high ins found a arg
      (LiftHopGeneric.SharedRegisters.real_module_registers real inModule ins (List.mem_of_getElem? found) a arg) }⟩

/-- Every planned function was lifted, so it has its analyses. -/
theorem fn_of_info {real : RealLift program} (fits : Fits real) {mi : Nat} {m : beam.BeamModule}
    (at' : real.beam.modules.val[mi]? = some m) {info : ssa.program.FuncInfo}
    (member : info ∈ real.plan.ctx.funcs.val) (module : info.module.val = mi) :
    ∃ F : Analyses, F.info = info ∧ FnAt real mi m F := by
  obtain ⟨plan, prepared, _, lifted, _⟩ := LiftProgram.lift_program_tables real.lifts
  have planIs : plan = real.plan :=
    core.result.Result.Ok.inj (Result.ok_injective (prepared.symm.trans real.prepares))
  subst planIs
  have rows := LiftProgram.lift_program_functions_rows lifted
  have few := LiftFunctionCount.prepared_functions_fit (d := false) real.prepares
  obtain ⟨j, inside, found⟩ := List.getElem_of_mem member
  have wide : j < 2 ^ 32 := by omega
  let index : Usize := UScalar.ofNatCore j (by have := real.plan.ctx.funcs.property; scalar_tac)
  have number : index.val = j := UScalar.ofNatCore_val_eq ..
  have there : j < program.functions.val.length := by rw [rows.1]; exact inside
  obtain ⟨_, _, run, _⟩ := rows.2 index _ (by rw [number]; exact List.getElem?_eq_getElem there)
  obtain ⟨info', m', mc, funcAt, modAt, _, _, _, _, _, _, _, _, ready, _, prep, _⟩ :=
    LiftFunction.lift_function_emission run
  have castBack : (UScalar.cast .U32 index : U32).val = j := by
    rw [UScalar.cast_val_eq, number]
    exact Nat.mod_eq_of_lt wide
  rw [castBack, List.getElem?_eq_getElem inside, found] at funcAt
  have infoIs : info = info' := Option.some.inj funcAt
  subst infoIs
  rw [module, at'] at modAt
  have moduleIs : m = m' := Option.some.inj modAt
  subst moduleIs
  obtain ⟨F, same, _, _, fn⟩ := fn_at fits at' member module (by rfl) prep
  exact ⟨F, same, fn⟩

/-! ## The functions lie one after the other -/

theorem CutFrom.range {m : beam.BeamModule} {rows : alloc.vec.Vec (Usize × Usize)} {info : ssa.program.FuncInfo}
    {f : Nat} {hf : f < rows.val.length} (cut : CutFrom m rows.val info f hf)
    (scanned : ssa.program.scan_functions m = ok (.Ok rows)) (ranges : LiftFuncRows.FunctionRanges m) :
    LiftFuncRows.RangeOk m info.start.val info.info_idx.val info.end.val := by
  obtain ⟨rows', scanned', ok'⟩ := ranges
  have same : rows' = rows :=
    core.result.Result.Ok.inj (Result.ok_injective (scanned'.symm.trans scanned))
  subst same
  rw [cut.start, cut.index, cut.stop]
  exact ok' f hf

theorem FnAt.range {real : RealLift program} (fits : Fits real) {mi : Nat} {m : beam.BeamModule} {F : Analyses}
    (at' : real.beam.modules.val[mi]? = some m) (fn : FnAt real mi m F) :
    LiftFuncRows.RangeOk m F.info.start.val F.info.info_idx.val F.info.end.val := by
  obtain ⟨rows, scanned, f, hf, cut⟩ := planned_cut fits at' fn.member fn.module
  exact cut.range scanned (fits.ranges m (List.mem_of_getElem? at'))

/-- A row ends before every later one starts. -/
theorem rows_ordered {m : beam.BeamModule} {rows : List (Usize × Usize)}
    (ranges : ∀ f (hf : f < rows.length),
      LiftFuncRows.RangeOk m rows[f].1.val rows[f].2.val (LiftFuncRows.rowEnd m rows f)) {f : Nat} :
    ∀ d (hg : f + 1 + d < rows.length), LiftFuncRows.rowEnd m rows f ≤ (rows[f + 1 + d]'hg).1.val := by
  intro d
  induction d with
  | zero =>
    intro hg
    unfold LiftFuncRows.rowEnd
    exact le_of_eq (dif_pos (show f + 1 < rows.length from hg))
  | succ d ih =>
    intro hg
    have before := ih (by omega)
    have own := ranges (f + 1 + d) (by omega)
    have stop : LiftFuncRows.rowEnd m rows (f + 1 + d) = (rows[f + 1 + (d + 1)]'hg).1.val := by
      unfold LiftFuncRows.rowEnd
      exact dif_pos (show f + 1 + d + 1 < rows.length from hg)
    rw [stop] at own
    have low := own.1
    have high := own.2.1
    omega

/-- Two functions that hold one instruction have the same range. -/
theorem covers_same {real : RealLift program} (fits : Fits real) {mi : Nat} {m : beam.BeamModule} {F G : Analyses}
    (at' : real.beam.modules.val[mi]? = some m) (left : FnAt real mi m F) (right : FnAt real mi m G) {p : Nat}
    (inF : Covers F p) (inG : Covers G p) :
    G.info.start.val = F.info.start.val ∧ G.info.end.val = F.info.end.val := by
  obtain ⟨rows, scanned, f, hf, cutF⟩ := planned_cut fits at' left.member left.module
  obtain ⟨rows', scanned', g, hg, cutG⟩ := planned_cut fits at' right.member right.module
  have same : rows' = rows :=
    core.result.Result.Ok.inj (Result.ok_injective (scanned'.symm.trans scanned))
  subst same
  obtain ⟨rows₂, scanned₂, ranges⟩ := fits.ranges m (List.mem_of_getElem? at')
  have same₂ : rows₂ = rows' :=
    core.result.Result.Ok.inj (Result.ok_injective (scanned₂.symm.trans scanned))
  subst same₂
  obtain ⟨lowF, highF⟩ := inF
  obtain ⟨lowG, highG⟩ := inG
  rw [cutF.start] at lowF ⊢
  rw [cutF.stop] at highF ⊢
  rw [cutG.start] at lowG ⊢
  rw [cutG.stop] at highG ⊢
  rcases Nat.lt_trichotomy f g with less | equal | more
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show f + 1 ≤ g from less)
    have := rows_ordered ranges d hg
    omega
  · subst equal
    exact ⟨rfl, rfl⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show g + 1 ≤ f from more)
    have := rows_ordered ranges d hf
    omega

/-- Where a function ends another one starts, or the module's last instruction stands: a label or
`int_code_end`. -/
theorem FnAt.after {real : RealLift program} (fits : Fits real) {mi : Nat} {m : beam.BeamModule} {F : Analyses}
    (at' : real.beam.modules.val[mi]? = some m) (fn : FnAt real mi m F) :
    (∃ G, FnAt real mi m G ∧ Covers G F.info.end.val) ∨
      (F.info.end.val + 1 = m.code.val.length ∧
        ∃ ins, m.code.val[F.info.end.val]? = some ins ∧ (ins.opcode.val = 1 ∨ ins.opcode.val = 3)) := by
  obtain ⟨rows, scanned, f, hf, cut⟩ := planned_cut fits at' fn.member fn.module
  obtain ⟨ins, found, op⟩ := LiftProgram.check_function_end_ok cut.ended
  have inside := (List.getElem?_eq_some_iff.mp found).1
  by_cases another : f + 1 < rows.val.length
  · refine .inl ?_
    obtain ⟨rows', scanned', planned⟩ := LiftPlanRows.planned_rows (d := false) real.prepares mi m at'
    have same : rows' = rows :=
      core.result.Result.Ok.inj (Result.ok_injective (scanned'.symm.trans scanned))
    subst same
    obtain ⟨info, member, module, start, index, stop⟩ := planned (f + 1) another
    have few := fits.plain.modulesFit
    have miIn : mi < real.beam.modules.val.length := (List.getElem?_eq_some_iff.mp at').1
    obtain ⟨G, rfl, fnG⟩ := fn_of_info fits at' member (by rw [module]; exact Nat.mod_eq_of_lt (by omega))
    have range := fnG.range fits at'
    have startIs : G.info.start.val = F.info.end.val := by
      rw [cut.stop, start]
      unfold LiftFuncRows.rowEnd
      rw [dif_pos another]
    have low := range.1
    have high := range.2.1
    exact ⟨G, fnG, le_of_eq startIs, by omega⟩
  · refine .inr ⟨?_, ins, found, ?_⟩
    · have stop := cut.stop
      unfold LiftFuncRows.rowEnd at stop
      rw [dif_neg another] at stop
      omega
    · rcases op with op | op
      · exact .inl (label_value op)
      · exact .inr (by rw [op]; simp [beam.opcodes.OP_INT_CODE_END])

/-- The instruction after a `func_info` is in a function. -/
theorem entry_covered {real : RealLift program} (fits : Fits real) {mi : Nat} {m : beam.BeamModule}
    (at' : real.beam.modules.val[mi]? = some m) {j : Nat} {ins : beam.BeamInstr}
    (code : m.code.val[j]? = some ins) (op : ins.opcode.val = 2) : ∃ G, FnAt real mi m G ∧ Covers G (j + 1) := by
  obtain ⟨rows, scanned, planned⟩ := LiftPlanRows.planned_rows (d := false) real.prepares mi m at'
  have is : ins.opcode = beam.opcodes.OP_FUNC_INFO :=
    UScalar.eq_of_val_eq (by rw [op]; simp [beam.opcodes.OP_FUNC_INFO])
  have marker : LiftScan.opcodeAt m.code j = some beam.opcodes.OP_FUNC_INFO := by
    simp only [LiftScan.opcodeAt, code, Option.map_some, is]
  have marked : j ∈ LiftScan.functionMarkers m.code m.code.val.length := by
    have inside := (List.getElem?_eq_some_iff.mp code).1
    simp [LiftScan.functionMarkers, inside, marker]
  rw [← (LiftScan.scan_functions_sound scanned).1] at marked
  obtain ⟨row, member, rowIs⟩ := List.mem_map.mp marked
  obtain ⟨f, hf, found⟩ := List.getElem_of_mem member
  obtain ⟨info, inPlan, module, start, index, stop⟩ := planned f hf
  have few := fits.plain.modulesFit
  have miIn : mi < real.beam.modules.val.length := (List.getElem?_eq_some_iff.mp at').1
  obtain ⟨G, rfl, fnG⟩ := fn_of_info fits at' inPlan (by rw [module]; exact Nat.mod_eq_of_lt (by omega))
  have range := fnG.range fits at'
  have here : G.info.info_idx.val = j := by rw [index, found]; exact rowIs
  have low := range.1
  have high := range.2.1
  exact ⟨G, fnG, by omega, by omega⟩

/-- **The point after a `func_info` is entered with no facts**, by every function that holds it. -/
theorem FnAt.entry_flow {real : RealLift program} (fits : Fits real) {mi : Nat} {m : beam.BeamModule} {F : Analyses}
    (at' : real.beam.modules.val[mi]? = some m) (fn : FnAt real mi m F) {j : Nat} {ins : beam.BeamInstr}
    (code : m.code.val[j]? = some ins) (op : ins.opcode.val = 2) (covers : Covers F (j + 1)) :
    ∃ types, Flow F.input F.base F.pruned F.fin (j + 1) types ∧ Bare types := by
  have range := fn.range fits at'
  have inModule := List.mem_of_getElem? at'
  have startLow := range.1
  have infoLow := range.2.1
  obtain ⟨low, high⟩ := covers
  by_cases first : F.info.start.val = j + 1
  · obtain ⟨types, flow, bare⟩ := fn.passes.flow_start (by omega)
    rw [first] at flow
    exact ⟨types, flow, bare⟩
  · have insideJ := (List.getElem?_eq_some_iff.mp code).1
    have getJ : m.code.val[j] = ins := (List.getElem?_eq_some_iff.mp code).2
    have isInfo : ins.opcode = 2#u16 :=
      UScalar.eq_of_val_eq (show ins.opcode.val = (2#u16 : U16).val from op)
    have here : j = F.info.info_idx.val :=
      (range.2.2.2.2 j insideJ (by omega) (by omega)).1 (by rw [getJ]; exact isInfo)
    -- the label after it
    have isLabel := range.2.2.2.1
    rw [← here] at isLabel
    unfold LiftF0Split.opAt at isLabel
    obtain ⟨next, nextAt, nextOp⟩ := Option.map_eq_some_iff.mp isLabel
    have labels := real_labels real inModule
    obtain ⟨w, arg, small⟩ := labels.1 (j + 1) next nextAt nextOp
    have count : m.label_count.val < 2 ^ 32 := by scalar_tac
    have wide : w.val < 2 ^ 32 := lt_trans small count
    have castIs : (UScalar.cast .U32 w).val = w.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt wide
    have starts : StartsLabel m (j + 1) (UScalar.cast .U32 w) := starts_of nextAt nextOp arg castIs.symm
    have read : LiftLiteral.readEntryLabel F.input F.info.info_idx = ok (UScalar.cast .U32 w) := by
      have fitsNext : F.info.info_idx.val + (1#usize : Usize).val ≤ UScalar.max .Usize := by
        have : F.info.info_idx.val + 1 ≤ m.code.val.length := by omega
        have := m.code.property
        scalar_tac
      obtain ⟨pc, sum, pcVal⟩ := uadd_ok F.info.info_idx 1#usize fitsNext
      have pcIs : pc.val = j + 1 := by rw [pcVal, ← here]; rfl
      unfold LiftLiteral.readEntryLabel
      rw [sum, bind_ok, fn.same, LiftRegisters.indexed_of_getElem? m.code pc next (by rw [pcIs]; exact nextAt),
        bind_ok, LiftRegisters.indexed_of_getElem? next.args 0#usize (.Unsigned w) arg, bind_ok]
      simp only [BeamcCore.Lift.ssa.lift.uval, bind_ok]
    obtain ⟨p, types, startsP, flow, bare⟩ := fn.passes.flow_entry read
    rw [fn.same] at startsP
    have pIs : p = j + 1 := starts_unique labels startsP starts
    rw [pIs] at flow
    exact ⟨types, flow, bare⟩

end BeamcProofs.Top.LiftTypedModule
