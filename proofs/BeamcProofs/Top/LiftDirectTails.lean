/-
**`DirectTailsLinked` for the real lifter output (`REFERENCE-F0`'s last premise).**

A direct tail call of the real program comes from a local tail call (`call_last` / `call_only`,
`LocalDirect`) or from a remote one (`call_ext_last` / `call_ext_only`, `ImportedDirect`); a non-tail
one comes from `call` or `call_ext`, with the same two cases.

A local tail call names a label whose row is a boxed function of the caller's module
(`local_callee_shape`); the validator makes that label the entry after a `func_info` of the call's
arity (`Frontend.validated_local_call`), and labels are unique, so the callee has the call's
arity: `DirectTailOk`'s left disjunct.

A remote call has an import that resolved to a
program function (`FnLift.import` = `Callee.Direct c`); the F0 row invariant carries, for it, the
module's import entry `t` with `mc.imports[t] = Direct c` and the entry's arity equal to the
argument count (`LiftF0Compact.F0TermOk`'s `direct`, instantiated with `ImportedDirect`):
* the operands are `[u n, u t]` (`validate_module`'s kinds, `DecodeProj.call_ext_operands`;
  `call_ext_last` has the frame size after them), the import's arity is `n` (the narrow check's
  `callArity` for `call_ext_only`, the validator for the other two, `DecodeProj.decoded_call_ext`), and `x_args` collects `n` registers;
* E1's `direct_imports_exported` (`DirectImports.direct_imports_exported_true`) gives
  `exportId mg fg n = some c` under the entry's linked atoms; the export's function is `c`'s row,
  boxed, of `n` parameters (`export_arity_of_lift`), and exported under its own atoms:
  `DirectTailOk`'s right disjunct.

Nothing reads a linkage: the statement holds of every lift the narrow check accepts
(`directTailsLinked_of_lift`), so `REFERENCE-F0` at a certified run (`General.refFunctions_of_run`)
uses it under any external table.
-/
import BeamcProofs.Top.LiftHopF0Reference
import BeamcProofs.Top.LiftHopF0EntryAgree
import BeamcProofs.Top.DirectImports
import BeamcProofs.Top.ImportResolvesExportReal
import BeamcProofs.Top.DecodeProjCall
import BeamcProofs.Top.LiftHopSharedFacts
import BeamcProofs.Sim.BeamToSsa.LiftDirectCallSites
import BeamcProofs.Top.LiftLocalCallee
import BeamcProofs.Top.LiftHopF0CallArity
import BeamcProofs.Sim.BeamToSsa.LiftNarrowRows
import Batteries.Tactic.OpenPrivate

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Opt.Extracted

open private local_callee_row linked_row from BeamcProofs.Sim.BeamToSsa.LiftDirectCallSites

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

/-- A direct callee `c` of arity `n` in the module of atom `atom`: a boxed linked function with
`n` parameters (a local call's callee, `DirectTailOk`'s left disjunct). -/
def LocalDirect (core : BeamcCore.Opt.ssa.SsaProgram) (atom : Nat) (c : BeamcCore.Opt.ssa.FuncId)
    (n : Nat) : Prop :=
  ∃ g pc, (CoreToFullSsa.programLink (funIndex := none) core).callee c = some (g, pc) ∧ g.conv = .Boxed ∧
    g.param_types.val.length = n ∧ g.mod_atom.val = atom

/-- A direct callee `c` some module of the program imports at arity `n`: the module's import entry
`t` resolves to `Direct c` and has arity `n`. -/
def ImportedDirect (beam : BeamcCore.Lift.beam.BeamProgram) (plan : BeamcCore.Lift.ssa.program.LiftPlan)
    (c : BeamcCore.Opt.ssa.FuncId) (n : Nat) : Prop :=
  ∃ (k t : Nat) (m : beamc_core.beam.BeamModule) (mc : BeamcCore.Opt.ssa.program.ModCtx)
    (e : beamc_core.beam.ImportEntry),
    beam.modules.val[k]? = some m ∧ plan.ctx.mods.val[k]? = some mc ∧
    mc.imports.val[t]? = some (.Direct c) ∧ m.imports.val[t]? = some e ∧ e.arity.val = n

/-- Every local call of a lifted module the narrow check accepts meets `LocalDirect` at the
module's atom, every remote call meets `ImportedDirect`. -/
theorem callsDirect_of_narrow {beam : BeamcCore.Lift.beam.BeamProgram} {core : BeamcCore.Opt.ssa.SsaProgram}
    {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    {mode : Std.U64} (lifts : BeamcCore.Lift.ssa.program.lift_program_mode beam mode = ok (.Ok core))
    (prepares : BeamcCore.Lift.ssa.program.lift_prepare beam = ok (.Ok plan))
    (decoded : ∀ m ∈ beam.modules.val, ∃ bytes d,
      beamc_core.beam.decode_module bytes = ok (.Ok d) ∧ m = stripReflection d)
    (narrow : BeamcCore.Lift.ssa.program.check_narrow beam core true = ok (.Ok ()))
    {k : Nat} {m : beamc_core.beam.BeamModule} {mc : BeamcCore.Opt.ssa.program.ModCtx}
    (atModule : beam.modules.val[k]? = some m) (atMc : plan.ctx.mods.val[k]? = some mc)
    (kSmall : k < 2 ^ 32)
    {input : BeamcCore.Lift.ssa.lift.LiftInput} (inputM : input.m = m) (inputMc : input.mc = mc) :
    LiftF0Rows.CallsDirect (fun c n => ImportedDirect beam plan c n ∨ LocalDirect core mc.mod_atom.val c n)
      (fun _ _ => True) input := by
  refine ⟨fun ins mem op a0 a1 n i c st idx args at0 n0 at1 i1 imported collected => .inl ?_,
    fun ins mem op a0 a1 n l c st idx args at0 n0 at1 l1 resolved collected => .inr ?_, by intros; trivial⟩
  swap
  · -- a local call
    obtain ⟨labelAt, named⟩ := local_callee_row resolved
    rw [inputMc] at labelAt
    rw [inputM] at mem
    obtain ⟨info, g, tpc, bytes, d, fi, ins1, w, i1, _, _, _, _, calleeAt, gMod, boxed, params,
      decodedRun, mEq, fiAt, fop, farg, arityEq, _, _, i1v, lab1⟩ :=
      local_callee_shape lifts prepares decoded atModule atMc kSmall labelAt named
    have mMem := List.mem_of_getElem? atModule
    have f0 := (Narrow.narrow_instr_true (((Narrow.check_narrow_ok narrow).1 m mMem).1 ins mem)).admitted
      (by rcases op with o | o | o <;> rw [o] <;> decide)
    obtain ⟨a, l', shape, small⟩ : ∃ (a : U64) (l' : U32),
        (ins.args.val[0]? = some (.Unsigned a) ∧ ins.args.val[1]? = some (.Label l')) ∧ a.val ≤ 255 := by
      rcases op with o | o | o
      · obtain ⟨a, l', h, small⟩ := f0.call o
        exact ⟨a, l', by simp [h], small⟩
      · obtain ⟨a, l', _, h, small⟩ := f0.callLast o
        exact ⟨a, l', by simp [h], small⟩
      · obtain ⟨a, l', h, small⟩ := f0.callOnly o
        exact ⟨a, l', by simp [h], small⟩
    change ins.args.val[0]? = some a0 at at0
    change ins.args.val[1]? = some a1 at at1
    rw [shape.1] at at0
    rw [shape.2] at at1
    obtain rfl := Option.some.inj at0
    obtain rfl := Option.some.inj at1
    simp only [BeamcCore.Lift.ssa.lift.uval] at n0
    obtain rfl : n = a := (Result.ok_injective n0).symm
    simp only [BeamcCore.Lift.ssa.lift.label_of] at l1
    obtain rfl : l = l' := (Result.ok_injective l1).symm
    -- the validator: the label is the entry after a `func_info` of the call's arity
    have opc : ins.opcode = beamc_core.beam.opcodes.OP_CALL ∨ ins.opcode = beamc_core.beam.opcodes.OP_CALL_LAST ∨
        ins.opcode = beamc_core.beam.opcodes.OP_CALL_ONLY := by
      rcases op with o | o | o
      · left; rw [o]; unfold beamc_core.beam.opcodes.OP_CALL; rfl
      · right; left; rw [o]; unfold beamc_core.beam.opcodes.OP_CALL_LAST; rfl
      · right; right; rw [o]; unfold beamc_core.beam.opcodes.OP_CALL_ONLY; rfl
    rw [mEq] at mem
    obtain ⟨k', fi', nfi, i1', fiAt', _, farg', i1v', lab', nv⟩ :=
      Frontend.validated_local_call (Frontend.decode_module_validated decodedRun) mem opc shape.1 shape.2
    obtain ⟨dv, hl, _⟩ := Frontend.decode_module_operands decodedRun
    obtain rfl : i1' = i1 := Frontend.check_labels_label_of_unique hl lab' lab1
    have kEq : k' = info.info_idx.val := by omega
    subst kEq
    rw [fiAt] at fiAt'
    obtain rfl := Option.some.inj fiAt'
    rw [farg] at farg'
    obtain rfl : w = nfi := by
      have := Option.some.inj farg'
      injection this
    have arity : info.arity.val = n.val := by
      rw [arityEq, UScalar.cast_val_eq, ← nv]
      exact Nat.mod_eq_of_lt (by have : (2:ℕ) ^ UScalarTy.U32.numBits = 4294967296 := rfl; omega)
    have width := (LiftReachableFrames.collected_bindings (LiftReachableFrames.collected_args collected)).1
    rw [LiftReachableFrames.arity_cast small] at width
    exact ⟨g, tpc, calleeAt, boxed, by rw [params, arity, width], gMod⟩
  rw [inputM] at mem
  rw [inputMc] at imported
  have mMem := List.mem_of_getElem? atModule
  obtain ⟨bytes, d, decodes, stripped⟩ := decoded m mMem
  -- the operands, the import's arity and its bound
  obtain ⟨n', i', e, shape0, shape1, atE, arity, small⟩ : ∃ (n' i' : U64) (e : beamc_core.beam.ImportEntry),
      ins.args.val[0]? = some (.Unsigned n') ∧ ins.args.val[1]? = some (.Unsigned i') ∧
      m.imports.val[i'.val]? = some e ∧ e.arity.val = n'.val ∧ n'.val ≤ 255 := by
    rcases op with op | op | op
    · obtain ⟨n, i, rest, e, args, _, atE, arity, small⟩ :=
        DecodeProj.decoded_call_ext decodes stripped mem (.inl (by rw [op]; rfl))
      exact ⟨n, i, e, by simp [args], by simp [args], atE, arity, small⟩
    · obtain ⟨n, i, rest, e, args, _, atE, arity, small⟩ :=
        DecodeProj.decoded_call_ext decodes stripped mem (.inr (by rw [op]; rfl))
      exact ⟨n, i, e, by simp [args], by simp [args], atE, arity, small⟩
    · have op78 : ins.opcode.val = 78 := by rw [op]; rfl
      obtain ⟨n, i, shape⟩ := DecodeProj.call_ext_operands decodes stripped mem op78
      obtain ⟨_, _, t, ht, tge, -⟩ := Narrow.check_narrow_ok' narrow
      obtain ⟨kIn, mEq⟩ := List.getElem?_eq_some_iff.mp atModule
      have tables := (DecodeProj.first_untabled_module_ok ht tge k kIn).1
      rw [mEq] at tables
      obtain ⟨e, atE, arity⟩ := tables.callArity ins mem op78 n i shape
      obtain ⟨modules, _⟩ := Narrow.check_narrow_ok narrow
      have small := ((Narrow.narrow_instr_true ((modules m mMem).1 ins mem)).admitted_at op (by decide)).arity op n i shape
      exact ⟨n, i, e, by simp [shape], by simp [shape], atE, arity, small⟩
  change ins.args.val[0]? = some a0 at at0
  change ins.args.val[1]? = some a1 at at1
  rw [shape0] at at0
  rw [shape1] at at1
  obtain rfl := Option.some.inj at0
  obtain rfl := Option.some.inj at1
  simp only [BeamcCore.Lift.ssa.lift.uval] at n0 i1
  obtain rfl : n = n' := (Result.ok_injective n0).symm
  obtain rfl : i = i' := (Result.ok_injective i1).symm
  -- the import index
  have castI : (UScalar.cast .Usize i).val = i.val := by
    have inside := (List.getElem?_eq_some_iff.mp atE).1
    have := m.imports.property
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  rw [castI] at imported
  -- the collected arguments
  have width := (LiftReachableFrames.collected_bindings (LiftReachableFrames.collected_args collected)).1
  rw [LiftReachableFrames.arity_cast small] at width
  exact ⟨k, i.val, m, mc, e, atModule, atMc, imported, atE, by rw [arity, width]⟩

/-- A direct callee the rows of a lift the narrow check accepts name (`ImportedDirect` or
`LocalDirect` at the caller's atom, for `n` arguments) is one the reference translation accepts for a
call with `n` arguments: a boxed linked function of that arity, in the caller's module or exported
under its own id. -/
theorem directTailOk_of_direct {beam : BeamcCore.Lift.beam.BeamProgram} {core : BeamcCore.Opt.ssa.SsaProgram}
    {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    {mode : Std.U64} (lifts : BeamcCore.Lift.ssa.program.lift_program_mode beam mode = ok (.Ok core))
    (prepares : BeamcCore.Lift.ssa.program.lift_prepare beam = ok (.Ok plan))
    (decoded : ∀ m ∈ beam.modules.val, ∃ bytes d,
      beamc_core.beam.decode_module bytes = ok (.Ok d) ∧ m = stripReflection d)
    (narrow : BeamcCore.Lift.ssa.program.check_narrow beam core true = ok (.Ok ()))
    {f : BeamcCore.Opt.ssa.SsaFunction} {c : BeamcCore.Opt.ssa.FuncId} {args : List BeamcCore.Opt.ssa.ValId}
    (named : ImportedDirect beam plan c args.length ∨ LocalDirect core f.mod_atom.val c args.length) :
    CoreToFullSsa.DirectTailOk (CoreToFullSsa.programLink (funIndex := none) core) f c args := by
  obtain ⟨plan', prepared, _, lifted, _⟩ := LiftProgram.lift_program_tables lifts
  obtain rfl : plan = plan' := by
    have h := prepares.symm.trans prepared
    exact Std.core.result.Result.Ok.inj (Result.ok_injective h)
  rcases named with ⟨k, t, m, mc, e, atModule, atMc, atC, atE, arity⟩ | ⟨g, pc, calleeAt, boxed, len, gMod⟩
  swap
  · exact ⟨g, pc, calleeAt, boxed, len, .inl gMod⟩
  -- the export the import resolves to
  obtain ⟨planD, preparedD, direct⟩ := LiftProgram.lift_program_direct lifts
  obtain rfl : plan = planD := by
    have h := prepares.symm.trans preparedD
    exact Std.core.result.Result.Ok.inj (Result.ok_injective h)
  obtain ⟨e', mg, fg, atE', -, -, found⟩ := DirectImports.direct_imports_exported_true direct k m mc atModule
    (by simpa only [BeamcProofs.Ssa.deref_val] using atMc) t c atC
  have selected : (CoreToFullSsa.programLink (funIndex := none) core).exportId mg.val fg.val e'.arity.val = some c := by
    rw [CoreToFullSsa.programLink_exportId]
    simpa only [BeamcProofs.Ssa.deref_val] using found
  rw [atE] at atE'
  obtain rfl := Option.some.inj atE'
  obtain ⟨g, info, gAt, gid, gMod, gFun, infoAt⟩ := export_function_named_of_lift lifts prepares selected
  obtain ⟨pc, calleeAt⟩ := CoreToFullSsa.programLink_callee_of_function gAt gid
  have boxed := function_boxed_of_lift lifts gAt
  -- the export's arity
  have fewModules : beam.modules.val.length ≤ 2 ^ 32 := by
    obtain ⟨⟨_, _, bound, _⟩, _⟩ := Narrow.check_narrow_ok' narrow
    omega
  have infoArity := export_arity_of_lift BootExportNarrow.labelsUniqueF0 lifts prepares decoded fewModules
    (LiftFunctionCount.lift_program_ids_nodup lifts) selected infoAt
  -- the callee's parameters
  have cIn := (List.getElem?_eq_some_iff.mp gAt).1
  obtain ⟨cIndex, cIndexVal⟩ : ∃ cIndex : Usize, cIndex.val = c.val :=
    ⟨⟨BitVec.ofNat _ c.val⟩, by
      simp only [UScalar.val]; rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by have := core.functions.property; scalar_tac)⟩
  obtain ⟨_, _, gRun, _⟩ :=
    (LiftProgram.lift_program_functions_rows lifted).2 cIndex g (by rw [cIndexVal]; exact gAt)
  obtain ⟨info', _, _, info'At, _, _, _, _, _, _, _, params, _⟩ := LiftFunction.lift_function_metadata gRun
  have castC : (UScalar.cast .U32 cIndex).val = c.val := by
    rw [UScalar.cast_val_eq, cIndexVal]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  rw [castC, infoAt] at info'At
  obtain rfl := Option.some.inj info'At
  refine ⟨g, pc, calleeAt, boxed, ?_, .inr ?_⟩
  · rw [params, List.length_replicate, infoArity, ← arity]
  · rw [gMod, gFun, ← arity]
    exact selected


/-- The rows of a lift of decoded modules the narrow check accepts, with `ImportedDirect` or
`LocalDirect` (at the function's atom) at every direct call. -/
theorem rows_of_lift {beam : BeamcCore.Lift.beam.BeamProgram} {core : BeamcCore.Opt.ssa.SsaProgram}
    {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    {mode : Std.U64} (lifts : BeamcCore.Lift.ssa.program.lift_program_mode beam mode = ok (.Ok core))
    (prepares : BeamcCore.Lift.ssa.program.lift_prepare beam = ok (.Ok plan))
    (decoded : ∀ m ∈ beam.modules.val, ∃ bytes d,
      beamc_core.beam.decode_module bytes = ok (.Ok d) ∧ m = stripReflection d)
    (narrow : BeamcCore.Lift.ssa.program.check_narrow beam core true = ok (.Ok ()))
    (noTry : ∀ m ∈ beam.modules.val, ∀ ins ∈ m.code.val, LiftF0Rows.NoTry ins)
    {f : BeamcCore.Opt.ssa.SsaFunction} (member : f ∈ core.functions.val) :
    ∀ blk ∈ f.blocks.val,
      (∀ ins ∈ blk.instrs.val,
        LiftF0Compact.F0Emit (fun c n => ImportedDirect beam plan c n ∨ LocalDirect core f.mod_atom.val c n)
          (fun _ _ => True) ins) ∧
      LiftF0Compact.F0TermOut (fun c n => ImportedDirect beam plan c n ∨ LocalDirect core f.mod_atom.val c n)
        blk.term := by
  obtain ⟨i, atI⟩ := List.getElem?_of_mem member
  obtain ⟨plan', prepared, _, lifted, _⟩ := LiftProgram.lift_program_tables lifts
  obtain rfl : plan = plan' := by
    have h := prepares.symm.trans prepared
    exact Std.core.result.Result.Ok.inj (Result.ok_injective h)
  obtain ⟨index, indexVal⟩ : ∃ index : Usize, index.val = i :=
    ⟨⟨BitVec.ofNat _ i⟩, by
      simp only [UScalar.val]; rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by have := core.functions.property; have := (List.getElem?_eq_some_iff.mp atI).1; scalar_tac)⟩
  obtain ⟨lits, _, run, _⟩ :=
    (LiftProgram.lift_program_functions_rows lifted).2 index f (by rw [indexVal]; exact atI)
  obtain ⟨infoF, _, mcF, infoFAt, _, mcFAt, _, fMod, _⟩ := LiftFunction.lift_function_metadata run
  obtain ⟨modules, _, few, ranges⟩ := Narrow.check_narrow_ok narrow
  exact LiftF0Rows.lift_function_f0
    (direct := fun c n => ImportedDirect beam plan c n ∨ LocalDirect core f.mod_atom.val c n)
    (made := fun _ _ => True)
    (LiftFuncRows.f0Function_of_ranges prepares
      (fun m mem ins insMem => Narrow.narrow_instr_true ((modules m mem).1 ins insMem))
      noTry
      (fun m mem => (ranges m mem).1) few _)
    (fun info _ mc atInfo atModule atMc => by
      rw [infoFAt] at atInfo
      obtain rfl := Option.some.inj atInfo
      rw [mcFAt] at atMc
      obtain rfl := Option.some.inj atMc
      rw [fMod]
      exact callsDirect_of_narrow lifts prepares decoded narrow atModule mcFAt infoF.module.hBounds rfl rfl) run

/-- Handler-tolerant `rows_of_lift`: uses `LiftNarrowRows.lift_function_direct`, with no
`admitted_not_push` / `admitted_not_handler` / `f0Function_of_ranges` premise. -/
private theorem rows_of_lift_narrow {beam : BeamcCore.Lift.beam.BeamProgram}
    {core : BeamcCore.Opt.ssa.SsaProgram} {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    {mode : Std.U64} (lifts : BeamcCore.Lift.ssa.program.lift_program_mode beam mode = ok (.Ok core))
    (prepares : BeamcCore.Lift.ssa.program.lift_prepare beam = ok (.Ok plan))
    (decoded : ∀ m ∈ beam.modules.val, ∃ bytes d,
      beamc_core.beam.decode_module bytes = ok (.Ok d) ∧ m = stripReflection d)
    (narrow : BeamcCore.Lift.ssa.program.check_narrow beam core true = ok (.Ok ()))
    {f : BeamcCore.Opt.ssa.SsaFunction} (member : f ∈ core.functions.val) :
    ∀ blk ∈ f.blocks.val,
      (∀ ins ∈ blk.instrs.val,
        LiftNarrowCall.DirectRow
          (fun c n => ImportedDirect beam plan c n ∨ LocalDirect core f.mod_atom.val c n)
          (fun _ _ => True) ins) ∧
      LiftNarrowCall.DirectTerm
        (fun c n => ImportedDirect beam plan c n ∨ LocalDirect core f.mod_atom.val c n) blk.term := by
  obtain ⟨i, atI⟩ := List.getElem?_of_mem member
  obtain ⟨plan', prepared, _, lifted, _⟩ := LiftProgram.lift_program_tables lifts
  obtain rfl : plan = plan' := by
    have h := prepares.symm.trans prepared
    exact Std.core.result.Result.Ok.inj (Result.ok_injective h)
  obtain ⟨index, indexVal⟩ : ∃ index : Usize, index.val = i :=
    ⟨⟨BitVec.ofNat _ i⟩, by
      simp only [UScalar.val]; rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by have := core.functions.property; have := (List.getElem?_eq_some_iff.mp atI).1; scalar_tac)⟩
  obtain ⟨lits, _, run, _⟩ :=
    (LiftProgram.lift_program_functions_rows lifted).2 index f (by rw [indexVal]; exact atI)
  obtain ⟨infoF, _, mcF, infoFAt, _, mcFAt, _, fMod, _⟩ := LiftFunction.lift_function_metadata run
  obtain ⟨modules, _, _, _⟩ := Narrow.check_narrow_ok narrow
  exact LiftNarrowRows.lift_function_direct
    (direct := fun c n => ImportedDirect beam plan c n ∨ LocalDirect core f.mod_atom.val c n)
    (made := fun _ _ => True)
    (fun info m mc atInfo atModule atMc => by
      rw [infoFAt] at atInfo
      obtain rfl := Option.some.inj atInfo
      rw [mcFAt] at atMc
      obtain rfl := Option.some.inj atMc
      rw [fMod]
      have cd := callsDirect_of_narrow lifts prepares decoded narrow atModule mcFAt infoF.module.hBounds
        (input := ⟨alloc.vec.Vec.deref plan.ctx.atoms.names, plan.ctx.extra, m, mcF, alloc.vec.Vec.deref lits⟩) rfl rfl
      refine ⟨cd.1, cd.2.1, fun ins insMem op => ⟨fun x at2 => ?_, by intros; trivial⟩⟩
      have mMem := List.mem_of_getElem? atModule
      obtain ⟨_, _, l, hshape, _⟩ :=
        (Narrow.narrow_instr_true ((modules m mMem).1 ins insMem)).makeFun op
      rw [hshape] at at2
      simp at at2
      exact ⟨l, at2.symm⟩)
    run

/-- **`DirectTailsLinked`** for every lift of decoded modules the narrow check accepts. -/
theorem directTailsLinked_of_lift {beam : BeamcCore.Lift.beam.BeamProgram} {core : BeamcCore.Opt.ssa.SsaProgram}
    {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    {mode : Std.U64} (lifts : BeamcCore.Lift.ssa.program.lift_program_mode beam mode = ok (.Ok core))
    (prepares : BeamcCore.Lift.ssa.program.lift_prepare beam = ok (.Ok plan))
    (decoded : ∀ m ∈ beam.modules.val, ∃ bytes d,
      beamc_core.beam.decode_module bytes = ok (.Ok d) ∧ m = stripReflection d)
    (narrow : BeamcCore.Lift.ssa.program.check_narrow beam core true = ok (.Ok ())) :
    DirectTailsLinked core := by
  intro f member b bMember c args term
  have out := (rows_of_lift_narrow lifts prepares decoded narrow member b bMember).2
  rw [term] at out
  simp only [LiftNarrowCall.DirectTerm] at out
  exact directTailOk_of_direct lifts prepares decoded narrow out

/-- **`DirectCallsLinked`** for every lift of decoded modules the narrow check accepts: a non-tail
direct call names a callee `DirectTailOk` accepts, and every installed function returns one term
(`BoxedFunctions.of_program`). -/
theorem directCallsLinked_of_lift {beam : BeamcCore.Lift.beam.BeamProgram} {core : BeamcCore.Opt.ssa.SsaProgram}
    {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    {mode : Std.U64} (lifts : BeamcCore.Lift.ssa.program.lift_program_mode beam mode = ok (.Ok core))
    (prepares : BeamcCore.Lift.ssa.program.lift_prepare beam = ok (.Ok plan))
    (decoded : ∀ m ∈ beam.modules.val, ∃ bytes d,
      beamc_core.beam.decode_module bytes = ok (.Ok d) ∧ m = stripReflection d)
    (narrow : BeamcCore.Lift.ssa.program.check_narrow beam core true = ok (.Ok ())) :
    DirectCallsLinked core := by
  intro f member b bMember dsts c args inside
  have emit := (rows_of_lift_narrow lifts prepares decoded narrow member b bMember).1 _ inside
  simp only [LiftNarrowCall.DirectRow] at emit
  refine ⟨directTailOk_of_direct lifts prepares decoded narrow emit.2, fun g pc callee => ?_⟩
  rw [(LiftReachableFrames.BoxedFunctions.of_program lifts c g (linked_row callee)).2]
  rfl

/-- **`DirectTailsLinked`** for every real lifter output the narrow certified build accepts
(`REFERENCE-F0`'s direct tail calls): each goes to the boxed export its import names, under the
export's own id. -/
theorem directTailsLinked_of_real {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core)
    (narrow : BeamcCore.Lift.ssa.program.check_narrow real.beam core true = ok (.Ok ())) :
    DirectTailsLinked core :=
  directTailsLinked_of_lift real.lifts real.prepares real.decoded narrow

/-- **`DirectCallsLinked`** for every real lifter output the narrow certified build accepts. -/
theorem directCallsLinked_of_real {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core)
    (narrow : BeamcCore.Lift.ssa.program.check_narrow real.beam core true = ok (.Ok ())) :
    DirectCallsLinked core :=
  directCallsLinked_of_lift real.lifts real.prepares real.decoded narrow

/-- Handler-tolerant `directTailsLinked_of_lift_narrow` (kept as alias for callers of
`directTailsLinked_of_lift` after `#2508`). -/
theorem directTailsLinked_of_lift_narrow {beam : BeamcCore.Lift.beam.BeamProgram}
    {core : BeamcCore.Opt.ssa.SsaProgram} {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    {mode : Std.U64} (lifts : BeamcCore.Lift.ssa.program.lift_program_mode beam mode = ok (.Ok core))
    (prepares : BeamcCore.Lift.ssa.program.lift_prepare beam = ok (.Ok plan))
    (decoded : ∀ m ∈ beam.modules.val, ∃ bytes d,
      beamc_core.beam.decode_module bytes = ok (.Ok d) ∧ m = stripReflection d)
    (narrow : BeamcCore.Lift.ssa.program.check_narrow beam core true = ok (.Ok ())) :
    DirectTailsLinked core := by
  intro f member b bMember c args term
  have out := (rows_of_lift_narrow lifts prepares decoded narrow member b bMember).2
  rw [term] at out
  simp only [LiftNarrowCall.DirectTerm] at out
  exact directTailOk_of_direct lifts prepares decoded narrow out

/-- Handler-tolerant `directCallsLinked_of_lift_narrow`. -/
theorem directCallsLinked_of_lift_narrow {beam : BeamcCore.Lift.beam.BeamProgram}
    {core : BeamcCore.Opt.ssa.SsaProgram} {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    {mode : Std.U64} (lifts : BeamcCore.Lift.ssa.program.lift_program_mode beam mode = ok (.Ok core))
    (prepares : BeamcCore.Lift.ssa.program.lift_prepare beam = ok (.Ok plan))
    (decoded : ∀ m ∈ beam.modules.val, ∃ bytes d,
      beamc_core.beam.decode_module bytes = ok (.Ok d) ∧ m = stripReflection d)
    (narrow : BeamcCore.Lift.ssa.program.check_narrow beam core true = ok (.Ok ())) :
    DirectCallsLinked core := by
  intro f member b bMember dsts c args inside
  have emit := (rows_of_lift_narrow lifts prepares decoded narrow member b bMember).1 _ inside
  simp only [LiftNarrowCall.DirectRow] at emit
  refine ⟨directTailOk_of_direct lifts prepares decoded narrow emit.2, fun g pc callee => ?_⟩
  rw [(LiftReachableFrames.BoxedFunctions.of_program lifts c g (linked_row callee)).2]
  rfl

/-- Handler-tolerant `DirectCallOk` for caught direct calls (`CallDirect _ _ _ (some _)`). -/
theorem directCallsExcLinked_of_lift_narrow {beam : BeamcCore.Lift.beam.BeamProgram}
    {core : BeamcCore.Opt.ssa.SsaProgram} {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    {mode : Std.U64} (lifts : BeamcCore.Lift.ssa.program.lift_program_mode beam mode = ok (.Ok core))
    (prepares : BeamcCore.Lift.ssa.program.lift_prepare beam = ok (.Ok plan))
    (decoded : ∀ m ∈ beam.modules.val, ∃ bytes d,
      beamc_core.beam.decode_module bytes = ok (.Ok d) ∧ m = stripReflection d)
    (narrow : BeamcCore.Lift.ssa.program.check_narrow beam core true = ok (.Ok ()))
    {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
    {f : BeamcCore.Opt.ssa.SsaFunction} (member : f ∈ core.functions.val)
    {b : BeamcCore.Opt.ssa.SsaBlock} (bMember : b ∈ f.blocks.val)
    {dsts : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {c : BeamcCore.Opt.ssa.FuncId}
    {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {e : BeamcCore.Opt.ssa.BlockId}
    (inside : BeamcCore.Opt.ssa.SsaInstr.CallDirect dsts c args (some e) ∈ b.instrs.val) :
    BeamcProofs.Opt.Extracted.CoreToFullSsa.DirectCallOk
      (BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink core funIndex) f c args.val := by
  have emit := (rows_of_lift_narrow lifts prepares decoded narrow member b bMember).1 _ inside
  simp only [LiftNarrowCall.DirectRow] at emit
  refine ⟨directTailOk_of_direct lifts prepares decoded narrow emit.2, fun g pc callee => ?_⟩
  rw [(LiftReachableFrames.BoxedFunctions.of_program lifts c g (linked_row callee)).2]
  rfl

end BeamcProofs.Top.LiftHopGeneric
