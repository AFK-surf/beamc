/-
**`DirectTailsLinked` for the real lifter output (`REFERENCE-F0`'s last premise).**

A direct tail call of the real program comes from a `call_ext_only` whose import resolved to a
program function (`FnLift.import` = `Callee.Direct c`); the F0 row invariant carries, for it, the
module's import entry `t` with `mc.imports[t] = Direct c` and the entry's arity equal to the
argument count (`LiftF0Compact.F0TermOk`'s `direct`, instantiated with `ImportedDirect`):
* the operands are `[u n, u t]` (`validate_module`'s kinds, `DecodeProj.call_ext_operands`), the
  import's arity is `n` (the narrow check's `callArity`), and `x_args` collects `n` registers;
* E1's `direct_imports_exported` (`DirectImports.direct_imports_exported_true`) gives
  `exportId mg fg n = some c` under the entry's linked atoms; the export's function is `c`'s row,
  boxed, of `n` parameters (`export_arity_of_lift`), and exported under its own atoms:
  `DirectTailOk`'s right disjunct.

Nothing reads a linkage: the statement holds of every lift the narrow check accepts
(`directTailsLinked_of_lift`), so `REFERENCE-F0` at a certified run (`General.reference_of_run`)
uses it under any external table.
-/
import BeamcProofs.Top.LiftHopF0Reference
import BeamcProofs.Top.LiftHopF0EntryAgree
import BeamcProofs.Top.DirectImports
import BeamcProofs.Top.ImportResolvesExportReal
import BeamcProofs.Top.DecodeProj
import BeamcProofs.Top.LiftHopSharedFacts
import BeamcProofs.Sim.BeamToSsa.LiftDirectCallSites

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Opt.Extracted

/-- A direct callee `c` some module of the program imports at arity `n`: the module's import entry
`t` resolves to `Direct c` and has arity `n`. -/
def ImportedDirect (beam : BeamcCore.Lift.beam.BeamProgram) (plan : BeamcCore.Lift.ssa.program.LiftPlan)
    (c : BeamcCore.Opt.ssa.FuncId) (n : Nat) : Prop :=
  ∃ (k t : Nat) (m : beamc_core.beam.BeamModule) (mc : BeamcCore.Opt.ssa.program.ModCtx)
    (e : beamc_core.beam.ImportEntry),
    beam.modules.val[k]? = some m ∧ plan.ctx.mods.val[k]? = some mc ∧
    mc.imports.val[t]? = some (.Direct c) ∧ m.imports.val[t]? = some e ∧ e.arity.val = n

/-- Every `call_ext_only` of a decoded module the narrow check accepts meets `ImportedDirect`. -/
theorem callsDirect_of_narrow {beam : BeamcCore.Lift.beam.BeamProgram} {core : BeamcCore.Opt.ssa.SsaProgram}
    {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    (decoded : ∀ m ∈ beam.modules.val, ∃ bytes d,
      beamc_core.beam.decode_module bytes = ok (.Ok d) ∧ m = stripReflection d)
    (narrow : BeamcCore.Lift.ssa.program.check_narrow beam core true = ok (.Ok ()))
    {k : Nat} {m : beamc_core.beam.BeamModule} {mc : BeamcCore.Opt.ssa.program.ModCtx}
    (atModule : beam.modules.val[k]? = some m) (atMc : plan.ctx.mods.val[k]? = some mc)
    {input : BeamcCore.Lift.ssa.lift.LiftInput} (inputM : input.m = m) (inputMc : input.mc = mc) :
    LiftF0Rows.CallsDirect (ImportedDirect beam plan) input := by
  intro ins mem op a0 a1 n i c st idx args at0 n0 at1 i1 imported collected
  rw [inputM] at mem
  rw [inputMc] at imported
  have mMem := List.mem_of_getElem? atModule
  obtain ⟨bytes, d, decodes, stripped⟩ := decoded m mMem
  have op78 : ins.opcode.val = 78 := by rw [op]; rfl
  obtain ⟨n', i', shape⟩ := DecodeProj.call_ext_operands decodes stripped mem op78
  change ins.args.val[0]? = some a0 at at0
  change ins.args.val[1]? = some a1 at at1
  rw [shape] at at0 at1
  obtain rfl := Option.some.inj at0
  obtain rfl := Option.some.inj at1
  simp only [BeamcCore.Lift.ssa.lift.uval] at n0 i1
  obtain rfl : n = n' := (Result.ok_injective n0).symm
  obtain rfl : i = i' := (Result.ok_injective i1).symm
  -- the import's arity
  obtain ⟨_, _, t, ht, tge, -⟩ := Narrow.check_narrow_ok' narrow
  obtain ⟨kIn, mEq⟩ := List.getElem?_eq_some_iff.mp atModule
  have tables := (DecodeProj.first_untabled_module_ok ht tge k kIn).1
  rw [mEq] at tables
  obtain ⟨e, atE, arity⟩ := tables.callArity ins mem op78 n i shape
  obtain ⟨modules, _⟩ := Narrow.check_narrow_ok narrow
  have small := (Narrow.narrow_instr_true ((modules m mMem).2.1 ins mem)).arity op n i shape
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

/-- **`DirectTailsLinked`** for every lift of decoded modules the narrow check accepts. -/
theorem directTailsLinked_of_lift {beam : BeamcCore.Lift.beam.BeamProgram} {core : BeamcCore.Opt.ssa.SsaProgram}
    {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    (lifts : BeamcCore.Lift.ssa.program.lift_program beam = ok (.Ok core))
    (prepares : BeamcCore.Lift.ssa.program.lift_prepare beam = ok (.Ok plan))
    (decoded : ∀ m ∈ beam.modules.val, ∃ bytes d,
      beamc_core.beam.decode_module bytes = ok (.Ok d) ∧ m = stripReflection d)
    (narrow : BeamcCore.Lift.ssa.program.check_narrow beam core true = ok (.Ok ())) :
    DirectTailsLinked core := by
  intro f member b bMember c args term
  obtain ⟨i, atI⟩ := List.getElem?_of_mem member
  obtain ⟨plan', prepared, _, lifted, _⟩ := LiftProgram.lift_program_tables lifts
  obtain rfl : plan = plan' := by
    have h := prepares.symm.trans prepared
    exact Std.core.result.Result.Ok.inj (Result.ok_injective h)
  obtain ⟨index, indexVal⟩ : ∃ index : Usize, index.val = i :=
    ⟨⟨BitVec.ofNat _ i⟩, by
      simp only [UScalar.val]; rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by have := core.functions.property; have := (List.getElem?_eq_some_iff.mp atI).1; scalar_tac)⟩
  obtain ⟨_, _, run, _⟩ :=
    (LiftProgram.lift_program_functions_rows lifted).2 index f (by rw [indexVal]; exact atI)
  -- the rows, with `ImportedDirect` at direct tail calls
  obtain ⟨modules, _, few, ranges⟩ := Narrow.check_narrow_ok narrow
  have rows := LiftF0Rows.lift_function_f0 (direct := ImportedDirect beam plan)
    (LiftFuncRows.f0Function_of_ranges prepares
      (fun m mem ins insMem => Narrow.narrow_instr_true ((modules m mem).2.1 ins insMem))
      (fun m mem => (ranges m mem).1) few _)
    (fun _ _ _ _ atModule atMc => callsDirect_of_narrow decoded narrow atModule atMc rfl rfl) run
  have out := (rows b bMember).2
  rw [term] at out
  simp only [LiftF0Compact.F0TermOut] at out
  obtain ⟨k, t, m, mc, e, atModule, atMc, atC, atE, arity⟩ := out
  -- the export the import resolves to
  obtain ⟨planD, preparedD, direct⟩ := LiftProgram.lift_program_direct lifts
  obtain rfl : plan = planD := by
    have h := prepares.symm.trans preparedD
    exact Std.core.result.Result.Ok.inj (Result.ok_injective h)
  obtain ⟨e', mg, fg, atE', -, -, found⟩ := DirectImports.direct_imports_exported_true direct k m mc atModule
    (by simpa only [BeamcProofs.Ssa.deref_val] using atMc) t c atC
  have selected : (CoreToFullSsa.programLink core).exportId mg.val fg.val e'.arity.val = some c := by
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

/-- **`DirectTailsLinked`** for every real lifter output the narrow certified build accepts
(`REFERENCE-F0`'s direct tail calls): each goes to the boxed export its import names, under the
export's own id. -/
theorem directTailsLinked_of_real {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core)
    (narrow : BeamcCore.Lift.ssa.program.check_narrow real.beam core true = ok (.Ok ())) :
    DirectTailsLinked core :=
  directTailsLinked_of_lift real.lifts real.prepares real.decoded narrow

end BeamcProofs.Top.LiftHopGeneric
