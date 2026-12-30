import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftHopF0ExportEntry
import BeamcProofs.Top.ImportResolvesExportTerm
import BeamcProofs.Sim.BeamToSsa.LiftPreparedLabels
import BeamcProofs.Sim.BeamToSsa.LiftFunctionCount

/-! # The function a module's label row names

A local call (`call` / `call_last` / `call_only`) names a label `lab`; the lifter resolves it
through the module's label table (`local_callee`: `label_func[lab] = callee`). That row was
registered from the `func_info` right before the label (`PrepareExports.Shaped`): `callee` is a
boxed program function of the module, its arity is the `func_info`'s, and in the decoded module the
instruction after that `func_info` is the `label` defining `lab` (`label_of`). Both the source entry
(`LOCAL-ENTRY-F0`) and the reference translation's local direct tails (`DirectTailsLinked`) start
from here. -/

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa

open private functions_fit from BeamcProofs.Top.LiftHopF0ExportEntry

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

set_option maxHeartbeats 2000000 in
/-- **The function a label row names**, with its `func_info` and entry label in the decoded
module. -/
theorem local_callee_shape {beam : BeamcCore.Lift.beam.BeamProgram} {core : BeamcCore.Opt.ssa.SsaProgram}
    {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    {mode : Std.U64} (lifts : BeamcCore.Lift.ssa.program.lift_program_mode beam mode = ok (.Ok core))
    (prepares : BeamcCore.Lift.ssa.program.lift_prepare beam = ok (.Ok plan))
    (decoded : ∀ m ∈ beam.modules.val, ∃ bytes d,
      beamc_core.beam.decode_module bytes = ok (.Ok d) ∧ m = stripReflection d)
    {k : Nat} {m : beamc_core.beam.BeamModule}
    {mc : BeamcCore.Opt.ssa.program.ModCtx} (atM : beam.modules.val[k]? = some m)
    (atMc : plan.ctx.mods.val[k]? = some mc) (kSmall : k < 2 ^ 32) {lab : U32}
    {callee : BeamcCore.Opt.ssa.FuncId} (labelAt : mc.label_func.val[lab.val]? = some callee)
    (named : callee ≠ BeamcCore.Lift.ssa.program.NONE) :
    ∃ (info : BeamcCore.Opt.ssa.program.FuncInfo) (g : BeamcCore.Opt.ssa.SsaFunction) (tpc : Nat)
      (bytes : Slice U8) (d : beamc_core.beam.BeamModule) (ins ins1 : beamc_core.beam.BeamInstr)
      (w : U64) (i1 : Usize),
      plan.ctx.funcs.val[callee.val]? = some info ∧ info.module.val = k ∧
      core.functions.val[callee.val]? = some g ∧ g.id = callee ∧
      (Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) core).callee callee = some (g, tpc) ∧
      g.mod_atom.val = mc.mod_atom.val ∧ g.conv = .Boxed ∧ g.param_types.val.length = info.arity.val ∧
      beamc_core.beam.decode_module bytes = ok (.Ok d) ∧ m = stripReflection d ∧
      d.code.val[info.info_idx.val]? = some ins ∧ ins.opcode = beamc_core.beam.opcodes.OP_FUNC_INFO ∧
      ins.args.val[2]? = some (.Unsigned w) ∧ info.arity = UScalar.cast .U32 w ∧
      d.code.val[info.info_idx.val + 1]? = some ins1 ∧ ins1.opcode = beamc_core.beam.opcodes.OP_LABEL ∧
      i1.val = info.info_idx.val + 1 ∧ beamc_core.beam.validate.label_of d i1 = ok (some lab) := by
  -- the row, registered from the `func_info` before the label
  obtain ⟨shapedAll, -⟩ := PrepareExports.prepared_export_rows prepares
  obtain ⟨mB, mBAt, sh⟩ := shapedAll _ _ atMc
  rw [atM] at mBAt
  obtain rfl : m = mB := Option.some.inj mBAt
  obtain ⟨j, info, fj, wrap, modEq, shape⟩ := sh lab.val callee labelAt named
  obtain ⟨plan', prepared', _, functionsRun, _⟩ := LiftProgram.lift_program_tables lifts
  obtain rfl : plan' = plan := by
    have h := prepared'
    rw [prepares] at h
    have e := Result.ok_injective h
    injection e with e
    exact e.symm
  have lenEq := (LiftProgram.lift_program_functions_rows functionsRun).1
  have nodup := LiftFunctionCount.lift_program_ids_nodup lifts
  have fit := functions_fit nodup
  have jIn := (List.getElem?_eq_some_iff.mp fj).1
  have jEq : j = callee.val := by rw [← wrap, Nat.mod_eq_of_lt (by omega)]
  subst jEq
  -- the callee function
  have gIn : callee.val < core.functions.val.length := by omega
  have gAt : core.functions.val[callee.val]? = some core.functions.val[callee.val] :=
    List.getElem?_eq_getElem gIn
  have gid : core.functions.val[callee.val].id = callee := by
    apply UScalar.eq_of_val_eq
    exact LiftProgram.lift_program_function_ids functionsRun _ _ gAt (by scalar_tac)
  obtain ⟨tpc, calleeAt⟩ := Opt.Extracted.CoreToFullSsa.programLink_callee_of_function gAt gid
  have boxed := function_boxed_of_lift lifts gAt
  have gMod : (core.functions.val[callee.val]).mod_atom.val = mc.mod_atom.val :=
    LiftReachableFrames.LocalLabels.of_program lifts prepares nodup atMc kSmall
      lab.val callee _ labelAt named gAt
  -- its parameters: one per declared argument
  obtain ⟨cIndex, cIndexVal⟩ : ∃ cIndex : Usize, cIndex.val = callee.val :=
    ⟨⟨BitVec.ofNat _ callee.val⟩, by
      simp only [UScalar.val]; rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by have := core.functions.property; scalar_tac)⟩
  obtain ⟨_, _, gRun, _⟩ :=
    (LiftProgram.lift_program_functions_rows functionsRun).2 cIndex _ (by rw [cIndexVal]; exact gAt)
  obtain ⟨info', _, _, info'At, _, _, _, _, _, _, _, params, _⟩ := LiftFunction.lift_function_metadata gRun
  have castC : (UScalar.cast .U32 cIndex).val = callee.val := by
    rw [UScalar.cast_val_eq, cIndexVal]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  rw [castC, fj] at info'At
  obtain rfl := Option.some.inj info'At
  -- the decoded module: the `func_info` and the label after it
  obtain ⟨bytes, d, decodedRun, mEq⟩ := decoded _ (List.mem_of_getElem? atM)
  have valid := Frontend.decode_module_validated decodedRun
  obtain ⟨ins, x, w, ins1, a0, lab', insAt, op, arg1, atomAt, arg2, arityEq, nextAt, arg0, labNum, labV⟩ := shape
  rw [mEq] at insAt nextAt
  have insAt' : d.code.val[info.info_idx.val]? = some ins := insAt
  have nextAt' : d.code.val[info.info_idx.val + 1]? = some ins1 := nextAt
  obtain ⟨i1, l1, i1v, lab1⟩ := Frontend.validated_func_info_label valid insAt' op
  obtain ⟨insL, u1, atL, opL, argL, l1Eq⟩ := label_of_some lab1
  rw [i1v, nextAt'] at atL
  obtain rfl : ins1 = insL := Option.some.inj atL
  rw [arg0] at argL
  obtain rfl : a0 = .Unsigned u1 := Option.some.inj argL
  have labEq : lab' = l1 := by
    rw [l1Eq]
    simp only [BeamcCore.Lift.ssa.program.label_num] at labNum
    exact (Result.ok_injective labNum).symm
  have l1lab : l1 = lab := UScalar.eq_of_val_eq (by rw [← labEq]; first | exact labV | exact labV.symm | omega)
  subst l1lab
  have modK : info.module.val = k := by rw [modEq, Nat.mod_eq_of_lt kSmall]
  refine ⟨info, core.functions.val[callee.val], tpc, bytes, d, ins, ins1, w, i1, fj, modK, gAt, gid,
    calleeAt, gMod, boxed, by rw [params, List.length_replicate], decodedRun, mEq, insAt', op, arg2,
    arityEq, nextAt', opL, i1v, lab1⟩

end BeamcProofs.Top.LiftHopGeneric
