import BeamcProofs.Top.LiftHopF0Reference
import BeamcProofs.Opt.Extracted.CoreToFullSsaFunIndex

/-! # `FUNINDEX-TOP`, F0 half

An F0 program builds no closure, so supplying the FunT index table (`LiftFunIndex.funIndexOf`) at the
top level keeps every F0 theorem (`program_funIndex_f0`). -/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std Result
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Opt.Extracted

namespace LiftHopGeneric

/-- **An F0 program builds no closure**: every row the lifter emits has the `F0Emit` shape, which
has no `MakeFun` (the narrow allowlist `F0Opcodes` has no `make_fun3`). -/
theorem noMakeFun_of_f0 {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core)
    (shapes : F0Functions real) : CoreToFullSsa.NoMakeFun core := by
  intro f member b inBlocks d id free inside
  obtain ⟨i, atI⟩ := List.getElem?_of_mem member
  obtain ⟨plan, prepared, planProg, lifted, _⟩ := LiftProgram.lift_program_tables real.lifts
  obtain rfl : plan = real.plan := by
    have h := prepared.symm.trans real.prepares
    exact Std.core.result.Result.Ok.inj (Result.ok_injective h)
  have iLt : i < core.functions.val.length := (List.getElem?_eq_some_iff.mp atI).1
  obtain ⟨index, indexVal⟩ : ∃ index : Usize, index.val = i :=
    ⟨⟨BitVec.ofNat _ i⟩, by
      simp only [UScalar.val]; rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by have := core.functions.property; scalar_tac)⟩
  obtain ⟨_, _, run, _⟩ :=
    (LiftProgram.lift_program_functions_rows lifted).2 index f (by rw [indexVal]; exact atI)
  have shape : ∀ info m, real.plan.ctx.funcs.val[(UScalar.cast .U32 index : U32).val]? = some info →
      real.beam.modules.val[info.module.val]? = some m → LiftF0Rows.F0Function m info := by
    intro info m atInfo atModule
    exact shapes _ info m atInfo atModule
  have emit := ((LiftF0Rows.lift_function_f0 shape (fun _ _ _ _ _ _ => LiftF0Rows.callsDirect_true _) run)
    b inBlocks).1 _ inside
  simp only [LiftF0Compact.F0Emit] at emit

/-- **`FUNINDEX-TOP`, F0 half**: on an F0 program the FunT index table does not change the
reference translation's code (blocks, atom table, exports; only the closure table differs, never read by F0), so supplying `funIndexOf` at the top level keeps every F0 theorem. -/
theorem program_funIndex_f0 {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core)
    (shapes : F0Functions real) (external : BeamcProofs.Spec.FullMachine.Exports) (x : Option CoreToFullSsa.FunIndexTable) :
    (CoreToFullSsa.program core external x).map ({ · with funs := fun _ _ => none }) =
      CoreToFullSsa.program core external :=
  CoreToFullSsa.program_funIndex_noMakeFun (noMakeFun_of_f0 real shapes) external x

end LiftHopGeneric

end BeamcProofs.Top
