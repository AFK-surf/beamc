import BeamcCore.Opt.Stages
import BeamcProofs.Opt.Extracted.MergeBlocks
import BeamcProofs.Opt.Extracted.ForwardRewrite
import BeamcProofs.Opt.FullPassSound.Fold.Cloning

namespace BeamcProofs.Opt.Extracted.Pipeline

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Opt.FullPassSound.Fold (clone_vector)
open BeamcProofs.Spec FullMachine FullSsa

private theorem clone_literal (literal : ssa.LitNode) :
    ssa.LitNode.Insts.CoreCloneClone.clone literal = ok literal := by
  have bytes := clone_vector core.clone.CloneU8 (fun _ => rfl)
  have indices := clone_vector core.clone.CloneU32 (fun _ => rfl)
  cases literal <;>
    simp only [ssa.LitNode.Insts.CoreCloneClone.clone, bytes, indices, lift, bind_ok]

private theorem clone_record (record : ssa.SsaRecordDef) :
    ssa.SsaRecordDef.Insts.CoreCloneClone.clone record = ok record := by
  have indices := clone_vector core.clone.CloneU32 (fun _ => rfl)
  have defaults :=
    clone_vector (core.option.Option.Insts.CoreCloneClone core.clone.CloneU32) (fun value => by
      cases value <;>
        simp only [core.option.Option.Insts.CoreCloneClone.clone, bind_ok])
  cases record
  simp only [ssa.SsaRecordDef.Insts.CoreCloneClone.clone, indices, defaults, lift, bind_ok,
    core.clone.impls.CloneU32.clone, core.clone.impls.CloneBool.clone]

theorem clone_program (p : ssa.SsaProgram) :
    ssa.SsaProgram.Insts.CoreCloneClone.clone p = ok p := by
  have atoms := clone_vector alloc.string.String.Insts.CoreCloneClone (fun _ => rfl)
  have functions := clone_vector ssa.SsaFunction.Insts.CoreCloneClone MergeBlocks.clone_function
  have exports := clone_vector (BuiltinClone (U32 × U32 × U32 × ssa.FuncId)) (fun _ => rfl)
  have literals := clone_vector ssa.LitNode.Insts.CoreCloneClone clone_literal
  have onLoad := clone_vector ssa.FuncId.Insts.CoreCloneClone (fun _ => rfl)
  have records := clone_vector ssa.SsaRecordDef.Insts.CoreCloneClone clone_record
  cases p
  simp only [ssa.SsaProgram.Insts.CoreCloneClone.clone, atoms, functions, exports, literals,
    onLoad, records, bind_ok]

/-- The empty-program branch takes precedence over validation and the fallback flag. -/
theorem result_empty (run : opt.OptRun) (original : ssa.SsaProgram) (valid : Bool)
    (empty : run.empty = true) : opt.opt_result run original valid = ok (run.p, run.st) := by
  simp [opt.opt_result, empty]

/-- The production fallback returns a structural clone of the entire input program. -/
theorem result_fallback (run : opt.OptRun) (original : ssa.SsaProgram) (valid : Bool)
    (nonempty : run.empty = false) (failed : run.fell_back = true ∨ valid = false) :
    opt.opt_result run original valid = ok (original, { run.st with fell_back := true }) := by
  rcases failed with failed | failed
  · simp [opt.opt_result, clone_program, nonempty, failed, bind_ok]
  · cases h : run.fell_back <;>
      simp [opt.opt_result, clone_program, nonempty, failed, h, bind_ok]

theorem result_valid (run : opt.OptRun) (original : ssa.SsaProgram)
    (ready : run.fell_back = false) :
    opt.opt_result run original true = ok (run.p, run.st) := by
  cases h : run.empty <;> simp [opt.opt_result, h, ready]

theorem refines_refl {World : Type} (runtime : Runtime World) (code : Program)
    (initial : State World) : ForwardRewrite.Refines runtime code code initial initial := by
  exact ⟨fun _ visible => visible, fun fuel trace _ completed =>
    ⟨fuel, trace, completed, rfl⟩⟩

theorem result_fallback_refines {World : Type} (runtime : Runtime World)
    {run : opt.OptRun} {original output : ssa.SsaProgram} {valid : Bool} {stats : opt.OptStats}
    (nonempty : run.empty = false) (failed : run.fell_back = true ∨ valid = false)
    (result : opt.opt_result run original valid = ok (output, stats))
    {external : Exports} {source target : Program}
    (sourceCode : CoreToFullSsa.program (funIndex := none) original external = some source)
    (targetCode : CoreToFullSsa.program (funIndex := none) output external = some target)
    (initial : State World) : ForwardRewrite.Refines runtime source target initial initial := by
  rw [result_fallback run original valid nonempty failed] at result
  have h := congrArg Prod.fst (ok_injective result)
  change original = output at h
  subst output
  rw [sourceCode] at targetCode
  cases targetCode
  exact refines_refl runtime source initial

end BeamcProofs.Opt.Extracted.Pipeline
