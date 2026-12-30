import BeamcProofs.Opt.Extracted.PipelineFunction
import BeamcProofs.Opt.Extracted.PipelineDriverChecks
import BeamcProofs.Opt.Extracted.WellFormed
import BeamcProofs.Opt.Extracted.SroaRefinement
import BeamcProofs.Opt.Extracted.DualAbiRefinement

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.Pipeline

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Spec FullMachine FullSsa

private abbrev OriginResult :=
  alloc.vec.Vec String × alloc.vec.Vec ssa.SsaFunction ×
    alloc.vec.Vec (U32 × U32 × U32 × ssa.FuncId) × alloc.vec.Vec ssa.LitNode ×
    alloc.vec.Vec ssa.FuncId × alloc.vec.Vec ssa.SsaRecordDef × alloc.vec.Vec U32

private def originProgram : OriginResult → ssa.SsaProgram
  | (atoms, functions, exports, literals, onLoad, records, _) =>
    ⟨atoms, functions, exports, literals, onLoad, records⟩

private theorem sroa_origins_preserve_program {p : ssa.SsaProgram} {rows : OriginResult}
    {origin wrappers : alloc.vec.Vec U32} {i w : Usize}
    (ran : opt.opt_sroa_dualabi_loop0 p origin wrappers i w = ok rows) :
    originProgram rows = p := by
  unfold opt.opt_sroa_dualabi_loop0 at ran
  refine loop_partial _ (fun _ => True) (fun rows => originProgram rows = p) ?_ _ trivial _ ran
  rintro ⟨_, _, _⟩ _
  refine ⟨?_, fun _ _ => trivial⟩
  intro out stop
  simp only [opt.opt_sroa_dualabi_loop0.body] at stop
  split at stop
  · split at stop
    · simp [bind_eq_ok] at stop
    · cases ok_injective stop
      cases p
      rfl
  · cases ok_injective stop
    cases p
    rfl

private theorem dualabi_origins_preserve_program {p : ssa.SsaProgram} {rows : OriginResult}
    {origin : alloc.vec.Vec U32} {specs : alloc.vec.Vec opt.dualabi.Spec} {i : Usize}
    (ran : opt.opt_sroa_dualabi_loop1 p origin i specs = ok rows) :
    originProgram rows = p := by
  unfold opt.opt_sroa_dualabi_loop1 at ran
  refine loop_partial _ (fun _ => True) (fun rows => originProgram rows = p) ?_ _ trivial _ ran
  rintro ⟨_, _⟩ _
  refine ⟨?_, fun _ _ => trivial⟩
  intro out stop
  simp only [opt.opt_sroa_dualabi_loop1.body] at stop
  split at stop
  · simp [bind_eq_ok] at stop
  · cases ok_injective stop
    cases p
    rfl

/-- Use an actual specialization to select the functions checked by the
program verifiers. In particular, the fresh worker is read from the final
arena after both the optional generic copy and the wrapper write. -/
theorem dualabi_function_checks {p q : ssa.SsaProgram} {i worker : Usize} {ps rs : Slice ssa.ValType}
    (edit : DualAbi.Specialized p q i worker ps rs)
    (before : opt.wf.check_program p = ok (.Ok ())) (after : opt.wf.check_program q = ok (.Ok ()))
    (verifiedBefore : opt.verify_all p = ok true) (verifiedAfter : opt.verify_all q = ok true) :
    (WellFormed.FunctionChecks p i edit.original ∧ ssa.verify.verify_code edit.original = ok 0#u8) ∧
    (WellFormed.FunctionChecks q i edit.wrapper ∧ ssa.verify.verify_code edit.wrapper = ok 0#u8) ∧
    (WellFormed.FunctionChecks q worker edit.worker ∧ ssa.verify.verify_code edit.worker = ok 0#u8) := by
  have installed := edit.installed_worker
  exact ⟨⟨WellFormed.program_function_checks before edit.originalAt, verify_all_function verifiedBefore edit.originalAt⟩,
    ⟨WellFormed.program_function_checks after edit.wrapperAt, verify_all_function verifiedAfter edit.wrapperAt⟩,
    ⟨WellFormed.program_function_checks after installed, verify_all_function verifiedAfter installed⟩⟩

/-- A successful driver either skips the stage or runs SROA and Dual ABI
with the actual plan lists. Both origin sweeps preserve program code. -/
theorem sroa_dualabi_execution {run out : opt.OptRun} {plan : witness.ProgramWitness}
    (ran : opt.opt_sroa_dualabi run plan = ok out) :
    out = run ∨
      ∃ visited count program facts marked wrappers specs,
        opt.sroa.sroa run.p run.fx plan.sroa_returns.deref visited
          (alloc.vec.Vec.new U32) = ok (count, program, facts, marked, wrappers) ∧
        (∃ updated finalMarks, opt.dualabi.dual_abi program facts plan.type_hints.deref marked =
          ok (specs, out.p, updated, finalMarks)) ∧ out.specs = specs := by
  unfold opt.opt_sroa_dualabi at ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  split at ran
  · exact .inl (ok_injective ran).symm
  · obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨⟨_, _, _, _, _⟩, replace, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨⟨_, _, _, _, _, _, _⟩, sroaOrigin, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨⟨_, _, _, _⟩, specialize, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨⟨_, _, _, _, _, _, _⟩, dualOrigin, saved⟩ := (bind_eq_ok _ _ _).mp ran
    cases ok_injective saved
    have beforeDual := sroa_origins_preserve_program sroaOrigin
    have afterDual := dualabi_origins_preserve_program dualOrigin
    simp only [originProgram] at beforeDual afterDual
    rw [beforeDual] at specialize
    dsimp only
    rw [afterDual]
    exact .inr ⟨_, _, _, _, _, _, _, replace, ⟨_, _, specialize⟩, rfl⟩


/-- Refinement follows the actual SROA witnesses and ABI specializations.
The two intervening origin loops carry the program through unchanged. -/
theorem sroa_dualabi_refines {World : Type} (runtime : Runtime World)
    {run out : opt.OptRun} {plan : witness.ProgramWitness}
    (ran : opt.opt_sroa_dualabi run plan = ok out)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (sroa : ∀ {before after fi arity} (edit : Sroa.AppliedOne before after fi arity),
      Nonempty (Sroa.ApplicationLink runtime (program before) (program after)
        (initial before) (initial after) edit))
    (dual : ∀ {before after known w wid}, opt.dualabi.valid before known w = ok true →
      DualAbi.Specialized before after (UScalar.cast .Usize w.func) wid
        w.param_types.deref w.ret_types.deref →
      Nonempty (DualAbi.Linked runtime (program before) (program after)
        (initial before) (initial after))) :
    Between runtime program initial run.p out.p := by
  rcases sroa_dualabi_execution ran with rfl | ⟨_, _, _, _, _, _, _, replace, ⟨_, _, specialize⟩, _⟩
  · exact refines_refl runtime _ _
  · exact (Sroa.semantic_refinement runtime replace program initial sroa).trans
      (DualAbi.semantic_refinement runtime specialize program initial dual)

end BeamcProofs.Opt.Extracted.Pipeline
