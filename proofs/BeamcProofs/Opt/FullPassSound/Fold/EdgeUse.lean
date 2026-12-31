import BeamcProofs.Opt.FullPassSound.Fold.EdgeFacts
import BeamcProofs.Opt.FullPassSound.Fold.TerminatorExecution

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok cast_usize vidx_ok)
open Spec FullMachine FullSsa Extracted
open Extracted.CoreToFullSsa (operand)
open FactsProofs (gamma)

theorem refine_branch_arm {f : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite}
    {facts : Slice witness.ValFact} {cond yes no : U32} {ys ns : alloc.vec.Vec ssa.ValId}
    (value : Bool) :
    opt.facts.refine_arm f defs facts (.Branch cond yes ys no ns)
      (if value then opt.ir.ARM_THEN else opt.ir.ARM_ELSE) =
      opt.facts.refine_edge f defs facts cond value := by
  cases value <;> simp [opt.facts.refine_arm, opt.ir.ARM_THEN, opt.ir.ARM_ELSE, ssa.TERM_ARM_THEN, ssa.TERM_ARM_ELSE]

/-- The taken branch proof supplies exactly the feasibility required
by the reference execution of the production terminator. -/
theorem branch_feasible_of_edge {f : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite}
    {facts : Slice witness.ValFact} {old : ssa.SsaTerm} {entry : List ssa.ValId} {regs : RegFile}
    (actual : ∀ {cond yes no : U32} {ys ns : alloc.vec.Vec ssa.ValId}, old = .Branch cond yes ys no ns →
      ∃ value : Bool, (operand entry cond).read regs = some (.bool value) ∧
        ∀ edge, opt.facts.refine_edge f defs facts cond value = ok edge → edge.feasible = true) :
    BranchFeasible f defs facts entry regs old := by
  intro cond yes no ys ns same
  obtain ⟨value, read, checked⟩ := actual same
  refine ⟨value, read, ?_⟩
  intro edge computed
  rw [same, refine_branch_arm] at computed
  exact checked edge computed

/-- The fact used by the production join for an actual predecessor
exists and holds for the supplied argument. -/
theorem fold_edge_fact_holds {reads : ssa.ValId → FullVal → Prop}
    {f : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite} {values : Slice witness.ValFact}
    {pred arm : U32} {arg : ssa.ValId} {block : ssa.SsaBlock} {actual : FullVal}
    {candidate : Option witness.ValFact}
    (source : f.blocks.val[pred.val]? = some block)
    (pass : ∀ edge, opt.facts.refine_arm f defs values block.term arm = ok edge →
      edge.feasible = true ∧ ValidEdgeFacts reads edge)
    (read : reads arg actual)
    (initial : ∀ fact, opt.facts.get values arg = ok fact → gamma fact (factValue actual))
    (computed : opt.fold.edge_fact f defs values pred arm arg = ok candidate) :
    ∃ fact, candidate = some fact ∧ gamma fact (factValue actual) := by
  simp only [opt.fold.edge_fact, lift, bind_ok] at computed
  rw [bind_eq_ok] at computed
  obtain ⟨actualBlock, atPred, computed⟩ := computed
  obtain ⟨index, stored⟩ := vidx_ok _ _ _ atPred
  have atBlock : f.blocks.val[(UScalar.cast .Usize pred).val]? = some actualBlock :=
    List.getElem?_eq_some_iff.mpr ⟨index, stored.symm⟩
  rw [cast_usize] at atBlock
  cases Option.some.inj (source.symm.trans atBlock)
  rw [bind_eq_ok] at computed
  obtain ⟨edge, refined, computed⟩ := computed
  obtain ⟨feasible, sound⟩ := pass edge refined
  rw [ite_eq_left feasible, bind_eq_ok] at computed
  obtain ⟨fact, argFact, computed⟩ := computed
  cases Result.ok_injective computed
  exact ⟨fact, rfl, edge_arg_value sound read initial argFact⟩

end BeamcProofs.Opt.FullPassSound.Fold
