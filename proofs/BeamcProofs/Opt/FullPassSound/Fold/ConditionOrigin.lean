import BeamcProofs.Opt.FullPassSound.Dce.DefinitionSites
import BeamcProofs.Opt.FullPassSound.Fold.BranchRefinement

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok cast_usize sidx_ok vidx_ok)
open Gvn (verifierDestinations)

private def ComparisonAt (taken : Bool) (relation : opt.facts.Rel) : ssa.SsaInstr → Prop
  | .CmpEq _ lhs rhs => relation = (if taken then .Eq lhs rhs else .Ne lhs rhs)
  | .CmpLt _ lhs rhs => relation = .Lt lhs rhs taken
  | .Prim _ (.Cmp _) _ _ => True
  | _ => False

/-- A nonempty production relation is tied to the actual instruction
coordinate read from the supplied definition table. -/
theorem condition_relation_origin {f : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite}
    {condition : ssa.ValId} {taken : Bool} {relation : opt.facts.Rel}
    (computed : opt.facts.cond_relation f defs condition taken = ok relation)
    (isRelation : relation ≠ .None) :
    ∃ row column block instruction,
      defs.val[condition.val]? = some (.Instr row column) ∧
      f.blocks.val[row.val]? = some block ∧
      block.instrs.val[column.val]? = some instruction ∧ ComparisonAt taken relation instruction := by
  simp only [opt.facts.cond_relation, lift, bind_ok] at computed
  split at computed
  · exact False.elim (isRelation (Result.ok_injective computed).symm)
  · rw [bind_eq_ok] at computed
    obtain ⟨definition, lookedUp, computed⟩ := computed
    have atDef : defs.val[condition.val]? = some definition := by
      obtain ⟨inside, same⟩ := sidx_ok _ _ _ lookedUp
      have found := List.getElem?_eq_some_iff.mpr ⟨inside, same.symm⟩
      simpa only [cast_usize] using found
    cases definition <;> try exact False.elim (isRelation (Result.ok_injective computed).symm)
    case Instr row column =>
      rw [bind_eq_ok] at computed
      obtain ⟨block, atBlock, computed⟩ := computed
      rw [bind_eq_ok] at computed
      obtain ⟨instruction, atInstruction, computed⟩ := computed
      have present : f.blocks.val[row.val]? = some block := by
        obtain ⟨inside, same⟩ := vidx_ok _ _ _ atBlock
        have found := List.getElem?_eq_some_iff.mpr ⟨inside, same.symm⟩
        simpa only [cast_usize] using found
      have located : block.instrs.val[column.val]? = some instruction := by
        obtain ⟨inside, same⟩ := vidx_ok _ _ _ atInstruction
        have found := List.getElem?_eq_some_iff.mpr ⟨inside, same.symm⟩
        simpa only [cast_usize] using found
      refine ⟨row, column, block, instruction, atDef, present, located, ?_⟩
      cases instruction <;> try exact False.elim (isRelation (Result.ok_injective computed).symm)
      case CmpEq dst lhs rhs =>
        cases taken <;> exact (Result.ok_injective computed).symm
      case CmpLt dst lhs rhs =>
        exact (Result.ok_injective computed).symm
      case Prim dsts op args fail =>
        cases op <;> first | exact trivial | exact False.elim (isRelation (Result.ok_injective computed).symm)

end BeamcProofs.Opt.FullPassSound.Fold
