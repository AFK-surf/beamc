import BeamcProofs.Opt.Extracted.FactReadCongr

namespace BeamcProofs.Opt.Extracted.FactRefineReads

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok cast_usize sidx_ok vidx_ok)
open BeamcCore.Opt.FactsCheckProofs (VF Exec get_eq getP)
open FactOperands (args_uses pair_uses branch_condition switch_condition)
open FactValidation (ExecutableDefinition)

private def RelationReads (safe : ssa.ValId → Prop) : opt.facts.Rel → Prop
  | .None => True
  | .Lt x y _ | .Eq x y | .Ne x y => safe x ∧ safe y

private theorem relation_none {safe : ssa.ValId → Prop} {relation : opt.facts.Rel}
    (ran : ok opt.facts.Rel.None = ok relation) : RelationReads safe relation :=
  Result.ok_injective ran ▸ True.intro

private theorem relation_reads {f : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite}
    {cond : ssa.ValId} {taken : Bool} {relation : opt.facts.Rel} {safe : ssa.ValId → Prop}
    (known : ∀ (row pos : U32) block ins,
      defs.val[cond.val]? = some (.Instr row pos) →
      f.blocks.val[row.val]? = some block →
      block.instrs.val[pos.val]? = some ins →
      ∃ uses, opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok uses ∧
        ∀ v ∈ uses.val, safe v)
    (ran : opt.facts.cond_relation f defs cond taken = ok relation) : RelationReads safe relation := by
  simp only [opt.facts.cond_relation, lift, bind_ok] at ran
  split at ran
  · cases Result.ok_injective ran
    trivial
  obtain ⟨site, read, ran⟩ := (bind_eq_ok _ _ _).mp ran
  cases site with
  | Undef | Multi | Param =>
    cases Result.ok_injective ran
    trivial
  | Instr row pos =>
    obtain ⟨block, blockRead, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨ins, insRead, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨hasDef, defAt⟩ := sidx_ok _ _ _ read
    obtain ⟨hasBlock, blockAt⟩ := vidx_ok _ _ _ blockRead
    obtain ⟨hasSlot, insAt⟩ := vidx_ok _ _ _ insRead
    obtain ⟨uses, collected, useSafe⟩ := known row pos block ins
      (by rw [← cast_usize cond, List.getElem?_eq_getElem hasDef, ← defAt])
      (by rw [← cast_usize row, List.getElem?_eq_getElem hasBlock, ← blockAt])
      (by rw [← cast_usize pos, List.getElem?_eq_getElem hasSlot, ← insAt])
    have pair {x y : ssa.ValId} (collected : (do
        let middle ← (alloc.vec.Vec.new _).push x
        middle.push y) = ok uses) : safe x ∧ safe y := by
      have list := pair_uses collected
      exact ⟨useSafe _ (by simp [list]), useSafe _ (by simp [list])⟩
    cases ins <;> dsimp only at ran
    all_goals try solve | exact relation_none ran
    case CmpEq dst lhs rhs =>
      split at ran <;> cases Result.ok_injective ran <;> exact pair collected
    case CmpLt dst lhs rhs =>
      cases Result.ok_injective ran
      exact pair collected
    case Prim dsts op args fail =>
      cases op <;> dsimp only at ran
      all_goals try solve | exact relation_none ran
      case Cmp cmp =>
        by_cases short : (args.len != 2#usize) = true
        · simp only [short, ite_true] at ran
          exact relation_none ran
        simp only [ite_eq_right short] at ran
        have list := args_uses collected
        cases cmp <;> cases taken <;> simp only [Bool.false_eq_true, ite_false, ite_true] at ran
        all_goals
          obtain ⟨x, readX, rest⟩ := (bind_eq_ok _ _ _).mp ran
          obtain ⟨y, readY, computed⟩ := (bind_eq_ok _ _ _).mp rest
          cases Result.ok_injective computed
          obtain ⟨_, atX⟩ := vidx_ok _ _ _ readX
          obtain ⟨_, atY⟩ := vidx_ok _ _ _ readY
          exact ⟨useSafe x (by rw [list, atX]; exact List.getElem_mem _),
            useSafe y (by rw [list, atY]; exact List.getElem_mem _)⟩

private theorem refine_edge_reads {f : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite}
    {before after : Slice VF} {cond : ssa.ValId} {taken : Bool} {edge : opt.facts.EdgeRefine}
    (condRead : opt.facts.get after cond = opt.facts.get before cond)
    (relReads : ∀ relation, opt.facts.cond_relation f defs cond taken = ok relation →
      RelationReads (fun v => opt.facts.get after v = opt.facts.get before v) relation)
    (ran : opt.facts.refine_edge f defs before cond taken = ok edge) :
    opt.facts.refine_edge f defs after cond taken = ok edge := by
  simp only [opt.facts.refine_edge, condRead] at ran ⊢
  obtain ⟨cf, read, ran⟩ := (bind_eq_ok _ _ _).mp ran
  simp only [read, bind_ok]
  obtain ⟨initial, new, ran⟩ := (bind_eq_ok _ _ _).mp ran
  simp only [new, bind_ok]
  obtain ⟨updated, update, ran⟩ := (bind_eq_ok _ _ _).mp ran
  simp only [update, bind_ok]
  by_cases feasible : updated.feasible = true
  · simp only [feasible, ite_true] at ran ⊢
    obtain ⟨rel, compared, ran⟩ := (bind_eq_ok _ _ _).mp ran
    simp only [compared, bind_ok]
    have inputs := relReads rel compared
    cases rel with
    | None => exact ran
    | Lt x y holds | Eq x y | Ne x y =>
      dsimp only at ran ⊢
      simpa only [inputs.1, inputs.2] using ran
  · simp only [feasible, Bool.false_eq_true, ite_false] at ran ⊢
    exact ran

/-- Arm refinement reads the condition and, for a comparison, the operands
of the defining instruction. It uses the same definitions before cleanup
and after cleanup. -/
theorem refine_arm_reads {f : ssa.SsaFunction} {facts : opt.facts.Facts} {fi : Nat}
    {defs : Slice opt.cfg.DefSite} {before after : Slice VF} {term : ssa.SsaTerm}
    {uses : alloc.vec.Vec ssa.ValId} {arm : U32} {edge : opt.facts.EdgeRefine}
    (collected : opt.ir.term_uses term (alloc.vec.Vec.new ssa.ValId) = ok uses)
    (termReads : ∀ v ∈ uses.val, ExecutableDefinition facts fi defs v.val)
    (scope : FactReadScope.Reads f defs facts fi)
    (kept : ∀ v : ssa.ValId, ExecutableDefinition facts fi defs v.val → getP after.val v = getP before.val v)
    (ran : opt.facts.refine_arm f defs before term arm = ok edge) :
    opt.facts.refine_arm f defs after term arm = ok edge := by
  have read (v : ssa.ValId) (definition : ExecutableDefinition facts fi defs v.val) :
      opt.facts.get after v = opt.facts.get before v :=
    (get_eq _ _).trans ((congrArg ok (kept v definition)).trans (get_eq _ _).symm)
  cases term <;> try exact ran
  case Switch val kind cases target args =>
    simpa only [opt.facts.refine_arm, read val (termReads val (switch_condition collected))] using ran
  case Branch cond yes yesArgs no noArgs =>
    have defined := termReads cond (branch_condition collected)
    apply refine_edge_reads (read cond defined) _ ran
    intro rel result
    apply relation_reads _ result
    intro row pos block ins defAt blockAt insAt
    obtain ⟨site, b, atSite, defBlock, _, executable⟩ := defined
    rw [defAt] at atSite
    cases Option.some.inj atSite
    have atIndex : UScalar.cast .Usize row = b := Result.ok_injective defBlock
    have blockRead : f.blocks.val[(UScalar.cast .Usize row).val]? = some block := by
      rwa [cast_usize]
    have insRead : block.instrs.val[(UScalar.cast .Usize pos).val]? = some ins := by
      rwa [cast_usize]
    obtain ⟨operands, loaded, allDefined⟩ := scope.instruction
      (UScalar.cast .Usize row) block blockRead (atIndex.symm ▸ executable) (UScalar.cast .Usize pos) ins insRead
    exact ⟨operands, loaded, fun v used => read v (allDefined v used)⟩

end BeamcProofs.Opt.Extracted.FactRefineReads
