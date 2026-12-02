import BeamcProofs.Opt.FullPassSound.Gvn.ReferenceValues

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Extracted.CoreToFullSsa (operand slot)
open BeamcProofs.Ssa (cast_usize deref_val sidx_ok)

variable {program : Program} {f : ssa.SsaFunction} {base : Nat}
variable {code : ReferenceFunctionCode program f base} {runtime : Runtime World}

/-- Each recorded representative has the same representation and the same
value wherever the original source definition dominates a reference read. -/
def ScopedAliases (code : ReferenceFunctionCode program f base) (runtime : Runtime World)
    (aliases : Slice ssa.ValId) : Prop :=
  ∀ source target : ssa.ValId, aliases.val[source.val]? = some target →
    f.val_types.val[source.val]? = f.val_types.val[target.val]? ∧
      ReferenceValueAlias code runtime source target

theorem ScopedAliases.initial {count : Std.Usize} {aliases : alloc.vec.Vec ssa.ValId}
    (run : opt.rewrite.identity_subst count = ok aliases) :
    ScopedAliases code runtime aliases.deref := by
  intro source target found
  rw [deref_val] at found
  have same := production_initial_alias_lookup run found
  subst target
  exact ⟨rfl, ReferenceValueAlias.refl source⟩

theorem ScopedAliases.set {aliases : alloc.vec.Vec ssa.ValId} {source target : ssa.ValId}
    (prior : ScopedAliases code runtime aliases.deref)
    (representation : f.val_types.val[source.val]? = f.val_types.val[target.val]?)
    (value : ReferenceValueAlias code runtime source target) :
    ScopedAliases code runtime (aliases.set (UScalar.cast .Usize source) target).deref := by
  intro original replacement found
  rw [deref_val, alloc.vec.Vec.set_val_eq, cast_usize] at found
  by_cases same : original = source
  · subst original
    by_cases inside : source.val < aliases.val.length
    · rw [List.getElem?_set_self inside] at found
      obtain rfl := Option.some.inj found
      exact ⟨representation, value⟩
    · have outside : aliases.val.length ≤ source.val := Nat.le_of_not_gt inside
      have absent : (aliases.val.set source.val target)[source.val]? = none := by
        apply List.getElem?_eq_none_iff.mpr
        simpa only [List.length_set] using outside
      rw [absent] at found
      cases found
  · have different : source.val ≠ original.val := fun equal => same (UScalar.eq_of_val_eq equal.symm)
    rw [List.getElem?_set_ne different] at found
    exact prior original replacement (by simpa only [deref_val] using found)

/-- Resolve the real production substitution table. Out-of-range natural
indices do not correspond to any valid SSA operand. -/
theorem ScopedAliases.resolve {aliases resolved : Slice ssa.ValId}
    (prior : ScopedAliases code runtime aliases)
    (run : opt.rewrite.resolve_subst aliases = ok resolved) :
    ScopedAliases code runtime resolved := by
  let relates (source target : Nat) : Prop :=
    ∀ original : ssa.ValId, original.val = source → ∃ replacement : ssa.ValId,
      replacement.val = target ∧ f.val_types.val[source]? = f.val_types.val[target]? ∧
        ReferenceValueAlias code runtime original replacement
  have reflexive (source : Nat) : relates source source :=
    fun original equal => ⟨original, equal, rfl, ReferenceValueAlias.refl original⟩
  have transitive {source middle target : Nat} :
      relates source middle → relates middle target → relates source target := by
    intro first second original same
    obtain ⟨reassigned, inMiddle, firstTy, firstValue⟩ := first original same
    obtain ⟨replacement, inFinal, secondTy, secondValue⟩ := second reassigned inMiddle
    exact ⟨replacement, inFinal, firstTy.trans secondTy, firstValue.trans secondValue⟩
  have input (source : Nat) (target : ssa.ValId)
      (found : aliases.val[source]? = some target) : relates source target.val := by
    rintro original rfl
    obtain ⟨representation, value⟩ := prior original target found
    exact ⟨target, rfl, representation, value⟩
  intro source target found
  obtain ⟨replacement, same, representation, value⟩ :=
    production_resolve_subst_relation relates reflexive transitive input run _ _ found source rfl
  obtain rfl := UScalar.eq_of_val_eq same
  exact ⟨representation, value⟩

/-- An individual production rewrite inherits the scoped alias relation,
including the branch that leaves a value outside the table unchanged. -/
theorem ScopedAliases.rewrite_operand {aliases : Slice ssa.ValId} {source target : ssa.ValId}
    (sound : ScopedAliases code runtime aliases)
    (rewrite : opt.ir.r source aliases = ok target) :
    f.val_types.val[source.val]? = f.val_types.val[target.val]? ∧
      ReferenceValueAlias code runtime source target := by
  simp only [opt.ir.r, lift, bind_ok] at rewrite
  split at rewrite
  · obtain ⟨inside, found⟩ := sidx_ok _ _ _ rewrite
    have read := (List.getElem?_eq_getElem inside).trans (congrArg some found.symm)
    exact sound source target (by simpa only [cast_usize] using read)
  · cases Result.ok_injective rewrite
    exact ⟨rfl, ReferenceValueAlias.refl source⟩

theorem ScopedAliases.read_operand {aliases : Slice ssa.ValId} {source target : ssa.ValId}
    {process : Process World} {args : List FullVal} {callers : List Continuation} {state : State World}
    (sound : ScopedAliases code runtime aliases)
    (rewrite : opt.ir.r source aliases = ok target)
    (run : ReferenceRun code.cfg runtime program process args callers state)
    (scope : ReferenceValueInScope code source state.frame.point.pc) :
    (operand code.entry.params.val source).read state.frame.regs =
      (operand code.entry.params.val target).read state.frame.regs :=
  (sound.rewrite_operand rewrite).2.sameValue run scope


/-- Keys are computed after each scan-time rewrite. Compare those exact
expressions while evaluating their original code in the reference frame. -/
theorem ScopedAliases.equal_scanned_keys {firstAliases secondAliases : Slice ssa.ValId}
    {first second patchedFirst patchedSecond : ssa.SsaInstr}
    {firstBody secondBody : PrimBlock} {key : opt.gvn.Key} {firstDst secondDst : ssa.ValId}
    {process : Process World} {args : List FullVal} {callers : List Continuation} {state : State World}
    (firstTable : ScopedAliases code runtime firstAliases) (secondTable : ScopedAliases code runtime secondAliases)
    (run : ReferenceRun code.cfg runtime program process args callers state)
    (firstCode : Extracted.CoreToFullSsa.instr f base code.entry.params.val first code.link = some (.prim firstBody))
    (secondCode : Extracted.CoreToFullSsa.instr f base code.entry.params.val second code.link = some (.prim secondBody))
    (firstRewrite : opt.ir.instr_subst_uses first firstAliases = ok patchedFirst)
    (secondRewrite : opt.ir.instr_subst_uses second secondAliases = ok patchedSecond)
    (firstKey : opt.gvn.key_of f.val_types.deref patchedFirst = ok (some (key, firstDst)))
    (secondKey : opt.gvn.key_of f.val_types.deref patchedSecond = ok (some (key, secondDst)))
    (firstReads : ∀ id, operand code.entry.params.val id ∈ firstBody.args →
      ReferenceValueInScope code id state.frame.point.pc)
    (secondReads : ∀ id, operand code.entry.params.val id ∈ secondBody.args →
      ReferenceValueInScope code id state.frame.point.pc) :
    evaluateExpression runtime state.currentModule state.process state.frame.regs (firstBody.op, firstBody.args) =
      evaluateExpression runtime state.currentModule state.process state.frame.regs (secondBody.op, secondBody.args) := by
  have firstTag : (keyOperands first).map Prod.fst = some key.op :=
    (production_operand_substitution_frame firstRewrite).2.2.symm.trans
      (congrArg (Option.map Prod.fst) (production_key_components firstKey).1)
  have secondTag : (keyOperands second).map Prod.fst = some key.op :=
    (production_operand_substitution_frame secondRewrite).2.2.symm.trans
      (congrArg (Option.map Prod.fst) (production_key_components secondKey).1)
  obtain ⟨firstArgs, rewrittenFirst, firstValues⟩ :=
    lowered_keyed_operand_substitution firstTag firstRewrite firstCode
      (fun rewrite => (firstTable.rewrite_operand rewrite).1)
      (fun rewrite member => firstTable.read_operand rewrite run (firstReads _ member))
  obtain ⟨secondArgs, rewrittenSecond, secondValues⟩ :=
    lowered_keyed_operand_substitution secondTag secondRewrite secondCode
      (fun rewrite => (secondTable.rewrite_operand rewrite).1)
      (fun rewrite member => secondTable.read_operand rewrite run (secondReads _ member))
  have same := lowered_equal_keys_evaluate firstKey secondKey rewrittenFirst rewrittenSecond
    runtime state.currentModule state.process state.frame.regs
  unfold evaluateExpression at same ⊢
  change (firstArgs.mapM (Operand.read state.frame.regs)).map
      (firstBody.op.eval runtime state.currentModule state.process) =
    (secondArgs.mapM (Operand.read state.frame.regs)).map
      (secondBody.op.eval runtime state.currentModule state.process) at same
  rwa [firstValues, secondValues] at same

end BeamcProofs.Opt.FullPassSound.Gvn
