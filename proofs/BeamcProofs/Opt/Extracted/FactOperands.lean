import BeamcProofs.Opt.Extracted.FactReadScope

namespace BeamcProofs.Opt.Extracted.FactOperands

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok deref_val push_ok sidx_ok vidx_ok)
open BeamcCore.Opt.FactsCheckProofs (armArgs)

theorem append_uses {args : Slice ssa.ValId}
    {before after : alloc.vec.Vec ssa.ValId}
    (ran : opt.ir.push_all args before = ok after) :
    after.val = before.val ++ args.val := by
  have body {start : Usize} (run : opt.ir.push_all_loop args before start = ok after) :
      after.val = before.val ++ args.val.drop start.val := by
    let expected := before.val ++ args.val.drop start.val
    unfold opt.ir.push_all_loop at run
    refine loop_partial _
      (fun state : alloc.vec.Vec ssa.ValId × Usize => state.1.val ++ args.val.drop state.2.val = expected)
      (fun out => out.val = expected) ?_ _ rfl _ run
    rintro ⟨out, cursor⟩ prior
    constructor
    · intro out' stopped
      simp only [opt.ir.push_all_loop.body] at stopped
      split at stopped
      · simp [bind_eq_ok] at stopped
      · rename_i finished
        cases Result.ok_injective stopped
        have last : args.val.length ≤ cursor.val := by simpa using finished
        simpa only [List.drop_eq_nil_of_le last, List.append_nil] using prior
    · intro next advanced
      simp only [opt.ir.push_all_loop.body] at advanced
      split at advanced
      · simp only [bind_eq_ok] at advanced
        obtain ⟨id, read, pushed, push, nextIndex, advance, advanced⟩ := advanced
        cases Result.ok_injective advanced
        obtain ⟨inside, idAt⟩ := sidx_ok _ _ _ read
        change pushed.val ++ args.val.drop nextIndex.val = expected
        rw [push_ok _ _ _ push, add1_ok _ _ advance, List.append_assoc,
          List.singleton_append, idAt, ← List.drop_eq_getElem_cons inside]
        exact prior
      · cases Result.ok_injective advanced
  simpa only [UScalar.ofNatCore_val_eq, List.drop_zero] using body (start := 0#usize) ran

private theorem switch_uses {cases : alloc.vec.Vec ssa.SwitchCase}
    {before after : alloc.vec.Vec ssa.ValId}
    (ran : opt.ir.term_uses_loop cases before 0#usize = ok after) :
    after.val = before.val ++ cases.val.flatMap (·.args.val) := by
  let expected := before.val ++ cases.val.flatMap (·.args.val)
  unfold opt.ir.term_uses_loop at ran
  refine loop_partial _
    (fun state : alloc.vec.Vec ssa.ValId × Usize =>
      state.1.val ++ (cases.val.drop state.2.val).flatMap (·.args.val) = expected)
    (fun out => out.val = expected) ?_ _ (by simp [expected]) _ ran
  rintro ⟨out, cursor⟩ prior
  constructor
  · intro out' stopped
    simp only [opt.ir.term_uses_loop.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · rename_i finished
      cases Result.ok_injective stopped
      have last : cases.val.length ≤ cursor.val := by simpa using finished
      simpa only [List.drop_eq_nil_of_le last, List.flatMap_nil, List.append_nil] using prior
  · intro next advanced
    simp only [opt.ir.term_uses_loop.body] at advanced
    split at advanced
    · simp only [bind_eq_ok] at advanced
      obtain ⟨sc, read, pushed, push, nextIndex, advance, advanced⟩ := advanced
      cases Result.ok_injective advanced
      obtain ⟨inside, scAt⟩ := vidx_ok _ _ _ read
      change pushed.val ++ (cases.val.drop nextIndex.val).flatMap (·.args.val) = expected
      rw [append_uses push, deref_val, add1_ok _ _ advance, List.append_assoc]
      rw [List.drop_eq_getElem_cons inside, ← scAt] at prior
      exact prior
    · cases Result.ok_injective advanced

theorem pair_uses {left right : ssa.ValId} {uses : alloc.vec.Vec ssa.ValId}
    (ran : (do
      let next ← (alloc.vec.Vec.new ssa.ValId).push left
      next.push right) = ok uses) :
    uses.val = [left, right] := by
  obtain ⟨_, pushed, ran⟩ := (bind_eq_ok _ _ _).mp ran
  rw [push_ok _ _ _ ran, push_ok _ _ _ pushed]
  rfl

theorem solo_uses {v : ssa.ValId} {uses : alloc.vec.Vec ssa.ValId}
    (ran : (alloc.vec.Vec.new ssa.ValId).push v = ok uses) :
    uses.val = [v] := by
  rw [push_ok _ _ _ ran]
  rfl

theorem args_uses {args uses : alloc.vec.Vec ssa.ValId}
    (ran : opt.ir.push_all args.deref (alloc.vec.Vec.new ssa.ValId) = ok uses) :
    uses.val = args.val := by
  simpa [deref_val, alloc.vec.Vec.new] using append_uses ran

private theorem branch_uses {cond : ssa.ValId} {a b : ssa.BlockId}
    {yes no uses : alloc.vec.Vec ssa.ValId}
    (ran : opt.ir.term_uses (.Branch cond a yes b no) (alloc.vec.Vec.new ssa.ValId) = ok uses) :
    uses.val = cond :: (yes.val ++ no.val) := by
  simp only [opt.ir.term_uses, bind_eq_ok] at ran
  obtain ⟨_, pushed, _, yesUses, noUses⟩ := ran
  rw [append_uses noUses, append_uses yesUses, deref_val, deref_val, solo_uses pushed]
  rfl

private theorem switch_term_uses {val : ssa.ValId} {kind : ssa.SwitchKind}
    {cases : alloc.vec.Vec ssa.SwitchCase} {target : ssa.BlockId} {args uses : alloc.vec.Vec ssa.ValId}
    (ran : opt.ir.term_uses (.Switch val kind cases target args) (alloc.vec.Vec.new ssa.ValId) = ok uses) :
    uses.val = val :: (cases.val.flatMap (·.args.val) ++ args.val) := by
  simp only [opt.ir.term_uses, bind_eq_ok] at ran
  obtain ⟨_, pushed, _, caseUses, defUses⟩ := ran
  rw [append_uses defUses, switch_uses caseUses, deref_val, solo_uses pushed]
  rfl

theorem branch_condition {cond : ssa.ValId} {a b : ssa.BlockId}
    {yes no uses : alloc.vec.Vec ssa.ValId}
    (ran : opt.ir.term_uses (.Branch cond a yes b no) (alloc.vec.Vec.new ssa.ValId) = ok uses) :
    cond ∈ uses.val := by
  rw [branch_uses ran]
  exact List.mem_cons_self

theorem switch_condition {val : ssa.ValId} {kind : ssa.SwitchKind}
    {cases : alloc.vec.Vec ssa.SwitchCase} {target : ssa.BlockId} {args uses : alloc.vec.Vec ssa.ValId}
    (ran : opt.ir.term_uses (.Switch val kind cases target args) (alloc.vec.Vec.new ssa.ValId) = ok uses) :
    val ∈ uses.val := by
  rw [switch_term_uses ran]
  exact List.mem_cons_self

theorem arm_args_used {term : ssa.SsaTerm} {uses : alloc.vec.Vec ssa.ValId} {arm : U32} {v : ssa.ValId}
    (ran : opt.ir.term_uses term (alloc.vec.Vec.new ssa.ValId) = ok uses) (member : v ∈ armArgs term arm) :
    v ∈ uses.val := by
  cases term <;> simp only [armArgs] at member <;> try exact (List.not_mem_nil member).elim
  case Jump target args =>
    rw [args_uses ran]
    split at member
    · exact member
    · exact (List.not_mem_nil member).elim
  case Branch cond yes yesArgs no noArgs =>
    rw [branch_uses ran]
    apply List.mem_cons_of_mem
    split at member
    · exact List.mem_append_left _ member
    · split at member
      · exact List.mem_append_right _ member
      · exact (List.not_mem_nil member).elim
  case Switch discr kind cases target args =>
    rw [switch_term_uses ran]
    apply List.mem_cons_of_mem
    split at member
    · exact List.mem_append_right _ member
    · split at member
      · cases found : cases.val[arm.val - opt.ir.ARM_CASE0.val]? with
        | none => simp [found] at member
        | some armCase =>
          have memberCase : armCase ∈ cases.val := List.mem_of_getElem? found
          have arg : v ∈ armCase.args.val := by simpa only [found, Option.map_some, Option.getD_some] using member
          exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨armCase, memberCase, arg⟩)
      · exact (List.not_mem_nil member).elim

end BeamcProofs.Opt.Extracted.FactOperands
