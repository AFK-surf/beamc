import BeamcProofs.Opt.Extracted.EscapeDefinitions

namespace BeamcProofs.Opt.Extracted.EscapeFlags

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open Specret (Values)

private def immediateDefinition : ssa.SsaInstr → Result Bool
  | ssa.SsaInstr.ConstSmall _ _ => ok true
  | ssa.SsaInstr.ConstAtom _ _ => ok true
  | ssa.SsaInstr.ConstNil _ => ok true
  | ssa.SsaInstr.ConstFloatBits _ _ => ok false
  | ssa.SsaInstr.BoxI64 _ _ => ok false
  | ssa.SsaInstr.UnboxI64 _ _ _ => ok false
  | ssa.SsaInstr.Add _ _ _ _ => ok false
  | ssa.SsaInstr.Sub _ _ _ _ => ok false
  | ssa.SsaInstr.Mul _ _ _ _ => ok false
  | ssa.SsaInstr.IntDiv _ _ _ _ => ok false
  | ssa.SsaInstr.IntRem _ _ _ _ => ok false
  | ssa.SsaInstr.CmpEq _ _ _ => ok false
  | ssa.SsaInstr.CmpLt _ _ _ => ok false
  | ssa.SsaInstr.MakeTuple _ _ _ => ok false
  | ssa.SsaInstr.TupleGet _ _ _ => ok false
  | ssa.SsaInstr.MakeCons _ _ _ => ok false
  | ssa.SsaInstr.ConsHead _ _ => ok false
  | ssa.SsaInstr.ConsTail _ _ => ok false
  | ssa.SsaInstr.CallDirect _ _ _ _ => ok false
  | ssa.SsaInstr.CallBif _ _ _ _ _ => ok false
  | ssa.SsaInstr.CallApply _ _ _ _ _ => ok false
  | ssa.SsaInstr.Send _ _ _ _ => ok false
  | ssa.SsaInstr.RecvPeek _ _ => ok false
  | ssa.SsaInstr.RecvWait _ _ => ok false
  | ssa.SsaInstr.RecvRemove => ok false
  | ssa.SsaInstr.RedsCheck _ => ok false
  | ssa.SsaInstr.HeapCheck _ => ok false
  | ssa.SsaInstr.Line _ => ok false
  | ssa.SsaInstr.ConstLiteral _ _ => ok false
  | ssa.SsaInstr.MakeFun _ _ _ => ok false
  | ssa.SsaInstr.CallFun _ _ _ _ => ok false
  | ssa.SsaInstr.Prim _ _ _ _ => ok false

private theorem immediate_same {f g : ssa.SsaFunction} (rows : FunctionRows SameOperands f g)
    (defs : Slice opt.cfg.DefSite) (fx : opt.facts.Facts) (fi : Usize) (v : ssa.ValId) :
    opt.escape.is_immediate f defs fx fi v = opt.escape.is_immediate g defs fx fi v := by
  unfold opt.escape.is_immediate
  congr 1
  funext fact
  cases fact
  all_goals try solve | rfl
  all_goals
    simp only
    simp only [lift, bind_ok]
    congr 1
    funext site
    cases site
    case Instr b i =>
      simp only
      apply bind_rows rows.2
      intro left right same
      apply bind_rows same.2
      intro old new related
      change immediateDefinition old = immediateDefinition new
      have clearSame (instr : ssa.SsaInstr) : immediateDefinition instr = immediateDefinition (clear instr) := by
        cases instr <;> rfl
      rw [clearSame old, clearSame new, related]
    all_goals rfl

private theorem add_child_same {f g : ssa.SsaFunction} (rows : FunctionRows SameOperands f g)
    (defs : Slice opt.cfg.DefSite) (fx : opt.facts.Facts) (fi : Usize) (v : ssa.ValId) (work : Values) :
    opt.escape.add_tree_child f defs fx fi v work = opt.escape.add_tree_child g defs fx fi v work := by
  unfold opt.escape.add_tree_child
  rw [immediate_same rows]

private def enqueue (f : ssa.SsaFunction) (defs : Slice opt.cfg.DefSite) (fx : opt.facts.Facts)
    (fi : Usize) (work elems : Values) :=
  opt.escape.add_tree_children_loop f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types f.ret_types
    f.blocks f.val_types defs fx fi work elems 0#usize

private theorem enqueue_same {f g : ssa.SsaFunction} (rows : FunctionRows SameOperands f g)
    (defs : Slice opt.cfg.DefSite) (fx : opt.facts.Facts) (fi : Usize) (work elems : Values) :
    enqueue f defs fx fi work elems = enqueue g defs fx fi work elems := by
  unfold enqueue opt.escape.add_tree_children_loop
  apply congrArg (fun step => loop step (work, 0#usize))
  funext state
  obtain ⟨current, i⟩ := state
  unfold opt.escape.add_tree_children_loop.body
  dsimp only
  split
  · congr 1
    funext child
    rw [add_child_same rows]
  · rfl

private theorem compatible_constructor {a b : ssa.SsaInstr} (rows : Clears a b) :
    (∀ dst elems, a = .MakeTuple dst elems false → b = .MakeTuple dst elems false) ∧
    (∀ dst head tail, a = .MakeCons dst head tail → b = .MakeCons dst head tail) := by
  constructor
  · intro dst elems original
    subst a
    cases b <;> cases rows.1
    rename_i flag
    cases flag
    · rfl
    · cases rows.2 rfl
  · intro dst head tail original
    subst a
    cases b <;> cases rows.1
    rfl

/-- Removing a stack placement hint preserves a successful ownership-tree
expansion. A formerly ineligible tuple can become eligible after a clear. -/
theorem add_children_preserved {f g : ssa.SsaFunction} (rows : FunctionRows Clears f g)
    {defs : Slice opt.cfg.DefSite} {fx : opt.facts.Facts} {fi : Usize} {v : ssa.ValId} {work next : Values}
    (run : opt.escape.add_tree_children f defs fx fi v work = ok (true, next)) :
    opt.escape.add_tree_children g defs fx fi v work = ok (true, next) := by
  have operands := rows.weaken (s := SameOperands) (fun _ _ same => same.1)
  unfold opt.escape.add_tree_children at run ⊢
  simp only [lift, bind_ok] at run ⊢
  obtain ⟨site, atSite, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [atSite, bind_ok]
  cases site <;> try cases Result.ok_injective run
  case Instr b i =>
    dsimp only
    obtain ⟨row, read, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨target, row', aligned⟩ := index_pair rows.2 _ read
    rw [row', bind_ok]
    obtain ⟨instr, atInstr, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨revised, counterpart, alignedInstr⟩ := index_pair aligned.2 _ atInstr
    rw [counterpart, bind_ok]
    have shapes := compatible_constructor alignedInstr
    cases kind : instr <;> rw [kind] at run
    all_goals try solve | cases Result.ok_injective run
    case MakeTuple dst elems flag =>
      cases flag
      · rw [shapes.1 _ _ kind]
        change (do let new ← enqueue g defs fx fi work elems; ok (true, new)) = ok (true, next)
        rw [← enqueue_same operands]
        exact run
      · cases Result.ok_injective run
    case MakeCons dst head tail =>
      rw [shapes.2 _ _ _ kind]
      change (do
        let buffer ← opt.escape.add_tree_child g defs fx fi head work
        let result ← opt.escape.add_tree_child g defs fx fi tail buffer
        ok (true, result)) = ok (true, next)
      simp only [← add_child_same operands]
      exact run

end BeamcProofs.Opt.Extracted.EscapeFlags
