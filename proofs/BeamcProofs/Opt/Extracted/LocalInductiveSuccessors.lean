import BeamcProofs.Opt.Extracted.LocalInductiveEdges
import BeamcProofs.Opt.Extracted.LocalInductiveQueue

namespace BeamcProofs.Opt.Extracted.LocalInductive

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem)
open BeamcProofs.Ssa (bind_eq_ok add1_ok)
open Specret (read_row)

def SideExit (block : ssa.SsaBlock) (target : ssa.BlockId) : Prop :=
  ∃ instr ∈ block.instrs.val, opt.ir.instr_side_exit instr = ok (some target)

def FeasibleArm (f : ssa.SsaFunction) (defs : Slice opt.cfg.DefSite) (cv : Slice Fact)
    (term : ssa.SsaTerm) (arms : Arms) (target : ssa.BlockId) : Prop :=
  ∃ arm refinement, (arm, target) ∈ arms.val ∧
    opt.facts.refine_arm f defs cv term arm = ok refinement ∧ refinement.feasible = true

theorem side_exits {block : ssa.SsaBlock} {marks result : Marks} {stack next : Stack} {term : ssa.SsaTerm}
    (bound : stack.len.val ≤ stack.items.val.length)
    (run : opt.fold.local_inductive_loop0_loop0 marks stack block 0#usize = ok (result, next, term)) :
    Growth marks result stack next ∧ term = block.term ∧
      ∀ target, SideExit block target → bmem result target.val = true := by
  unfold opt.fold.local_inductive_loop0_loop0 at run
  let visited (seen : Marks) (i : Nat) := ∀ (k : Nat) instr (target : ssa.BlockId), k < i → block.instrs.val[k]? = some instr →
    opt.ir.instr_side_exit instr = ok (some target) → bmem seen target.val = true
  refine loop_partial _ (fun (seen, queue, i) => Growth marks seen stack queue ∧ visited seen i.val)
    (fun (seen, queue, term) => Growth marks seen stack queue ∧ term = block.term ∧
      ∀ target, SideExit block target → bmem seen target.val = true) ?_ _ ?_ _ run
  · rintro ⟨seen, queue, i⟩ ⟨history, prefixMarked⟩
    constructor
    · rintro ⟨seen', queue', term⟩ stop
      simp only [opt.fold.local_inductive_loop0_loop0.body] at stop
      split at stop
      · simp [bind_eq_ok] at stop
      · rename_i complete
        cases Result.ok_injective stop
        refine ⟨history, rfl, fun target ⟨instr, member, side⟩ => ?_⟩
        obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem member
        have endIndex : block.instrs.val.length ≤ i.val := by simpa using complete
        exact prefixMarked j _ target (by omega) (List.getElem?_eq_getElem inside) side
    · rintro ⟨seen', queue', j⟩ step
      simp only [opt.fold.local_inductive_loop0_loop0.body] at step
      split at step
      · obtain ⟨instr, read, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨exit, side, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨marks', stack'⟩, added, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, advance, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        have nextIndex := add1_ok _ _ advance
        have update : Growth seen seen' queue queue' ∧
            ∀ target, exit = some target → bmem seen' target.val = true := by
          cases exit with
          | none => cases Result.ok_injective added; exact ⟨.refl history.bounded, by simp⟩
          | some target =>
            obtain ⟨growth, marked⟩ := enqueue history.bounded added
            exact ⟨growth, fun t chosen => Option.some.inj chosen ▸ marked⟩
        refine ⟨history.trans update.1, ?_⟩
        intro k chosen target before atChosen matchExit
        by_cases same : k = i.val
        · subst k
          have eq := Option.some.inj ((read_row read).symm.trans atChosen)
          subst chosen
          exact update.2 target (Result.ok_injective (side.symm.trans matchExit))
        · exact update.1.marked target.val (prefixMarked k chosen target (by omega) atChosen matchExit)
      · cases Result.ok_injective step
  · exact ⟨.refl bound, fun _ _ _ h => by simp at h⟩

theorem feasible_arms {f : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite} {cv : Slice Fact}
    {term : ssa.SsaTerm} {arms : Arms} {marks result : Marks} {stack next : Stack}
    (bound : stack.len.val ≤ stack.items.val.length)
    (run : opt.fold.local_inductive_loop0_loop1 f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types defs cv marks stack term arms 0#usize = ok (result, next)) :
    Growth marks result stack next ∧
      ∀ target, FeasibleArm f defs cv term arms target → bmem result target.val = true := by
  unfold opt.fold.local_inductive_loop0_loop1 at run
  let visited (seen : Marks) (i : Nat) := ∀ (k : Nat) (arm : U32) (target : ssa.BlockId) (refinement : opt.facts.EdgeRefine), k < i → arms.val[k]? = some (arm, target) →
    opt.facts.refine_arm f defs cv term arm = ok refinement → refinement.feasible = true → bmem seen target.val = true
  refine loop_partial _ (fun (seen, queue, i) => Growth marks seen stack queue ∧ visited seen i.val)
    (fun (seen, queue) => Growth marks seen stack queue ∧
      ∀ target, FeasibleArm f defs cv term arms target → bmem seen target.val = true) ?_ _ ?_ _ run
  · rintro ⟨seen, queue, i⟩ ⟨history, prefixMarked⟩
    constructor
    · rintro ⟨seen', queue'⟩ stop
      simp only [opt.fold.local_inductive_loop0_loop1.body] at stop
      split at stop
      · simp [bind_eq_ok] at stop
      · rename_i complete
        cases Result.ok_injective stop
        refine ⟨history, fun target ⟨arm, refinement, member, refined, feasible⟩ => ?_⟩
        obtain ⟨j, inside, read⟩ := List.getElem_of_mem member
        have endIndex : arms.val.length ≤ i.val := by simpa using complete
        have atArm := (List.getElem?_eq_getElem inside).trans (congrArg some read)
        exact prefixMarked j arm target refinement (by omega) atArm refined feasible
    · rintro ⟨seen', queue', j⟩ step
      simp only [opt.fold.local_inductive_loop0_loop1.body] at step
      split at step
      · obtain ⟨⟨arm, target⟩, read, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨refinement, refined, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, added, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, advance, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        have nextIndex := add1_ok _ _ advance
        have update : Growth seen seen' queue queue' ∧
            (refinement.feasible = true → bmem seen' target.val = true) := by
          split at added
          · obtain ⟨growth, marked⟩ := enqueue history.bounded added
            exact ⟨growth, fun _ => marked⟩
          · rename_i infeasible
            cases Result.ok_injective added
            exact ⟨.refl history.bounded, fun feasible => False.elim (infeasible feasible)⟩
        refine ⟨history.trans update.1, ?_⟩
        intro k actual dest rf before atActual refined' feasible
        by_cases same : k = i.val
        · subst k
          have eq := Prod.mk.inj (Option.some.inj ((read_row read).symm.trans atActual))
          obtain ⟨rfl, rfl⟩ := eq
          have sameRefinement := Result.ok_injective (refined.symm.trans refined')
          subst rf
          exact update.2 feasible
        · exact update.1.marked dest.val (prefixMarked k actual dest rf (by omega) atActual refined' feasible)
      · cases Result.ok_injective step
  · exact ⟨.refl bound, fun _ _ _ _ h => by simp at h⟩

end BeamcProofs.Opt.Extracted.LocalInductive
