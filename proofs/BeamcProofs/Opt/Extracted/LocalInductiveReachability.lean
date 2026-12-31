import BeamcProofs.Opt.Extracted.LocalInductiveBlocks
import BeamcProofs.Opt.Extracted.LocalInductiveSuccessors

namespace BeamcProofs.Opt.Extracted.LocalInductive

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem insert_spec new_spec)
open BeamcProofs.Ssa (bind_eq_ok cast_usize)
open Specret (read_row)

def Successor (f : ssa.SsaFunction) (defs : Slice opt.cfg.DefSite) (cv : Slice Fact)
    (block : ssa.SsaBlock) (target : ssa.BlockId) : Prop :=
  SideExit block target ∨ ∃ arms,
    opt.ir.term_arms block.term (alloc.vec.Vec.new (U32 × ssa.BlockId)) = ok arms ∧
      FeasibleArm f defs cv block.term arms target

inductive Reachable (f : ssa.SsaFunction) (defs : Slice opt.cfg.DefSite) (cv : Slice Fact) : Nat → Prop where
  | entry : Reachable f defs cv 0
  | next {source : Nat} {block : ssa.SsaBlock} {target : ssa.BlockId} :
      Reachable f defs cv source → f.blocks.val[source]? = some block → Successor f defs cv block target →
        Reachable f defs cv target.val

private structure Visited (f : ssa.SsaFunction) (defs : Slice opt.cfg.DefSite) (cv : Slice Fact)
    (marks : Marks) (stack : Stack) : Prop where
  bounded : stack.len.val ≤ stack.items.val.length
  entry : bmem marks 0 = true
  queued : ∀ target ∈ pending stack, bmem marks target.val = true
  closed : ∀ (b : Nat) block target, bmem marks b = true → (∀ q ∈ pending stack, q.val ≠ b) →
    f.blocks.val[b]? = some block → Successor f defs cv block target → bmem marks target.val = true

private theorem traverse {f : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite} {cv : Slice Fact}
    {marks result : Marks} {stack : Stack} (start : Visited f defs cv marks stack)
    (run : opt.fold.local_inductive_loop0 f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types defs cv marks stack = ok result) :
    ∀ b, Reachable f defs cv b → bmem result b = true := by
  unfold opt.fold.local_inductive_loop0 at run
  refine loop_partial _ (fun (seen, queue) => Visited f defs cv seen queue)
    (fun seen => ∀ b, Reachable f defs cv b → bmem seen b = true) ?_ _ start _ run
  rintro ⟨seen, queue⟩ visited
  constructor
  · intro result stop
    simp only [opt.fold.local_inductive_loop0.body, opt.util.Stack.is_empty, bind_ok] at stop
    split at stop
    · rename_i empty
      cases Result.ok_injective stop
      have noPending : pending queue = [] := by
        have length : queue.len = 0#usize := by simpa using empty
        simp [pending, length]
      intro b reachable
      induction reachable with
      | entry => exact visited.entry
      | next _ row edge induction => exact visited.closed _ _ _ induction (by simp [noPending]) row edge
    · simp [bind_eq_ok] at stop
  · rintro ⟨seen', queue'⟩ step
    simp only [opt.fold.local_inductive_loop0.body, opt.util.Stack.is_empty, bind_ok] at step
    split at step
    · cases Result.ok_injective step
    · obtain ⟨⟨top, rest⟩, taken, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨bound, popped⟩ := stack_take_pending taken
      simp only [lift, bind_ok] at step
      obtain ⟨block, readBlock, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _, term⟩, scanned, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨arms, enumerated, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, advanced, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      obtain ⟨sides, rfl, coveredSides⟩ := side_exits bound scanned
      obtain ⟨normal, coveredArms⟩ := feasible_arms sides.bounded advanced
      have growth := sides.trans normal
      have topAt : f.blocks.val[top.val]? = some block := by simpa only [cast_usize] using read_row readBlock
      refine ⟨growth.bounded, growth.marked _ visited.entry, ?_, ?_⟩
      · exact growth.queueMarked (fun target old => visited.queued target (by simp [popped, old]))
      · intro b row target marked offStack atRow successor
        by_cases active : b = top.val
        · subst b
          have same := Option.some.inj (atRow.symm.trans topAt)
          subst row
          rcases successor with side | ⟨actualArms, listed, feasible⟩
          · exact normal.marked _ (coveredSides target side)
          · have sameArms := Result.ok_injective (listed.symm.trans enumerated)
            subst actualArms
            exact coveredArms target feasible
        · have markedBefore : bmem seen b = true := by
            cases prior : bmem seen b with
            | true => rfl
            | false =>
              obtain ⟨target, queued, eq⟩ := growth.queued b prior marked
              exact (offStack target queued eq).elim
          refine growth.marked _ (visited.closed b row target markedBefore ?_ atRow successor)
          intro q queued
          rw [popped, List.mem_append] at queued
          rcases queued with prior | justPopped
          · exact offStack q (growth.retained q prior)
          · obtain rfl := List.mem_singleton.mp justPopped
            exact Ne.symm active

theorem accepted_reachable {f : ssa.SsaFunction} {lits : Slice ssa.LitNode} {defs : Slice opt.cfg.DefSite}
    {cv : Slice Fact} {rets : Returns} (run : opt.fold.local_inductive f lits defs cv rets = ok true) :
    ∀ (b : Nat) block, f.blocks.val[b]? = some block → Reachable f defs cv b →
      Nonempty (BlockCheck f lits defs cv rets block) := by
  unfold opt.fold.local_inductive at run
  obtain ⟨initial, initialBy, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨empty, emptyBy, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, first⟩, inserted, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨queue, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨marks, traversed, run⟩ := (bind_eq_ok _ _ _).mp run
  have emptyEq : empty = ⟨alloc.vec.Vec.new U32, 0#usize⟩ := by
    simpa [opt.util.Stack.new] using emptyBy.symm
  have onlyMark (b : Nat) : bmem first b = decide (b = 0) := by
    obtain ⟨created, createdBy, zero⟩ := new_spec f.blocks.len
    have initialEq := Result.ok_injective (createdBy.symm.trans initialBy)
    subst initial
    obtain ⟨expected, performed, allBits⟩ := insert_spec created (0#usize)
    have eq := congrArg Prod.snd (Result.ok_injective (performed.symm.trans inserted))
    change expected = first at eq
    subst expected
    simpa [zero] using allBits b
  have initialMark : bmem first 0 = true := by simp [onlyMark]
  obtain ⟨bound, quoted⟩ := stack_push_pending (by simp [emptyEq, alloc.vec.Vec.new]) pushed
  have onlyEntry : pending queue = [0#u32] := by
    rw [quoted, emptyEq]
    simp [pending]
  have start : Visited f defs cv first queue := by
    refine ⟨bound, initialMark, ?_, ?_⟩
    · intro t queued
      rw [onlyEntry, List.mem_singleton] at queued
      subst t
      exact initialMark
    · intro b block target seen offQueue
      have zero : b = 0 := by simpa [onlyMark] using seen
      subst b
      exact (offQueue 0#u32 (by simp [onlyEntry]) rfl).elim
  exact fun b block located reachable => blocks run b block located (traverse start traversed b reachable)

end BeamcProofs.Opt.Extracted.LocalInductive
