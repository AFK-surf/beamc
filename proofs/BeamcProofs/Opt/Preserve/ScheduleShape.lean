import BeamcProofs.Opt.Extracted.ScheduleArithmetic
import BeamcProofs.Opt.Preserve.Skeleton
import BeamcProofs.Opt.FullPassSound.Gvn.VerifierDefinitions
import BeamcProofs.Ssa.VerifyReds
import BeamcProofs.Ssa.VerifyWF
/-
  The shape of one accepted scheduler swap.

  `ScheduleArithmetic.Swap f g` exchanges two adjacent pure arithmetic instructions
  (`Add`/`Sub`/`Mul`) of one block that read neither each other's result and leave through the
  same overflow exit (both none, or both the same block). Everything else is unchanged.
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.Extracted.ScheduleArithmetic (Swap)
open BeamcProofs.Opt.FullPassSound.Gvn (verifierDestinations verifierBlockDefinitions)

/-- A pure arithmetic instruction with its destination, operands and overflow exit. -/
def ArithOp (ins : ssa.SsaInstr) (dst lhs rhs : ssa.ValId) (exit : Option ssa.BlockId) : Prop :=
  ins = .Add dst lhs rhs exit ∨ ins = .Sub dst lhs rhs exit ∨ ins = .Mul dst lhs rhs exit

theorem arith_of_side_eq {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {dst : ssa.ValId}
    {args : alloc.vec.Vec ssa.ValId} {exit : Option ssa.BlockId}
    (h : opt.rewrite.is_pure_arith_side_eq f ins = ok (some (dst, args, exit))) :
    ∃ lhs rhs, ArithOp ins dst lhs rhs exit ∧ args.val = [lhs, rhs] := by
  unfold opt.rewrite.is_pure_arith_side_eq at h
  cases ins
  all_goals try (simp at h; done)
  all_goals
    rename_i d l r o
    rw [bind_eq_ok] at h; obtain ⟨u1, hu1, h⟩ := h
    rw [bind_eq_ok] at h; obtain ⟨u2, hu2, h⟩ := h
    simp only [lift, bind_ok] at h
    split at h
    · simp at h
    rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h
    rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h
    split at h
    · simp at h
    have e := Result.ok_injective h
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    have v1 := push_ok _ _ _ hu1
    have spec := alloc.vec.Vec.resize_spec ssa.ValId.Insts.CoreCloneClone u1 2#usize r rfl
    rw [hu2] at spec
    have v2 := (WP.spec_ok _).mp spec
    refine ⟨l, r, by simp [ArithOp], ?_⟩
    simp [alloc.vec.Vec.with_capacity] at v1
    simp [v1] at v2
    rw [v2]; rfl

theorem ArithOp.edge {ins : ssa.SsaInstr} {dst lhs rhs : ssa.ValId} {exit : Option ssa.BlockId}
    (h : ArithOp ins dst lhs rhs exit) : edgeOf ins = exit := by
  rcases h with rfl | rfl | rfl <;> rfl

theorem ArithOp.dests {ins : ssa.SsaInstr} {dst lhs rhs : ssa.ValId} {exit : Option ssa.BlockId}
    (h : ArithOp ins dst lhs rhs exit) : verifierDestinations ins = [dst] := by
  rcases h with rfl | rfl | rfl <;> rfl

theorem ArithOp.uses {ins : ssa.SsaInstr} {dst lhs rhs : ssa.ValId} {exit : Option ssa.BlockId}
    (h : ArithOp ins dst lhs rhs exit) :
    ∃ u, ssa.verify.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok u ∧ u.val = [lhs, rhs] := by
  rcases h with rfl | rfl | rfl <;>
  · simp only [ssa.verify.instr_uses]
    obtain ⟨u1, h1, v1⟩ : ∃ u1, alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) lhs = ok u1 ∧
        u1.val = [lhs] := by
      have : (alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) lhs) ⦃ w => w.val = [lhs] ⦄ := by
        step; simp_all [alloc.vec.Vec.new]
      exact (spec_iff_ok _ _).1 this
    obtain ⟨u2, h2, v2⟩ : ∃ u2, alloc.vec.Vec.push u1 rhs = ok u2 ∧ u2.val = [lhs, rhs] := by
      have : (alloc.vec.Vec.push u1 rhs) ⦃ w => w.val = [lhs, rhs] ⦄ := by
        step; simp_all
      exact (spec_iff_ok _ _).1 this
    exact ⟨u2, by rw [h1, bind_ok, h2], v2⟩

theorem ArithOp.not_charge {ins : ssa.SsaInstr} {dst lhs rhs : ssa.ValId}
    {exit : Option ssa.BlockId} (h : ArithOp ins dst lhs rhs exit) : ¬ IsCharge ins := by
  rintro ⟨c, hc, _⟩
  rcases h with rfl | rfl | rfl <;> cases hc

theorem same_exit_eq {a b : Option ssa.BlockId} (h : opt.rewrite.same_arithmetic_exit a b = ok true) :
    a = b := by
  unfold opt.rewrite.same_arithmetic_exit at h
  cases a <;> cases b <;>
    simp [ssa.BlockId.Insts.CoreCmpPartialEqBlockId.eq] at h ⊢
  exact h

/-- `uses_val xs v = ok false` says `v` is not among `xs`. -/
theorem uses_val_false {xs : Slice ssa.ValId} {v : ssa.ValId}
    (h : opt.rewrite.uses_val xs v = ok false) : v ∉ xs.val := by
  unfold opt.rewrite.uses_val opt.rewrite.uses_val_loop at h
  refine BeamcProofs.Opt.Extracted.loop_partial _ (fun (z : Std.Usize × Bool) => z.2 = false → v ∉ xs.val.take z.1.val)
    (fun r => r = false → v ∉ xs.val) ?_ _ (by simp) _ h rfl
  rintro ⟨i, hit⟩ prior
  constructor
  · intro r done
    simp only [opt.rewrite.uses_val_loop.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i outside
      cases Result.ok_injective done
      intro hf
      have hle : xs.val.length ≤ i.val := by simpa using outside
      have := prior hf
      rwa [List.take_of_length_le hle] at this
  · rintro ⟨i', hit'⟩ step
    simp only [opt.rewrite.uses_val_loop.body] at step
    split at step
    · rename_i inside
      have hi : i.val < xs.val.length := by simpa using inside
      rw [bind_eq_ok] at step; obtain ⟨vi, hvi, step⟩ := step
      simp only [ssa.ValId.Insts.CoreCmpPartialEqValId.eq, bind_ok] at step
      rw [bind_eq_ok] at step; obtain ⟨hit1, hhit1, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨i2, hi2, step⟩ := step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      intro hf
      have hvi' : vi = xs.val[i.val] := by
        have := Slice.index_usize_spec xs i (by simpa using inside)
        rw [hvi] at this
        simpa using (WP.spec_ok _).mp this
      have hi2v : i2.val = i.val + 1 := by
        have := UScalar.add_equiv i 1#usize
        rw [hi2] at this; simp at this; omega
      split at hhit1
      · cases Result.ok_injective hhit1; cases hf
      · rename_i hne
        cases Result.ok_injective hhit1
        rw [hi2v, List.take_add_one, List.getElem?_eq_getElem hi]
        simp only [Option.toList_some, List.mem_append, List.mem_singleton, not_or]
        refine ⟨prior hf, fun e => hne ?_⟩
        simp [hvi', e]
    · simp at step


/-- The index exchange of a swap at `j, j + 1`. -/
def swapIdx (j i : Nat) : Nat := if i = j then j + 1 else if i = j + 1 then j else i

theorem swapIdx_lt {j i n : Nat} (hj : j + 1 < n) (hi : i < n) : swapIdx j i < n := by
  unfold swapIdx; split_ifs <;> omega

/-- What one accepted swap does, as positions. -/
inductive SwapFacts (f g : ssa.SsaFunction) : Prop where
  | intro (row j : Nat) (blk : ssa.SsaBlock) (instrs' : List ssa.SsaInstr)
      (leftDst rightDst lL rL lR rR : ssa.ValId) (exit : Option ssa.BlockId)
      (blockAt : f.blocks.val[row]? = some blk)
      (inside : j + 1 < blk.instrs.val.length)
      (arithL : ArithOp (blk.instrs.val[j]'(by omega)) leftDst lL rL exit)
      (arithR : ArithOp (blk.instrs.val[j + 1]'inside) rightDst lR rR exit)
      (indepL : leftDst ∉ [lR, rR])
      (indepR : rightDst ∉ [lL, rL])
      (distinct : leftDst ≠ rightDst)
      (length' : instrs'.length = blk.instrs.val.length)
      (at' : ∀ i, i < instrs'.length → instrs'[i]? = blk.instrs.val[swapIdx j i]?)
      (others : ∀ b, b ≠ row → g.blocks.val[b]? = f.blocks.val[b]?)
      (rowAt : ∃ blk', g.blocks.val[row]? = some blk' ∧ blk'.id = blk.id ∧
        blk'.params = blk.params ∧ blk'.term = blk.term ∧ blk'.instrs.val = instrs')
      (length : g.blocks.val.length = f.blocks.val.length)
      (header : g = { f with blocks := g.blocks }) : SwapFacts f g

theorem swap_facts {f g : ssa.SsaFunction} (sw : Swap f g) : SwapFacts f g := by
  obtain ⟨row, first, second, adjacent, block, blockAt, left, right, leftAt, rightAt,
    leftDst, rightDst, leftArgs, rightArgs, leftExit, rightExit, leftArith, rightArith,
    sameExit, independentLeft, independentRight, distinct, result, swapped, writeback⟩ := sw
  have hsecond : second.val = first.val + 1 := by
    have := UScalar.sub_equiv second 1#usize
    rw [adjacent] at this; simp at this; omega
  have inL : first.val < block.instrs.val.length := (List.getElem?_eq_some_iff.mp leftAt).1
  have inR : second.val < block.instrs.val.length := (List.getElem?_eq_some_iff.mp rightAt).1
  have hl := (List.getElem?_eq_some_iff.mp leftAt).2
  have hr := (List.getElem?_eq_some_iff.mp rightAt).2
  obtain ⟨lL, rL, aL, argsL⟩ := arith_of_side_eq leftArith
  obtain ⟨lR, rR, aR, argsR⟩ := arith_of_side_eq rightArith
  have exitEq := same_exit_eq sameExit
  subst exitEq
  have : Inhabited ssa.SsaInstr := ⟨.RecvRemove⟩
  have spec := core.slice.Slice.swap_spec block.instrs.slice first second inL inR
  rw [swapped] at spec
  obtain ⟨hlen, atLeft, atRight, othersSw⟩ := (WP.spec_ok result).mp spec
  change result.val.length = block.instrs.val.length at hlen
  change result.val[first.val]! = block.instrs.val[second.val]! at atLeft
  change result.val[second.val]! = block.instrs.val[first.val]! at atRight
  have hr' : block.instrs.val[first.val + 1]'(by omega) = right :=
    (List.getElem?_eq_some_iff.mp (hsecond ▸ rightAt)).2
  have hget : ∀ i, i < result.val.length →
      result.val[i]? = block.instrs.val[swapIdx first.val i]? := by
    intro i hi
    by_cases h1 : i = first.val
    · subst h1
      rw [show swapIdx first.val first.val = second.val by simp [swapIdx, hsecond]]
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem inR,
        ← getElem!_pos result.val first.val hi, ← getElem!_pos block.instrs.val second.val inR, atLeft]
    · by_cases h2 : i = first.val + 1
      · subst h2
        rw [show swapIdx first.val (first.val + 1) = first.val by simp [swapIdx]]
        rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem inL,
          ← getElem!_pos result.val _ hi, ← getElem!_pos block.instrs.val first.val inL, ← atRight,
          hsecond]
      · rw [show swapIdx first.val i = i by simp [swapIdx, h1, h2]]
        have := othersSw i h1 (by omega)
        change result.val[i]! = block.instrs.val[i]! at this
        rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega),
          ← getElem!_pos result.val i hi, ← getElem!_pos block.instrs.val i (by omega), this]
  have notL : leftDst ∉ [lR, rR] := by
    have := uses_val_false independentLeft
    simpa [alloc.vec.Vec.deref, argsR] using this
  have notR : rightDst ∉ [lL, rL] := by
    have := uses_val_false independentRight
    simpa [alloc.vec.Vec.deref, argsL] using this
  have hne : leftDst ≠ rightDst := by
    intro e
    subst e
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      ssa.ValId.Insts.CoreCmpPartialEqValId.eq] at distinct
  have hrow := (List.getElem?_eq_some_iff.mp blockAt).1
  subst writeback
  exact .intro row.val first.val block result.val leftDst rightDst lL rL lR rR leftExit
    blockAt (by omega) (by rw [hl]; exact aL) (by rw [hr']; exact aR) notL notR hne hlen hget
    (fun b hb => by simp [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm hb)])
    ⟨{ block with instrs := { slice := result } }, by simp [alloc.vec.Vec.set_val_eq, hrow], rfl, rfl,
      rfl, rfl⟩
    (by simp [alloc.vec.Vec.set_val_eq]) rfl

end BeamcProofs.Opt.Preserve
