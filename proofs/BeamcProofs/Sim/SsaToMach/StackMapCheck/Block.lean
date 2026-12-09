/-
The per-block backward replay (`check_block_live`): from the successors' certificate
entries and the terminator operands down to the block entry, one `InstrStep` per instruction,
then the closure count against the block's own certificate entry.
-/
import BeamcProofs.Sim.SsaToMach.StackMapCheck.Instr

namespace BeamcProofs.Sim.SsaToMach.StackMapCheck

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Ssa (bind_eq_ok vidx_ok sidx_ok add1_ok)
open BeamcProofs.Opt.Escape (loop_success)

/-- Every stamp is at most `t`: a fresh tag `t + 1` starts from the empty set. -/
def Fresh (f : ssa.SsaFunction) (st : LC) (t : Nat) : Prop :=
  st.mark.val.length = f.val_types.val.length ∧
  ∀ j (h : j < st.mark.val.length), st.mark.val[j].val ≤ t

theorem Inv.fresh {f : ssa.SsaFunction} {st : LC} (inv : Inv f st) : Fresh f st st.tag.val :=
  ⟨inv.len, inv.marks⟩

theorem fresh_start {f : ssa.SsaFunction} {st : LC} {t : Nat} {tag : U32}
    (fresh : Fresh f st t) (next : tag.val = t + 1) :
    Inv f { st with tag := tag, n_live := 0#usize, n_gc := 0#usize } ∧
    members { st with tag := tag, n_live := 0#usize, n_gc := 0#usize } = ∅ := by
  have empty : members { st with tag := tag, n_live := 0#usize, n_gc := 0#usize } = ∅ := by
    ext u
    simp only [Finset.notMem_empty, iff_false]
    intro h
    have m := mem_members.1 h
    unfold Mem at m
    simp only at m
    obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.1 m
    have := fresh.2 u inside
    rw [eq] at this
    omega
  refine ⟨⟨fresh.1, by simp only; omega, by simp [empty], by simp [empty], ?_⟩, empty⟩
  intro j h
  have := fresh.2 j h
  simp only at this ⊢
  omega

/-- Facts of an accepted backward walk over instructions `[k, n)` of block `b`: `R j` is the set
before instruction `j` (`R n` after the terminator's contribution). -/
def StepsFrom (f : ssa.SsaFunction) (lv : lower_rt.Liveness) (sps : Slice lower_rt.Safepoint)
    (b : Usize) (first : Slice Usize) (R : Nat → Finset Nat) (k n : Nat) : Prop :=
  ∀ j, k ≤ j → j < n → ∃ jj : Usize, jj.val = j ∧ ∃ st st' : LC,
    members st = R (j + 1) ∧ members st' = R j ∧ Nonempty (InstrStep f lv sps b jj first st st')

theorem block_loop_spec {f : ssa.SsaFunction} {lv : lower_rt.Liveness}
    {sps : Slice lower_rt.Safepoint} {b : Usize} {first : Slice Usize}
    {st st' : LC} {sc sc' : lower_rt.stackmap_check.Scratch} {n : Usize}
    (inv : Inv f st)
    (run : lower_rt.stackmap_check.check_block_live_loop f.id f.mod_atom f.fun_atom f.arity
      f.conv f.param_types f.ret_types f.blocks f.val_types lv sps b first st sc true n =
      ok (st', sc', true)) :
    Inv f st' ∧ st'.tag = st.tag ∧
      ∃ R : Nat → Finset Nat, R n.val = members st ∧ R 0 = members st' ∧
        StepsFrom f lv sps b first R 0 n.val := by
  unfold lower_rt.stackmap_check.check_block_live_loop at run
  refine loop_success _
    (fun (p : LC × lower_rt.stackmap_check.Scratch × Bool × Usize) =>
      p.2.2.2.val ≤ n.val ∧
      (p.2.2.1 = true → Inv f p.1 ∧ p.1.tag = st.tag ∧ ∃ R : Nat → Finset Nat, R n.val = members st ∧
        R p.2.2.2.val = members p.1 ∧ StepsFrom f lv sps b first R p.2.2.2.val n.val))
    (fun (r : LC × lower_rt.stackmap_check.Scratch × Bool) => r.2.2 = true →
      Inv f r.1 ∧ r.1.tag = st.tag ∧ ∃ R : Nat → Finset Nat, R n.val = members st ∧
        R 0 = members r.1 ∧ StepsFrom f lv sps b first R 0 n.val)
    ?_ ?_ _ _ ⟨le_refl _, fun _ => ⟨inv, rfl, fun _ => members st, rfl, rfl,
      fun j lo hi => by dsimp only at lo hi; omega⟩⟩ run rfl
  · rintro ⟨cur, csc, flag, k⟩ ⟨nxt, nsc, flag', k'⟩ ⟨bound, facts⟩ step
    dsimp only at bound facts ⊢
    simp only [lower_rt.stackmap_check.check_block_live_loop.body] at step
    split at step
    · rename_i flagT
      split at step
      · rename_i pos
        obtain ⟨k1, sub, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨ok2, st1, sc1⟩, instr, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := ControlFlow.cont.inj (Result.ok_injective step)
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl, rfl⟩ := e
        have kVal := usub_ok sub
        have one : (1#usize).val = 1 := rfl
        have posV : 0 < k.val := by scalar_tac
        cases ok2 with
        | false => exact ⟨by omega, fun h => absurd h (by simp)⟩
        | true =>
          have instrRun : lower_rt.stackmap_check.check_instr f lv sps b k1 first cur csc =
              ok (true, st1, sc1) := instr
          obtain ⟨curInv, curTag, R, top, here, steps⟩ := facts flagT
          obtain ⟨istep⟩ := check_instr_spec curInv instrRun
          refine ⟨by omega, fun _ => ⟨istep.inv', istep.tag'.trans curTag, ?_⟩⟩
          refine ⟨fun j => if j = k1.val then members st1 else R j, ?_, by simp, ?_⟩
          · simp only [show n.val ≠ k1.val by omega, ↓reduceIte]; exact top
          · intro j lo hi
            by_cases same : j = k1.val
            · subst same
              refine ⟨k1, rfl, cur, st1, ?_, by simp, ⟨istep⟩⟩
              simp only [show k1.val + 1 ≠ k1.val by omega, ↓reduceIte]
              rw [show k1.val + 1 = k.val by omega]; exact here.symm
            · obtain ⟨jj, hjj, a, c, ha, hc, hs⟩ := steps j (by omega) hi
              refine ⟨jj, hjj, a, c, ?_, ?_, hs⟩
              · simp only [show j + 1 ≠ k1.val by omega, ↓reduceIte]; exact ha
              · simp only [same, ↓reduceIte]; exact hc
      · simp at step
    · simp at step
  · rintro ⟨cur, csc, flag, k⟩ ⟨r1, r2, r3⟩ ⟨bound, facts⟩ step
    dsimp only at bound facts ⊢
    simp only [lower_rt.stackmap_check.check_block_live_loop.body] at step
    split at step
    · rename_i flagT
      split at step
      · exfalso
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        simp at step
      · rename_i zero
        cases Result.ok_injective step
        intro _
        have kZero : k.val = 0 := by scalar_tac
        obtain ⟨curInv, curTag, R, top, here, steps⟩ := facts flagT
        exact ⟨curInv, curTag, R, top, kZero ▸ here, kZero ▸ steps⟩
    · cases Result.ok_injective step
      rename_i flagF
      intro h
      exact absurd h flagF

theorem insert_succ_live_spec {f : ssa.SsaFunction} {lv : lower_rt.Liveness}
    {succs : Slice ssa.BlockId} {st st' : LC} (inv : Inv f st)
    (run : lower_rt.stackmap_check.insert_succ_live st f lv succs = ok st') :
    Inv f st' ∧ st'.tag = st.tag ∧ members st ⊆ members st' ∧
      ∀ s ∈ succs.val, ∃ sl, lower_rt.Liveness.live_in lv (UScalar.cast .Usize s) = ok sl ∧
        ids sl.val ⊆ members st' := by
  unfold lower_rt.stackmap_check.insert_succ_live lower_rt.stackmap_check.insert_succ_live_loop at run
  refine loop_success _
    (fun (p : LC × Usize) => p.2.val ≤ succs.val.length ∧ Inv f p.1 ∧ p.1.tag = st.tag ∧
      members st ⊆ members p.1 ∧ ∀ j (h : j < p.2.val) (hs : j < succs.val.length),
        ∃ sl, lower_rt.Liveness.live_in lv (UScalar.cast .Usize succs.val[j]) = ok sl ∧
          ids sl.val ⊆ members p.1)
    (fun r => Inv f r ∧ r.tag = st.tag ∧ members st ⊆ members r ∧
      ∀ s ∈ succs.val, ∃ sl, lower_rt.Liveness.live_in lv (UScalar.cast .Usize s) = ok sl ∧
        ids sl.val ⊆ members r)
    ?_ ?_ _ _ ⟨Nat.zero_le _, inv, rfl, subset_refl _, fun j h => by simp at h⟩ run
  · rintro ⟨cur, i⟩ ⟨nxt, i'⟩ ⟨bound, curInv, curTag, grows, done⟩ step
    dsimp only at bound curInv curTag grows done ⊢
    simp only [lower_rt.stackmap_check.insert_succ_live_loop.body] at step
    split at step
    · rename_i inside
      replace inside : i.val < succs.val.length := by scalar_tac
      obtain ⟨s, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨insideS, rfl⟩ := sidx_ok _ _ _ read
      simp only [lift, bind_ok] at step
      obtain ⟨sl, live, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨st1, ins, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i2, add, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := ControlFlow.cont.inj (Result.ok_injective step)
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨inv1, tag1, mem1⟩ := insert_all_spec curInv ins
      have iVal := add1_ok _ _ add
      refine ⟨by omega, inv1, tag1.trans curTag, ?_, ?_⟩
      · rw [mem1]; exact grows.trans Finset.subset_union_left
      · intro j h hs
        by_cases old : j < i.val
        · obtain ⟨sl', l', sub'⟩ := done j old hs
          exact ⟨sl', l', by rw [mem1]; exact sub'.trans Finset.subset_union_left⟩
        · have : j = i.val := by omega
          subst this
          exact ⟨sl, live, by rw [mem1]; exact Finset.subset_union_right⟩
    · simp at step
  · rintro ⟨cur, i⟩ r ⟨bound, curInv, curTag, grows, done⟩ step
    dsimp only at bound curInv curTag grows done ⊢
    simp only [lower_rt.stackmap_check.insert_succ_live_loop.body] at step
    split at step
    · exfalso
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      simp only [lift, bind_ok] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      simp at step
    · rename_i outside
      cases Result.ok_injective step
      replace outside : ¬ i.val < succs.val.length := by scalar_tac
      refine ⟨curInv, curTag, grows, fun s mem => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
      exact done j (by omega) hj

/-- What an accepted `check_block_live` on block `b` establishes. -/
structure BlockReplay (f : ssa.SsaFunction) (lv : lower_rt.Liveness)
    (sps : Slice lower_rt.Safepoint) (b : Usize) (first : Slice Usize) where
  blk : ssa.SsaBlock
  atBlock : f.blocks.val[b.val]? = some blk
  R : Nat → Finset Nat
  steps : StepsFrom f lv sps b first R 0 blk.instrs.val.length
  succs : alloc.vec.Vec ssa.BlockId
  succsRun : lower_rt.term_succs blk.term (alloc.vec.Vec.new ssa.BlockId) = ok succs
  succLive : ∀ s ∈ succs.val, ∃ sl, lower_rt.Liveness.live_in lv (UScalar.cast .Usize s) = ok sl ∧
    ids sl.val ⊆ R blk.instrs.val.length
  tuses : alloc.vec.Vec ssa.ValId
  tusesRun : lower_rt.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok tuses
  termLive : ids tuses.val ⊆ R blk.instrs.val.length
  cert : Slice ssa.ValId
  certRun : lower_rt.Liveness.live_in lv b = ok cert
  closed : (cert.val.map (·.val)).Nodup → R 0 \ ids blk.params.val ⊆ ids cert.val

theorem check_block_live_spec {f : ssa.SsaFunction} {lv : lower_rt.Liveness}
    {sps : Slice lower_rt.Safepoint} {b : Usize} {first : Slice Usize}
    {st st' : LC} {sc sc' : lower_rt.stackmap_check.Scratch}
    (fresh : Fresh f st b.val) (small : b.val + 1 < 2 ^ 32)
    (run : lower_rt.stackmap_check.check_block_live f lv sps b first st sc = ok (true, st', sc')) :
    Inv f st' ∧ st'.tag.val = b.val + 1 ∧ Nonempty (BlockReplay f lv sps b first) := by
  unfold lower_rt.stackmap_check.check_block_live at run
  obtain ⟨blk, readBlk, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨insideB, rfl⟩ := vidx_ok _ _ _ readBlk
  simp only [lift, bind_ok] at run
  obtain ⟨tag, tagAdd, run⟩ := (bind_eq_ok _ _ _).mp run
  have tagVal : tag.val = b.val + 1 := by
    have := UScalar.add_equiv (UScalar.cast .U32 b) 1#u32
    rw [tagAdd] at this
    simp at this
    have c : (UScalar.cast .U32 b).val = b.val := by
      simp only [UScalar.cast_val_eq, UScalarTy.numBits]
      apply Nat.mod_eq_of_lt
      omega
    omega
  obtain ⟨v0, resize0, run⟩ := (bind_eq_ok _ _ _).mp run
  cases resize_blocks_zero resize0
  obtain ⟨succs, succsRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inRange, _, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  swap
  · cases Result.ok_injective run
  obtain ⟨start, startInv⟩ := fresh_start (tag := tag) fresh tagVal
  obtain ⟨st1, succRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inv1, tag1, _, succLive⟩ := insert_succ_live_spec start succRun
  obtain ⟨v2, resize2, run⟩ := (bind_eq_ok _ _ _).mp run
  cases resize_vals_zero resize2
  obtain ⟨tuses, tusesRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inRange2, _, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  swap
  · cases Result.ok_injective run
  obtain ⟨st2, insTerm, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inv2, tag2, mem2⟩ := insert_all_spec inv1 insTerm
  obtain ⟨⟨st3, sc1, ok1⟩, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
  change (if ok1 = true then _ else ok (false, st3, sc1)) = ok (true, st', sc') at run
  split at run
  swap
  · cases Result.ok_injective run
  rename_i ok1T
  subst ok1T
  obtain ⟨inv3, tag3, R, top, bottom, steps⟩ := block_loop_spec inv2 loopRun
  obtain ⟨inRange3, _, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  swap
  · cases Result.ok_injective run
  obtain ⟨st4, removed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inv4, tag4, mem4⟩ := remove_all_spec inv3 removed
  obtain ⟨cert, certRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨c, countRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have e := Result.ok_injective run
  simp only [Prod.mk.injEq, decide_eq_true_eq] at e
  obtain ⟨same, rfl, rfl⟩ := e
  have count := count_members_spec countRun
  have tagStart : ({ st with tag := tag, n_live := 0#usize, n_gc := 0#usize } : LC).tag = tag := rfl
  refine ⟨inv4, by rw [tag4, tag3, tag2, tag1, tagStart, tagVal], ⟨{
    blk := _, atBlock := List.getElem?_eq_getElem insideB, R := R,
    steps := by simpa using steps,
    succs := succs, succsRun := succsRun,
    succLive := fun s mem => by
      obtain ⟨sl, l, sub⟩ := succLive s (by simpa using mem)
      refine ⟨sl, l, ?_⟩
      rw [show (alloc.vec.Vec.len f.blocks.val[b.val].instrs).val =
        f.blocks.val[b.val].instrs.val.length by simp] at top
      rw [top, mem2]
      exact sub.trans Finset.subset_union_left,
    tuses := tuses, tusesRun := tusesRun,
    termLive := by
      rw [show (alloc.vec.Vec.len f.blocks.val[b.val].instrs).val =
        f.blocks.val[b.val].instrs.val.length by simp] at top
      rw [top, mem2]
      simpa using (Finset.subset_union_right (s₁ := members st1)),
    cert := cert, certRun := certRun,
    closed := fun nodup => by
      have sub := members_sub_of_count nodup (by rw [← count, same, inv4.live])
      rw [mem4, ← bottom] at sub
      simpa using sub }⟩⟩

end BeamcProofs.Sim.SsaToMach.StackMapCheck
