/-
Soundness of `lower_rt::verify_lower_rt` on the extracted model.

If the checker accepts `(f, lv, webs, safepoints)`, then
* the safepoint table is tiled by the blocks in order (`pos 0 = 0`, `pos nb = len`), and inside
  block `b` instruction `k` owns `[first[k], first[k+1])` — exactly
  `instr_safepoint_count_w f consts webs ins` entries naming `(b, k)` — and the terminator owns
  `term_safepoint_count` entries naming `(b, n)` with no roots (`BlockCover`);
* every GC-traced value live across instruction `k` (`LiveAcross`, the least solution of the
  backward use/def transfer of the extracted `instr_uses` / `instr_defs` / `instr_side_exit` /
  `term_uses` / `term_succs`) is a root, with the kind of its type, of every one of those entries;
* conversely every root of those entries is defined on every path from the entry block that
  reaches instruction `k` (`¬ Undef`, `Defined.lean`).

No hypothesis on `lv` (the producer's liveness): it is an untrusted certificate.
-/
import BeamcProofs.Sim.SsaToMach.StackMapCheck.Defined

namespace BeamcProofs.Sim.SsaToMach.StackMapCheck

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Ssa (bind_eq_ok vidx_ok sidx_ok add1_ok)
open BeamcProofs.Opt.Escape (loop_success)

/-- The conclusion of the checker's soundness theorem. -/
def StackMapSound (f : ssa.SsaFunction) (webs : lower_rt.BsWebs) (sps : Slice lower_rt.Safepoint) : Prop :=
  f.blocks.val.length < 2 ^ 32 - 1 ∧
  ∃ consts : alloc.vec.Vec (Option U64), lower_rt.const_table f = ok consts ∧
  ∃ pos : Nat → Nat, pos 0 = 0 ∧ pos f.blocks.val.length = sps.val.length ∧
  ∀ b (hb : b < f.blocks.val.length), ∃ first : Slice Usize,
    Nonempty (BlockCover f consts.deref webs sps.val b (pos b) (pos (b + 1)) first.val) ∧
    (∀ k v, LiveAcross f b k v → GcVal f v →
      ∃ lo hi : Usize, first.val[k]? = some lo ∧ first.val[k + 1]? = some hi ∧
        ∀ j (hj : j < sps.val.length), lo.val ≤ j → j < hi.val →
          ∃ r ∈ sps.val[j].roots.val, r.1.val = v ∧
            ∃ h : v < f.val_types.val.length, kindOf f.val_types.val[v] = some r.2) ∧
    ∀ k blk, f.blocks.val[b]? = some blk → k < blk.instrs.val.length →
      ∃ lo hi : Usize, first.val[k]? = some lo ∧ first.val[k + 1]? = some hi ∧
        ∀ j (hj : j < sps.val.length), lo.val ≤ j → j < hi.val →
          ∀ r ∈ sps.val[j].roots.val, ¬ Undef f r.1.val b k

private theorem sound_of_tiled {f : ssa.SsaFunction} {lv : lower_rt.Liveness}
    {webs : lower_rt.BsWebs} {sps : Slice lower_rt.Safepoint} {consts : alloc.vec.Vec (Option U64)}
    {nb nv : Usize} {pos : Nat → Nat}
    (nbEq : nb.val = f.blocks.val.length)
    (shape : lower_rt.stackmap_check.cert_shape_ok lv nb nv = ok true)
    (tiled : Tiled f consts.deref webs lv sps nb.val pos)
    (entry0 : ∀ (u : Usize) (s : Slice ssa.ValId), u.val = 0 → lower_rt.Liveness.live_in lv u = ok s →
      s.val = []) :
    ∀ b (hb : b < f.blocks.val.length), ∃ first : Slice Usize,
      Nonempty (BlockCover f consts.deref webs sps.val b (pos b) (pos (b + 1)) first.val) ∧
      (∀ k v, LiveAcross f b k v → GcVal f v →
        ∃ lo hi : Usize, first.val[k]? = some lo ∧ first.val[k + 1]? = some hi ∧
          ∀ j (hj : j < sps.val.length), lo.val ≤ j → j < hi.val →
            ∃ r ∈ sps.val[j].roots.val, r.1.val = v ∧
              ∃ h : v < f.val_types.val.length, kindOf f.val_types.val[v] = some r.2) ∧
      ∀ k blk, f.blocks.val[b]? = some blk → k < blk.instrs.val.length →
        ∃ lo hi : Usize, first.val[k]? = some lo ∧ first.val[k + 1]? = some hi ∧
          ∀ j (hj : j < sps.val.length), lo.val ≤ j → j < hi.val →
            ∀ r ∈ sps.val[j].roots.val, ¬ Undef f r.1.val b k := by
  classical
  obtain ⟨_, tiles⟩ := tiled
  have pick : ∀ b, b < f.blocks.val.length → ∃ bu : Usize, ∃ first : Slice Usize, bu.val = b ∧
      Nonempty (BlockCover f consts.deref webs sps.val b (pos b) (pos (b + 1)) first.val) ∧
      Nonempty (BlockReplay f lv sps bu first) := by
    intro b hb
    obtain ⟨bu, hbu, first, cov, rep⟩ := tiles b (by omega)
    exact ⟨bu, first, hbu, by subst hbu; exact cov, rep⟩
  let usize : Nat → Usize := fun b =>
    if hb : b < f.blocks.val.length then Classical.choose (pick b hb) else 0#usize
  let first : Nat → Slice Usize := fun b =>
    if hb : b < f.blocks.val.length then Classical.choose (Classical.choose_spec (pick b hb))
    else (alloc.vec.Vec.new Usize).deref
  have usizeEq : ∀ b (hb : b < f.blocks.val.length), usize b = Classical.choose (pick b hb) :=
    fun b hb => dif_pos hb
  have firstEq : ∀ b (hb : b < f.blocks.val.length),
      first b = Classical.choose (Classical.choose_spec (pick b hb)) := fun b hb => dif_pos hb
  have spec : ∀ b (hb : b < f.blocks.val.length), (usize b).val = b ∧
      Nonempty (BlockCover f consts.deref webs sps.val b (pos b) (pos (b + 1)) (first b).val) ∧
      Nonempty (BlockReplay f lv sps (usize b) (first b)) := by
    intro b hb
    rw [usizeEq b hb, firstEq b hb]
    exact Classical.choose_spec (Classical.choose_spec (pick b hb))
  let rs : Replays f lv sps := {
    first := first, usize := usize,
    usizeVal := fun b hb => (spec b hb).1,
    replay := fun b hb => Classical.choice (spec b hb).2.2,
    nodup := fun b hb => cert_nodup shape (by rw [(spec b hb).1]; omega)
      (Classical.choice (spec b hb).2.2).certRun }
  have entryEmpty : ∀ h : 0 < f.blocks.val.length, (rs.replay 0 h).cert.val = [] :=
    fun h => entry0 _ _ (rs.usizeVal 0 h) (rs.replay 0 h).certRun
  intro b hb
  refine ⟨first b, (spec b hb).2.1, fun k v across gc => across_roots rs hb across gc,
    fun k blk atB kLt => ?_⟩
  have blkEq : (rs.replay b hb).blk = blk := by
    have h := (rs.replay b hb).atBlock
    rw [rs.usizeVal b hb, atB] at h
    exact (Option.some.inj h).symm
  exact roots_defined rs entryEmpty hb (by rw [blkEq]; exact kLt)

theorem verify_lower_rt_sound {f : ssa.SsaFunction} {lv : lower_rt.Liveness}
    {webs : lower_rt.BsWebs} {sps : Slice lower_rt.Safepoint}
    (run : lower_rt.stackmap_check.verify_lower_rt f lv webs sps = ok (.Ok ())) :
    StackMapSound f webs sps := by
  unfold lower_rt.stackmap_check.verify_lower_rt at run
  simp only [lift, bind_ok] at run
  split at run
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
  rename_i notBig
  have small : f.blocks.val.length < 2 ^ 32 - 1 := by
    have : ¬ (alloc.vec.Vec.len f.blocks ≥ UScalar.cast .Usize core.num.U32.MAX) := notBig
    have c : (UScalar.cast .Usize core.num.U32.MAX).val = 2 ^ 32 - 1 := by
      rw [BeamcProofs.Ssa.cast_usize]; rfl
    scalar_tac
  obtain ⟨shapeOk, shape, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  swap
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
  rename_i shapeT
  subst shapeT
  split at run
  · -- At least one block: the entry check, then the block walk.
    obtain ⟨s1, read1, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run
    · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
    rename_i s1Zero
    have entry0 : ∀ (u : Usize) (s : Slice ssa.ValId), u.val = 0 →
        lower_rt.Liveness.live_in lv u = ok s → s.val = [] := by
      intro u s u0 liveRun
      obtain ⟨b1, b1Val, h0, h1, eq⟩ := live_in_spec liveRun
      obtain ⟨_, s1Eq⟩ := vidx_ok _ _ _ read1
      have b1One : b1.val = 1 := by omega
      have startOne : lv.start.val[b1.val].val = 0 := by
        have hs : s1.val = 0 := by simpa using s1Zero
        rw [s1Eq] at hs
        simp only [b1One]
        simpa using hs
      rw [eq, startOne]
      simp [List.slice]
    obtain ⟨consts, constsRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨mark, markRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨cursor, ok1⟩, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
    change (if ok1 = true then _ else _) = ok (core.result.Result.Ok ()) at run
    split at run
    swap
    · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
    rename_i ok1T
    subst ok1T
    split at run
    · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
    rename_i sameLen
    have cursorLen : cursor.val = sps.val.length := by simpa using sameLen
    have nbEq : (alloc.vec.Vec.len f.blocks).val = f.blocks.val.length := by simp
    obtain ⟨pos, tiled, posN⟩ := blocks_loop_spec nbEq (by omega) (fresh_zero markRun) loopRun
    refine ⟨small, consts, constsRun, pos, tiled.1, by rw [← nbEq, posN, cursorLen], ?_⟩
    exact sound_of_tiled nbEq shape tiled entry0
  · -- No blocks: the table must be empty.
    rename_i noBlocks
    have nb0 : f.blocks.val.length = 0 := by
      have : ¬ (alloc.vec.Vec.len f.blocks > 0#usize) := noBlocks
      scalar_tac
    obtain ⟨consts, constsRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨mark, markRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨cursor, ok1⟩, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have cursor0 : cursor.val = 0 := by
      unfold lower_rt.stackmap_check.verify_lower_rt_loop1 at loopRun
      rw [loop.eq_1] at loopRun
      unfold lower_rt.stackmap_check.verify_lower_rt_loop1.body at loopRun
      simp only [↓reduceIte] at loopRun
      split at loopRun
      · rename_i lt
        exfalso
        have : (0#usize).val < (alloc.vec.Vec.len f.blocks).val := by scalar_tac
        simp [nb0] at this
      · simp only [bind_ok] at loopRun
        have e := Result.ok_injective loopRun
        simp only [Prod.mk.injEq] at e
        rw [← e.1]; rfl
    change (if ok1 = true then _ else _) = ok (core.result.Result.Ok ()) at run
    split at run
    swap
    · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
    split at run
    · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
    rename_i sameLen
    have cursorLen : cursor.val = sps.val.length := by simpa using sameLen
    refine ⟨by omega, consts, constsRun, fun _ => 0, rfl, by rw [← cursorLen, cursor0], fun b hb => ?_⟩
    omega

end BeamcProofs.Sim.SsaToMach.StackMapCheck
