/-
Liveness of extracted SSA functions and its soundness against the checker's replay.

`LiveAt f b k v`: value `v` is read on some path that starts before position `k` of block `b`
(`k = n` is the terminator) without passing a definition of `v`. It is the least solution of
the backward use/def transfer, stated with the extracted `instr_uses` / `instr_defs` /
`instr_side_exit` / `term_uses` / `term_succs` and block parameters.

Accepted certificate replays contain it: every value live before position `k` is in the
replay set `R k`, and every value live into a block (minus its parameters) is in the block's
certificate entry. Hence every GC-traced value live across an instruction is a root of each of
the instruction's safepoint entries.

The `side` rule does not remove the instruction's definitions: an instruction that leaves
through its side exit has written none of its results (`FullSsaShape.extWrites`), so a value it
would define stays live on that edge if the target needs it.
-/
import BeamcProofs.Sim.SsaToMach.StackMapCheck.Top

namespace BeamcProofs.Sim.SsaToMach.StackMapCheck

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Ssa (bind_eq_ok vidx_ok sidx_ok add1_ok)

abbrev newVals := alloc.vec.Vec.new ssa.ValId
abbrev newBlocks := alloc.vec.Vec.new ssa.BlockId

inductive LiveAt (f : ssa.SsaFunction) : Nat → Nat → Nat → Prop where
  | use {b k blk ins uses v} : f.blocks.val[b]? = some blk → blk.instrs.val[k]? = some ins →
      lower_rt.instr_uses ins newVals = ok uses → v ∈ ids uses.val → LiveAt f b k v
  | term {b blk tuses v} : f.blocks.val[b]? = some blk →
      lower_rt.term_uses blk.term newVals = ok tuses → v ∈ ids tuses.val →
      LiveAt f b blk.instrs.val.length v
  | fall {b k blk ins defs v} : f.blocks.val[b]? = some blk → blk.instrs.val[k]? = some ins →
      lower_rt.instr_defs ins newVals = ok defs → v ∉ ids defs.val →
      LiveAt f b (k + 1) v → LiveAt f b k v
  | side {b k blk ins t tblk v} : f.blocks.val[b]? = some blk → blk.instrs.val[k]? = some ins →
      lower_rt.instr_side_exit ins = ok (some t) → f.blocks.val[t.val]? = some tblk →
      LiveAt f t.val 0 v → v ∉ ids tblk.params.val → LiveAt f b k v
  | succ {b blk succs s sblk v} : f.blocks.val[b]? = some blk →
      lower_rt.term_succs blk.term newBlocks = ok succs → s ∈ succs.val →
      f.blocks.val[s.val]? = some sblk → LiveAt f s.val 0 v → v ∉ ids sblk.params.val →
      LiveAt f b blk.instrs.val.length v

/-- `v` must survive instruction `k` of block `b`: live after it on the fall-through path
and not one of its results, or live into its side-exit target. -/
def LiveAcross (f : ssa.SsaFunction) (b k v : Nat) : Prop :=
  ∃ blk ins, f.blocks.val[b]? = some blk ∧ blk.instrs.val[k]? = some ins ∧
    ((∃ defs, lower_rt.instr_defs ins newVals = ok defs ∧ v ∉ ids defs.val ∧ LiveAt f b (k + 1) v) ∨
     (∃ t tblk, lower_rt.instr_side_exit ins = ok (some t) ∧ f.blocks.val[t.val]? = some tblk ∧
        LiveAt f t.val 0 v ∧ v ∉ ids tblk.params.val))

/-- A replay per block, each with a duplicate-free certificate entry. -/
structure Replays (f : ssa.SsaFunction) (lv : lower_rt.Liveness) (sps : Slice lower_rt.Safepoint) where
  first : Nat → Slice Usize
  usize : Nat → Usize
  usizeVal : ∀ b, b < f.blocks.val.length → (usize b).val = b
  replay : ∀ b, b < f.blocks.val.length → BlockReplay f lv sps (usize b) (first b)
  nodup : ∀ b (h : b < f.blocks.val.length), ((replay b h).cert.val.map (·.val)).Nodup

private theorem some_inj {α} {a b : α} {x : Option α} (ha : x = some a) (hb : x = some b) : a = b := by
  rw [ha] at hb; exact Option.some.inj hb

theorem live_in_cast {lv : lower_rt.Liveness} {t u : Usize} {s s' : Slice ssa.ValId}
    (same : t.val = u.val) (ht : lower_rt.Liveness.live_in lv t = ok s)
    (hu : lower_rt.Liveness.live_in lv u = ok s') : s = s' := by
  have : t = u := UScalar.val_eq_imp _ _ same
  subst this
  rw [ht] at hu
  exact Result.ok_injective hu

/-- Every live value is in the replay set, and live-in values are in the certificate. -/
theorem live_in_replay {f : ssa.SsaFunction} {lv : lower_rt.Liveness}
    {sps : Slice lower_rt.Safepoint} (rs : Replays f lv sps) {b k v : Nat}
    (live : LiveAt f b k v) :
    ∀ hb : b < f.blocks.val.length, v ∈ (rs.replay b hb).R k := by
  induction live with
  | @use b k blk ins uses v atB atK usesRun inUses =>
    intro hb
    let r := rs.replay b hb
    have blkEq : r.blk = blk := some_inj r.atBlock (by rw [rs.usizeVal b hb]; exact atB)
    have kLt : k < r.blk.instrs.val.length := by
      rw [blkEq]; exact (List.getElem?_eq_some_iff.1 atK).1
    obtain ⟨kk, hkk, st, st', _, mem', ⟨step⟩⟩ := r.steps k (Nat.zero_le _) kLt
    have blkEq' : step.blk = blk := some_inj step.atBlock (by rw [rs.usizeVal b hb]; exact atB)
    have insEq : step.ins = ins := some_inj step.atInstr (by rw [hkk, blkEq']; exact atK)
    have usesEq : step.uses = uses := by
      have h := step.usesRun
      rw [insEq, usesRun] at h
      exact (Result.ok_injective h).symm
    rw [← mem', step.mem', usesEq]
    exact Finset.mem_union_right _ inUses
  | @term b blk tuses v atB tusesRun inUses =>
    intro hb
    let r := rs.replay b hb
    have blkEq : r.blk = blk := some_inj r.atBlock (by rw [rs.usizeVal b hb]; exact atB)
    have tEq : r.tuses = tuses := by
      have h := r.tusesRun
      rw [blkEq, tusesRun] at h
      exact (Result.ok_injective h).symm
    have := r.termLive
    rw [tEq, blkEq] at this
    exact this inUses
  | @fall b k blk ins defs v atB atK defsRun notDef rest ih =>
    intro hb
    let r := rs.replay b hb
    have blkEq : r.blk = blk := some_inj r.atBlock (by rw [rs.usizeVal b hb]; exact atB)
    have kLt : k < r.blk.instrs.val.length := by
      rw [blkEq]; exact (List.getElem?_eq_some_iff.1 atK).1
    obtain ⟨kk, hkk, st, st', mem, mem', ⟨step⟩⟩ := r.steps k (Nat.zero_le _) kLt
    have blkEq' : step.blk = blk := some_inj step.atBlock (by rw [rs.usizeVal b hb]; exact atB)
    have insEq : step.ins = ins := some_inj step.atInstr (by rw [hkk, blkEq']; exact atK)
    have defsEq : step.defs = defs := by
      have h := step.defsRun
      rw [insEq, defsRun] at h
      exact (Result.ok_injective h).symm
    have inNext : v ∈ members st := by rw [mem]; exact ih hb
    rw [← mem', step.mem', step.acrossMem, defsEq]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨inNext, notDef⟩))
  | @side b k blk ins t tblk v atB atK sideRun atT rest notParam ih =>
    intro hb
    have tLt : t.val < f.blocks.val.length := (List.getElem?_eq_some_iff.1 atT).1
    let rt := rs.replay t.val tLt
    have tblkEq : rt.blk = tblk := some_inj rt.atBlock (by rw [rs.usizeVal _ tLt]; exact atT)
    have inCert : v ∈ ids rt.cert.val := by
      apply rt.closed (rs.nodup t.val tLt)
      rw [tblkEq]
      exact Finset.mem_sdiff.2 ⟨ih tLt, notParam⟩
    let r := rs.replay b hb
    have blkEq : r.blk = blk := some_inj r.atBlock (by rw [rs.usizeVal b hb]; exact atB)
    have kLt : k < r.blk.instrs.val.length := by
      rw [blkEq]; exact (List.getElem?_eq_some_iff.1 atK).1
    obtain ⟨kk, hkk, st, st', mem, mem', ⟨step⟩⟩ := r.steps k (Nat.zero_le _) kLt
    have blkEq' : step.blk = blk := some_inj step.atBlock (by rw [rs.usizeVal b hb]; exact atB)
    have insEq : step.ins = ins := some_inj step.atInstr (by rw [hkk, blkEq']; exact atK)
    have inSide : v ∈ step.side := by
      rcases step.sideLive with ⟨none, _⟩ | ⟨t', sl, sideRun', _, liveRun, sideEq⟩
      · rw [insEq, sideRun] at none; cases Result.ok_injective none
      · rw [insEq, sideRun] at sideRun'
        have tEq : t = t' := Option.some.inj (Result.ok_injective sideRun')
        subst tEq
        have slEq : sl = rt.cert := live_in_cast (by
          rw [BeamcProofs.Ssa.cast_usize, rs.usizeVal _ tLt]) liveRun rt.certRun
        rw [sideEq, slEq]
        exact inCert
    rw [← mem', step.mem', step.acrossMem]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ inSide)
  | @succ b blk succs s sblk v atB succsRun inSuccs atS rest notParam ih =>
    intro hb
    have sLt : s.val < f.blocks.val.length := (List.getElem?_eq_some_iff.1 atS).1
    let rt := rs.replay s.val sLt
    have sblkEq : rt.blk = sblk := some_inj rt.atBlock (by rw [rs.usizeVal _ sLt]; exact atS)
    have inCert : v ∈ ids rt.cert.val := by
      apply rt.closed (rs.nodup s.val sLt)
      rw [sblkEq]
      exact Finset.mem_sdiff.2 ⟨ih sLt, notParam⟩
    let r := rs.replay b hb
    have blkEq : r.blk = blk := some_inj r.atBlock (by rw [rs.usizeVal b hb]; exact atB)
    have succsEq : r.succs = succs := by
      have h := r.succsRun
      rw [blkEq, succsRun] at h
      exact (Result.ok_injective h).symm
    obtain ⟨sl, liveRun, sub⟩ := r.succLive s (by rw [succsEq]; exact inSuccs)
    have slEq : sl = rt.cert := live_in_cast (by
      rw [BeamcProofs.Ssa.cast_usize, rs.usizeVal _ sLt]) liveRun rt.certRun
    rw [slEq, blkEq] at sub
    exact sub inCert

/-- Every GC-traced value live across instruction `k` of block `b` is a root, with the kind
of its type, of every safepoint entry the replay checked for that instruction. -/
theorem across_roots {f : ssa.SsaFunction} {lv : lower_rt.Liveness}
    {sps : Slice lower_rt.Safepoint} (rs : Replays f lv sps) {b k v : Nat}
    (hb : b < f.blocks.val.length) (across : LiveAcross f b k v) (gc : GcVal f v) :
    ∃ lo hi : Usize, (rs.first b).val[k]? = some lo ∧ (rs.first b).val[k + 1]? = some hi ∧
      ∀ j (hj : j < sps.val.length), lo.val ≤ j → j < hi.val →
        ∃ r ∈ sps.val[j].roots.val, r.1.val = v ∧
          ∃ h : v < f.val_types.val.length, kindOf f.val_types.val[v] = some r.2 := by
  obtain ⟨blk, ins, atB, atK, live⟩ := across
  let r := rs.replay b hb
  have blkEq : r.blk = blk := some_inj r.atBlock (by rw [rs.usizeVal b hb]; exact atB)
  have kLt : k < r.blk.instrs.val.length := by
    rw [blkEq]; exact (List.getElem?_eq_some_iff.1 atK).1
  obtain ⟨kk, hkk, st, st', mem, mem', ⟨step⟩⟩ := r.steps k (Nat.zero_le _) kLt
  have blkEq' : step.blk = blk := some_inj step.atBlock (by rw [rs.usizeVal b hb]; exact atB)
  have insEq : step.ins = ins := some_inj step.atInstr (by rw [hkk, blkEq']; exact atK)
  have inAcross : v ∈ members step.across := by
    rw [step.acrossMem]
    rcases live with ⟨defs, defsRun, notDef, next⟩ | ⟨t, tblk, sideRun, atT, liveT, notParam⟩
    · have defsEq : step.defs = defs := by
        have h := step.defsRun
        rw [insEq, defsRun] at h
        exact (Result.ok_injective h).symm
      have inNext : v ∈ members st := by
        rw [mem]
        have := live_in_replay rs next hb
        exact this
      rw [defsEq]
      exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨inNext, notDef⟩)
    · have tLt : t.val < f.blocks.val.length := (List.getElem?_eq_some_iff.1 atT).1
      let rt := rs.replay t.val tLt
      have tblkEq : rt.blk = tblk := some_inj rt.atBlock (by rw [rs.usizeVal _ tLt]; exact atT)
      have inCert : v ∈ ids rt.cert.val := by
        apply rt.closed (rs.nodup t.val tLt)
        rw [tblkEq]
        exact Finset.mem_sdiff.2 ⟨live_in_replay rs liveT tLt, notParam⟩
      rcases step.sideLive with ⟨none, _⟩ | ⟨t', sl, sideRun', _, liveRun, sideEq⟩
      · rw [insEq, sideRun] at none; cases Result.ok_injective none
      · rw [insEq, sideRun] at sideRun'
        have tEq : t = t' := Option.some.inj (Result.ok_injective sideRun')
        subst tEq
        have slEq : sl = rt.cert := live_in_cast (by
          rw [BeamcProofs.Ssa.cast_usize, rs.usizeVal _ tLt]) liveRun rt.certRun
        rw [sideEq, slEq]
        exact Finset.mem_union_right _ inCert
  refine ⟨step.lo, step.hi, by rw [← hkk]; exact step.atLo, by rw [← hkk]; exact step.atHi, ?_⟩
  intro j hj lo hi
  exact (step.entries j hj lo hi).cover step.acrossInv (mem_members.1 inAcross) gc

end BeamcProofs.Sim.SsaToMach.StackMapCheck
