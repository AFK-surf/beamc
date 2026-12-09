/-
Roots are defined: the converse direction of `across_roots`.

`Undef f v b k`: some path from the start of the entry block (block 0) reaches position `k`
of block `b` (`k = n` is the terminator) without defining `v`. A value is defined by an
instruction's results (`instr_defs`, fall-through only: a side exit does not count them) or by
the parameters of the block the path enters (block 0's parameters are the function's).

If the certificate of the entry block is empty and every block's replay is accepted, no value of
a replay set `R k` is `Undef` at `k`. The safepoint entries of instruction `k` hold exactly the
GC part of the across-set, which is contained in `R k`, so every root of those entries is defined
on every path that reaches the instruction.
-/
import BeamcProofs.Sim.SsaToMach.StackMapCheck.Cert

namespace BeamcProofs.Sim.SsaToMach.StackMapCheck

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt

inductive Undef (f : ssa.SsaFunction) (v : Nat) : Nat → Nat → Prop where
  | entry {blk} : f.blocks.val[0]? = some blk → v ∉ ids blk.params.val → Undef f v 0 0
  | fall {b k blk ins defs} : Undef f v b k → f.blocks.val[b]? = some blk →
      blk.instrs.val[k]? = some ins → lower_rt.instr_defs ins newVals = ok defs →
      v ∉ ids defs.val → Undef f v b (k + 1)
  | side {b k blk ins t tblk} : Undef f v b k → f.blocks.val[b]? = some blk →
      blk.instrs.val[k]? = some ins → lower_rt.instr_side_exit ins = ok (some t) →
      f.blocks.val[t.val]? = some tblk → v ∉ ids tblk.params.val → Undef f v t.val 0
  | succ {b blk succs s sblk} : Undef f v b blk.instrs.val.length → f.blocks.val[b]? = some blk →
      lower_rt.term_succs blk.term newBlocks = ok succs → s ∈ succs.val →
      f.blocks.val[s.val]? = some sblk → v ∉ ids sblk.params.val → Undef f v s.val 0

private theorem some_inj' {α} {a b : α} {x : Option α} (ha : x = some a) (hb : x = some b) :
    a = b := by
  rw [ha] at hb; exact Option.some.inj hb

/-- A value entering block `t` (not one of its parameters) that is in `R 0` of `t` is in the
certificate of `t`. -/
private theorem in_cert {f : ssa.SsaFunction} {lv : lower_rt.Liveness}
    {sps : Slice lower_rt.Safepoint} (rs : Replays f lv sps) {t : Nat} {tblk : ssa.SsaBlock} {v : Nat}
    (tLt : t < f.blocks.val.length) (atT : f.blocks.val[t]? = some tblk)
    (notParam : v ∉ ids tblk.params.val) (inR : v ∈ (rs.replay t tLt).R 0) :
    v ∈ ids (rs.replay t tLt).cert.val := by
  have tblkEq : (rs.replay t tLt).blk = tblk :=
    some_inj' (rs.replay t tLt).atBlock (by rw [rs.usizeVal _ tLt]; exact atT)
  apply (rs.replay t tLt).closed (rs.nodup t tLt)
  rw [tblkEq]
  exact Finset.mem_sdiff.2 ⟨inR, notParam⟩

/-- No replay set contains a value that may be undefined at its position. -/
theorem undef_not_replay {f : ssa.SsaFunction} {lv : lower_rt.Liveness}
    {sps : Slice lower_rt.Safepoint} (rs : Replays f lv sps)
    (entryEmpty : ∀ h : 0 < f.blocks.val.length, (rs.replay 0 h).cert.val = [])
    {v b k : Nat} (undef : Undef f v b k) :
    ∀ hb : b < f.blocks.val.length, v ∉ (rs.replay b hb).R k := by
  induction undef with
  | @entry blk at0 notParam =>
    intro hb inR
    have := in_cert rs hb at0 notParam inR
    rw [entryEmpty hb] at this
    simp [ids] at this
  | @fall b k blk ins defs _ atB atK defsRun notDef ih =>
    intro hb inR
    let r := rs.replay b hb
    have blkEq : r.blk = blk := some_inj' r.atBlock (by rw [rs.usizeVal b hb]; exact atB)
    have kLt : k < r.blk.instrs.val.length := by
      rw [blkEq]; exact (List.getElem?_eq_some_iff.1 atK).1
    obtain ⟨kk, hkk, st, st', mem, mem', ⟨step⟩⟩ := r.steps k (Nat.zero_le _) kLt
    have blkEq' : step.blk = blk := some_inj' step.atBlock (by rw [rs.usizeVal b hb]; exact atB)
    have insEq : step.ins = ins := some_inj' step.atInstr (by rw [hkk, blkEq']; exact atK)
    have defsEq : step.defs = defs := by
      have h := step.defsRun
      rw [insEq, defsRun] at h
      exact (Result.ok_injective h).symm
    apply ih hb
    show v ∈ r.R k
    rw [← mem', step.mem', step.acrossMem, defsEq]
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_sdiff.2 ⟨by rw [mem]; exact inR, notDef⟩))
  | @side b k blk ins t tblk _ atB atK sideRun atT notParam ih =>
    intro tLt inR
    have bLt : b < f.blocks.val.length := (List.getElem?_eq_some_iff.1 atB).1
    have inCert := in_cert rs tLt atT notParam inR
    let r := rs.replay b bLt
    have blkEq : r.blk = blk := some_inj' r.atBlock (by rw [rs.usizeVal b bLt]; exact atB)
    have kLt : k < r.blk.instrs.val.length := by
      rw [blkEq]; exact (List.getElem?_eq_some_iff.1 atK).1
    obtain ⟨kk, hkk, st, st', _, mem', ⟨step⟩⟩ := r.steps k (Nat.zero_le _) kLt
    have blkEq' : step.blk = blk := some_inj' step.atBlock (by rw [rs.usizeVal b bLt]; exact atB)
    have insEq : step.ins = ins := some_inj' step.atInstr (by rw [hkk, blkEq']; exact atK)
    have inSide : v ∈ step.side := by
      rcases step.sideLive with ⟨none, _⟩ | ⟨t', sl, sideRun', _, liveRun, sideEq⟩
      · rw [insEq, sideRun] at none; cases Result.ok_injective none
      · rw [insEq, sideRun] at sideRun'
        have tEq : t = t' := Option.some.inj (Result.ok_injective sideRun')
        subst tEq
        have slEq : sl = (rs.replay t.val tLt).cert := live_in_cast (by
          rw [BeamcProofs.Ssa.cast_usize, rs.usizeVal _ tLt]) liveRun (rs.replay t.val tLt).certRun
        rw [sideEq, slEq]
        exact inCert
    apply ih bLt
    show v ∈ r.R k
    rw [← mem', step.mem', step.acrossMem]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ inSide)
  | @succ b blk succs s sblk _ atB succsRun inSuccs atS notParam ih =>
    intro sLt inR
    have bLt : b < f.blocks.val.length := (List.getElem?_eq_some_iff.1 atB).1
    have inCert := in_cert rs sLt atS notParam inR
    let r := rs.replay b bLt
    have blkEq : r.blk = blk := some_inj' r.atBlock (by rw [rs.usizeVal b bLt]; exact atB)
    have succsEq : r.succs = succs := by
      have h := r.succsRun
      rw [blkEq, succsRun] at h
      exact (Result.ok_injective h).symm
    obtain ⟨sl, liveRun, sub⟩ := r.succLive s (by rw [succsEq]; exact inSuccs)
    have slEq : sl = (rs.replay s.val sLt).cert := live_in_cast (by
      rw [BeamcProofs.Ssa.cast_usize, rs.usizeVal _ sLt]) liveRun (rs.replay s.val sLt).certRun
    rw [← slEq] at inCert
    have := sub inCert
    rw [blkEq] at this
    exact ih bLt this

/-- Every root of every safepoint entry the replay checked for instruction `k` of block `b` is
defined on every path from the entry that reaches the instruction. -/
theorem roots_defined {f : ssa.SsaFunction} {lv : lower_rt.Liveness}
    {sps : Slice lower_rt.Safepoint} (rs : Replays f lv sps)
    (entryEmpty : ∀ h : 0 < f.blocks.val.length, (rs.replay 0 h).cert.val = [])
    {b k : Nat} (hb : b < f.blocks.val.length) (kLt : k < (rs.replay b hb).blk.instrs.val.length) :
    ∃ lo hi : Usize, (rs.first b).val[k]? = some lo ∧ (rs.first b).val[k + 1]? = some hi ∧
      ∀ j (hj : j < sps.val.length), lo.val ≤ j → j < hi.val →
        ∀ r ∈ sps.val[j].roots.val, ¬ Undef f r.1.val b k := by
  let rp := rs.replay b hb
  obtain ⟨kk, hkk, st, st', _, mem', ⟨step⟩⟩ := rp.steps k (Nat.zero_le _) kLt
  refine ⟨step.lo, step.hi, by rw [← hkk]; exact step.atLo, by rw [← hkk]; exact step.atHi, ?_⟩
  intro j hj lo hi r inRoots undef
  obtain ⟨_, isMem, _⟩ := (step.entries j hj lo hi).good r inRoots
  apply undef_not_replay rs entryEmpty undef hb
  show r.1.val ∈ rp.R k
  rw [← mem', step.mem']
  exact Finset.mem_union_left _ (mem_members.2 isMem)

end BeamcProofs.Sim.SsaToMach.StackMapCheck
