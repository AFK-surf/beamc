/-
From a safepoint entry's label to its instruction: in an accepted table, entry `i` labelled
`(b, k)`, with `k` an instruction of block `b`, lies in instruction `k`'s range (the checker
bounds every block below `2^32 - 1` instructions), so it carries every GC-traced value live
across `k` and only roots defined on every path to it.
-/
import BeamcProofs.Sim.SsaToMach.StackMapCheck.Sound

namespace BeamcProofs.Sim.SsaToMach.StackMapCheck

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt

private theorem cover_step {f : ssa.SsaFunction} {consts : Slice (Option U64)} {webs : lower_rt.BsWebs}
    {sps : List lower_rt.Safepoint} {b start stop : Nat} {first : List Usize}
    (cov : BlockCover f consts webs sps b start stop first) :
    ∀ j (h : j + 1 < first.length), first[j].val ≤ first[j + 1].val := by
  intro j h
  obtain ⟨_, _, cnt, _, _, _, hi, _⟩ := cov.instrs j h
  omega

private theorem cover_ge_start {f : ssa.SsaFunction} {consts : Slice (Option U64)}
    {webs : lower_rt.BsWebs} {sps : List lower_rt.Safepoint} {b start stop : Nat} {first : List Usize}
    (cov : BlockCover f consts webs sps b start stop first) :
    ∀ j (h : j < first.length), start ≤ first[j].val := by
  intro j
  induction j with
  | zero => intro h; rw [cov.head h]
  | succ j ih =>
    intro h
    have := cover_step cov j h
    have := ih (by omega)
    omega

private theorem cover_start_le_stop {f : ssa.SsaFunction} {consts : Slice (Option U64)}
    {webs : lower_rt.BsWebs} {sps : List lower_rt.Safepoint} {b start stop : Nat} {first : List Usize}
    (cov : BlockCover f consts webs sps b start stop first) : start ≤ stop := by
  have h : cov.blk.instrs.val.length < first.length := by rw [cov.len]; omega
  have := cover_ge_start cov _ h
  rw [cov.stopEq h]
  omega

/-- Entry `i` of a covered block lies in one instruction's range or in the terminator's. -/
private theorem cover_locate {f : ssa.SsaFunction} {consts : Slice (Option U64)}
    {webs : lower_rt.BsWebs} {sps : List lower_rt.Safepoint} {b start stop : Nat} {first : List Usize}
    (cov : BlockCover f consts webs sps b start stop first) {i : Nat}
    (lo : start ≤ i) (up : i < stop) :
    (∃ j, ∃ h : j + 1 < first.length, first[j].val ≤ i ∧ i < first[j + 1].val) ∨
    (∃ h : cov.blk.instrs.val.length < first.length, first[cov.blk.instrs.val.length].val ≤ i ∧
      i < stop) := by
  classical
  by_cases ex : ∃ j, ∃ h : j + 1 < first.length, i < first[j + 1].val
  · left
    let m := Nat.find ex
    obtain ⟨hm, lt⟩ := Nat.find_spec ex
    refine ⟨m, hm, ?_, lt⟩
    by_cases m0 : m = 0
    · have := cover_ge_start cov 0 (by omega)
      simp only [m0]
      have e := cov.head (by omega)
      omega
    · have notPrev := Nat.find_min ex (m := m - 1) (by omega)
      have mEq : m - 1 + 1 = m := by omega
      by_contra hc
      apply notPrev
      refine ⟨by omega, ?_⟩
      simp only [mEq]
      omega
  · right
    have len := cov.len
    refine ⟨by omega, ?_, up⟩
    by_cases n0 : cov.blk.instrs.val.length = 0
    · have e := cov.head (by omega)
      have same : first[cov.blk.instrs.val.length]'(by omega) = first[0]'(by omega) := by
        simp only [n0]
      rw [same]
      omega
    · by_contra hc
      apply ex
      refine ⟨cov.blk.instrs.val.length - 1, by omega, ?_⟩
      have e : cov.blk.instrs.val.length - 1 + 1 = cov.blk.instrs.val.length := by omega
      simp only [e]
      omega

/-- An accepted entry labelled with instruction `(b, k)` carries every GC-traced value live
across that instruction (as a root of its type's kind), and each of its roots is defined on
every path from the entry block to the instruction. -/
theorem labelled_entry_roots {f : ssa.SsaFunction} {webs : lower_rt.BsWebs}
    {sps : Slice lower_rt.Safepoint} (sound : StackMapSound f webs sps) {i b k : Nat}
    {blk : ssa.SsaBlock} (hi : i < sps.val.length) (lb : sps.val[i].block.val = b)
    (lk : sps.val[i].instr.val = k) (atB : f.blocks.val[b]? = some blk)
    (kLt : k < blk.instrs.val.length) :
    (∀ v, LiveAcross f b k v → GcVal f v →
      ∃ r ∈ sps.val[i].roots.val, r.1.val = v ∧
        ∃ h : v < f.val_types.val.length, kindOf f.val_types.val[v] = some r.2) ∧
    ∀ r ∈ sps.val[i].roots.val, ¬ Undef f r.1.val b k := by
  classical
  have small : blk.instrs.val.length < 2 ^ 32 := by have := sound.2.1 _ _ atB; omega
  obtain ⟨nbSmall, _, consts, _, pos, pos0, posN, per⟩ := sound
  have bLt : b < f.blocks.val.length := (List.getElem?_eq_some_iff.1 atB).1
  have mono : ∀ b', b' < f.blocks.val.length → pos b' ≤ pos (b' + 1) := by
    intro b' h
    obtain ⟨_, ⟨cov⟩, _⟩ := per b' h
    exact cover_start_le_stop cov
  have ex : ∃ m, m < f.blocks.val.length ∧ i < pos (m + 1) :=
    ⟨f.blocks.val.length - 1, by omega, by
      have e : f.blocks.val.length - 1 + 1 = f.blocks.val.length := by omega
      rw [e, posN]; exact hi⟩
  let m := Nat.find ex
  obtain ⟨mLt, upper⟩ := Nat.find_spec ex
  have lower : pos m ≤ i := by
    by_cases m0 : m = 0
    · simp only [m0, pos0]; omega
    · have notPrev := Nat.find_min ex (m := m - 1) (by omega)
      have e : m - 1 + 1 = m := by omega
      simp only [e, not_and, not_lt] at notPrev
      exact notPrev (by omega)
  obtain ⟨first, ⟨cov⟩, across, defined⟩ := per m mLt
  have blkM := cov.atBlock
  rcases cover_locate cov lower upper with ⟨j, hj, lj, uj⟩ | ⟨hn, ln, un⟩
  · obtain ⟨blk', ins, cnt, atM, atJ, _, hiEq, ⟨_, labels⟩⟩ := cov.instrs j hj
    obtain ⟨lbl, lbk, _⟩ := labels i hi lj (by omega)
    have mEq : m = b := by
      have : m % 2 ^ 32 = m := Nat.mod_eq_of_lt (by omega)
      omega
    subst mEq
    have blkEq : blk' = blk := by rw [atB] at atM; exact (Option.some.inj atM).symm
    subst blkEq
    have jLt : j < blk'.instrs.val.length := (List.getElem?_eq_some_iff.1 atJ).1
    have jEq : j = k := by
      have : j % 2 ^ 32 = j := Nat.mod_eq_of_lt (by omega)
      omega
    subst jEq
    refine ⟨fun v live gc => ?_, ?_⟩
    · obtain ⟨lo, hi', atLo, atHi, all⟩ := across j v live gc
      have loEq : lo = first.val[j] := by
        rw [List.getElem?_eq_getElem (by omega)] at atLo; exact (Option.some.inj atLo).symm
      have hiEq' : hi' = first.val[j + 1] := by
        rw [List.getElem?_eq_getElem hj] at atHi; exact (Option.some.inj atHi).symm
      exact all i hi (by rw [loEq]; exact lj) (by rw [hiEq']; exact uj)
    · obtain ⟨lo, hi', atLo, atHi, all⟩ := defined j blk' atB kLt
      have loEq : lo = first.val[j] := by
        rw [List.getElem?_eq_getElem (by omega)] at atLo; exact (Option.some.inj atLo).symm
      have hiEq' : hi' = first.val[j + 1] := by
        rw [List.getElem?_eq_getElem hj] at atHi; exact (Option.some.inj atHi).symm
      exact all i hi (by rw [loEq]; exact lj) (by rw [hiEq']; exact uj)
  · exfalso
    have stopEq := cov.stopEq hn
    obtain ⟨_, labels⟩ := cov.term hn
    obtain ⟨lbl, lbk, _⟩ := labels i hi ln (by omega)
    have mEq : m = b := by
      have : m % 2 ^ 32 = m := Nat.mod_eq_of_lt (by omega)
      omega
    subst mEq
    have blkEq : cov.blk = blk := by rw [atB] at blkM; exact (Option.some.inj blkM).symm
    rw [blkEq] at lbk
    have : blk.instrs.val.length % 2 ^ 32 = blk.instrs.val.length := Nat.mod_eq_of_lt small
    omega

end BeamcProofs.Sim.SsaToMach.StackMapCheck
