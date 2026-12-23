/-
# The Bridge: `cmp_row`, `prim_row`, `branch_row`

The extracted checks of a comparison fused with its block's `Branch`, returning `ok (Ok ())`, imply
the mirror's `cmpRow` / `primRow` / `branchRow` on `absFx`. The two edges are `arm_row`'s
(`CertBridgeSwitch.lean`), and so is the comparison (`switch_cmp`).
-/
import BeamcProofs.Sim.F0.CertBridgeSwitch

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0.CertBridge

open beamc_core BeamcProofs.Spec
open BeamcCore.Opt
open BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.CertCheck
open MachEv MachRel
open BeamcCore.MachVerify
open Classical

noncomputable section

variable {x : RFx} {arch : Arch}

private theorem and_true_intro {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]; rfl

theorem vec_is_empty_ok {α : Type} {v : alloc.vec.Vec α} {b : Bool}
    (h : alloc.vec.Vec.is_empty v = .ok b) : b = v.val.isEmpty := by
  simp only [alloc.vec.Vec.is_empty] at h
  rw [← Result.ok_injective h]
  cases hl : v.val <;> simp [alloc.vec.Vec.length, hl]

/-! ## The block's comparison -/

theorem exact_compare_ok {ins : ssa.SsaInstr} {t : ssa.ValId × ssa.ValId × ssa.ValId}
    (h : mach_verify.cert.exact_compare ins = .ok (some t)) : exactCompare ins = some t := by
  unfold mach_verify.cert.exact_compare at h
  cases ins with
  | Prim dsts po args o =>
    cases po with
    | Cmp co =>
      cases o with
      | some _ => simp at h
      | none =>
        cases co with
        | EqExact =>
          simp only [alloc.vec.Vec.len] at h
          split at h
          swap
          · simp at h
          rename_i hd
          split at h
          swap
          · simp at h
          rename_i ha
          obtain ⟨c, hc, h⟩ := bind_ok_iff.mp h
          obtain ⟨_, hcv⟩ := vec_index_ok hc
          obtain ⟨a, haa, h⟩ := bind_ok_iff.mp h
          obtain ⟨_, hav⟩ := vec_index_ok haa
          obtain ⟨k, hk, h⟩ := bind_ok_iff.mp h
          obtain ⟨_, hkv⟩ := vec_index_ok hk
          obtain ⟨d, hds⟩ := List.length_eq_one_iff.mp
            (show dsts.val.length = 1 by have := congrArg UScalar.val hd; simpa using this)
          obtain ⟨a0, a1, has⟩ := List.length_eq_two.mp
            (show args.val.length = 2 by have := congrArg UScalar.val ha; simpa using this)
          have e : (c, a, k) = t := by simpa using h
          subst e
          simp only [exactCompare, hds, has]
          simp [hcv, hav, hkv, hds, has]
        | _ => simp at h
    | _ => simp at h
  | _ => simp at h

theorem fused_compare_ok {blk : ssa.SsaBlock} {t : ssa.ValId × ssa.ValId × ssa.ValId}
    (h : mach_verify.cert.fused_compare blk = .ok (some t)) : fusedCompare blk = some t := by
  unfold mach_verify.cert.fused_compare at h
  dsimp only at h
  split at h
  · simp at h
  cases ht : blk.term with
  | Branch cond yes ys no ns =>
    rw [ht] at h
    dsimp only at h
    obtain ⟨n, hn, h⟩ := bind_ok_iff.mp h
    have hnv : n.val = blk.instrs.val.length - 1 := by
      have := (usub_val hn).2
      simpa [alloc.vec.Vec.len] using this
    obtain ⟨ins, hins, h⟩ := bind_ok_iff.mp h
    obtain ⟨hlt, hinsv⟩ := vec_index_ok hins
    obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
    cases o with
    | none => simp at h
    | some u =>
      obtain ⟨c, a, k⟩ := u
      change (if c = cond then Result.ok (some (c, a, k)) else Result.ok none) = _ at h
      split at h
      swap
      · simp at h
      rename_i hc
      have e : (c, a, k) = t := by simpa using h
      subst e
      have hget : blk.instrs.val[blk.instrs.val.length - 1]? = some ins := by
        rw [← hnv, List.getElem?_eq_getElem hlt, hinsv]
      unfold fusedCompare
      rw [ht, hget]
      dsimp only
      rw [exact_compare_ok ho]
      dsimp only
      rw [if_pos (by rw [hc])]
  | _ => rw [ht] at h; simp at h

theorem is_immediate_ok {w : U64} (h : mach_verify.cert.is_immediate w = .ok true) :
    w.bv &&& 3#64 = 3#64 := by
  unfold mach_verify.cert.is_immediate at h
  obtain ⟨m, hm, h⟩ := bind_ok_iff.mp h
  have hm' := lift_ok hm
  have e : m = BeamcCore.MachVerify.abi.TAG_PRIMARY_IMMED := by simpa using h
  rw [hm'] at e
  have e' := congrArg UScalar.bv e
  simpa [BeamcCore.MachVerify.abi.TAG_PRIMARY_MASK, BeamcCore.MachVerify.abi.TAG_PRIMARY_IMMED] using e'

/-! ## The comparison's row -/

/-- **`cmp_row` accepting** gives the mirror's `cmpRow`. -/
theorem cmp_row_ok (ar : ArchRel x.a arch) (asc : RowsAscending x) {i : Usize}
    {c v k cond : ssa.ValId} {yes no : ssa.BlockId} {ys ns : alloc.vec.Vec ssa.ValId}
    (h : mach_verify.cert.cmp_row x i (c, v, k) (.Branch cond yes ys no ns) = .ok (.Ok ())) :
    cmpRow (absFx x arch) i.val c v k yes ys.val no ns.val = true := by
  unfold mach_verify.cert.cmp_row at h
  dsimp only at h
  obtain ⟨tc, htc, h⟩ := bind_ok_iff.mp h
  have htc' := ty_is_ok (arch := arch) htc
  obtain ⟨typed, htyped, h⟩ := bind_ok_iff.mp h
  cases typed
  · rw [ite_eq_right Bool.false_ne_true] at h; simp at h
  rw [ite_eq_left rfl] at h
  obtain ⟨tc1, hv, hk⟩ : tc = true ∧
      mach_verify.cert.Fx.ty_is x v ssa.ValType.Term = .ok true ∧
      mach_verify.cert.Fx.ty_is x k ssa.ValType.Term = .ok true := by
    by_cases ht : tc = true
    swap
    · rw [ite_eq_right ht] at htyped; simp at htyped
    rw [ite_eq_left ht] at htyped
    obtain ⟨tv, htv, htyped⟩ := bind_ok_iff.mp htyped
    by_cases hv : tv = true
    swap
    · rw [ite_eq_right hv] at htyped; simp at htyped
    rw [ite_eq_left hv] at htyped
    exact ⟨ht, by rw [htv, hv], htyped⟩
  rw [tc1] at htc'
  have htv' := ty_is_ok (arch := arch) hv
  have htk' := ty_is_ok (arch := arch) hk
  obtain ⟨oc, hoc, h⟩ := bind_ok_iff.mp h
  have hoc' := loc_ok' (arch := arch) asc hoc
  cases oc with
  | some _ => simp [core.option.Option.is_some] at h
  | none =>
  rw [ite_eq_right (by simp [core.option.Option.is_some])] at h
  obtain ⟨ok, hok, h⟩ := bind_ok_iff.mp h
  have hok' := loc_ok' (arch := arch) asc hok
  cases ok with
  | none => simp at h
  | some lk =>
  cases lk with
  | Reg _ => simp at h
  | Slot _ => simp at h
  | Imm w =>
  dsimp only at h
  obtain ⟨im, him, h⟩ := bind_ok_iff.mp h
  cases im
  · rw [ite_eq_right Bool.false_ne_true] at h; simp at h
  rw [ite_eq_left rfl] at h
  obtain ⟨i1, hi1, h⟩ := bind_ok_iff.mp h
  obtain ⟨fr, hfr, h⟩ := bind_ok_iff.mp h
  have hfrv : fr.val = (absFx x arch).opAtR i.val := by
    rw [lift_ok hfr, u32_usize]; exact op_at_ok (arch := arch) hi1
  obtain ⟨p, hp, h⟩ := bind_ok_iff.mp h
  have hpv : p.val = movesEnd x.mf.ops.val fr.val := by
    simpa [alloc.vec.Vec.deref] using moves_end_ok hp
  obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
  have ho' := op_ok ho
  cases o with
  | none => simp at h
  | some mo =>
  cases mo with
  | CmpRI key imm =>
    dsimp only at h
    obtain ⟨ov, hov, h⟩ := bind_ok_iff.mp h
    have hov' := loc_ok' (arch := arch) asc hov
    obtain ⟨held, hheld, h⟩ := bind_ok_iff.mp h
    cases held
    · rw [ite_eq_right Bool.false_ne_true] at h; simp at h
    rw [ite_eq_left rfl] at h
    obtain ⟨g, hg, h⟩ := bind_ok_iff.mp h
    have hg' := is_gpr_ok hg
    cases g
    · rw [ite_eq_right Bool.false_ne_true] at h; simp at h
    rw [ite_eq_left rfl] at h
    obtain ⟨mv, hmv, h⟩ := bind_ok_iff.mp h
    have hmv' := moves_ok_ok ar hmv
    cases mv
    · rw [ite_eq_right Bool.false_ne_true] at h; simp at h
    rw [ite_eq_left rfl] at h
    obtain ⟨sides, hsides, h⟩ := bind_ok_iff.mp h
    cases sides with
    | none => simp at h
    | some en =>
    obtain ⟨eq, ne⟩ := en
    dsimp only at h
    try dsimp only at h
    have hsw := switch_cmp_ok (arch := arch) hsides
    obtain ⟨ty, hty, h⟩ := bind_ok_iff.mp h
    obtain ⟨r, hr, h⟩ := bind_ok_iff.mp h
    obtain ⟨cf, hcf, h⟩ := bind_ok_iff.mp h
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Result.ok.injEq] at hcf
      subst hcf
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Result.ok.injEq] at hcf
    subst hcf
    dsimp only at h
    obtain ⟨tn, htn, h⟩ := bind_ok_iff.mp h
    have hy := arm_row_ok ar asc (tid := yes) (by rw [lift_ok hty, u32_usize]) hr
    have hn := arm_row_ok ar asc (tid := no) (by rw [lift_ok htn, u32_usize]) h
    rw [BeamcProofs.Ssa.deref_val] at hy hn
    unfold cmpRow
    rw [← htc', ← htv', ← htk', ← hoc', ← hok']
    refine and_true_intro rfl ?_
    simp only [Option.map_some, vlocAbs]
    refine and_true_intro (decide_eq_true (is_immediate_ok him)) ?_
    rw [absFx_ops, ← hfrv, ← hpv, ← ho']
    dsimp only
    refine and_true_intro (and_true_intro (and_true_intro ?_ hg'.symm) hmv'.symm) ?_
    · rw [← hov']
      cases ov with
      | none => simp at hheld
      | some l =>
        dsimp only at hheld
        obtain ⟨s1, hs1, hheld⟩ := bind_ok_iff.mp hheld
        obtain ⟨s2, hs2, hheld⟩ := bind_ok_iff.mp hheld
        have e1 : s1 = s2 := by simpa using src_eq_ok hheld
        simp only [Option.map_some, decide_eq_true_eq]
        rw [← src_of_vloc_ok hs2, ← e1, msrc_ok (arch := arch) ar hs1]
        rfl
    · rw [hsw]
      exact and_true_intro hy hn
  | _ => simp at h

/-- **`prim_row` accepting** gives the mirror's `primRow`. -/
theorem prim_row_ok (ar : ArchRel x.a arch) (asc : RowsAscending x) {i k : Usize}
    {blk : ssa.SsaBlock} (h : mach_verify.cert.prim_row x i blk k = .ok (.Ok ())) :
    primRow (absFx x arch) i.val blk k.val = true := by
  unfold mach_verify.cert.prim_row at h
  obtain ⟨k1, hk1, h⟩ := bind_ok_iff.mp h
  have hk1v := add_one_ok hk1
  dsimp only at h
  split at h
  · simp at h
  rename_i hlast
  have hlast' : k.val + 1 = blk.instrs.val.length := by
    rw [← hk1v]; simpa using hlast
  obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
  cases o with
  | none => simp at h
  | some t =>
    obtain ⟨c, v, k'⟩ := t
    dsimp only at h
    have hf := fused_compare_ok ho
    obtain ⟨-, -, yes, ys, no, ns, -, -, -, ht⟩ := fusedCompare_some hf
    rw [ht] at h
    unfold primRow
    rw [hf, ht]
    exact and_true_intro (decide_eq_true hlast') (cmp_row_ok ar asc h)

/-! ## The `Branch`'s row -/

/-- **`branch_row` accepting** gives the mirror's `branchRow` of the row. -/
theorem branch_row_ok {i : Usize} {blk : ssa.SsaBlock}
    (h : mach_verify.cert.branch_row x i blk = .ok (.Ok ())) :
    ∃ r, (absFx x arch).row i.val = some r ∧ branchRow r blk = true := by
  unfold mach_verify.cert.branch_row at h
  obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
  have hro := row_ok (arch := arch) ho
  cases o with
  | none => simp at h
  | some r =>
  dsimp only at h
  refine ⟨rowAbs r, by rw [← hro]; rfl, ?_⟩
  obtain ⟨bare, hbare, h⟩ := bind_ok_iff.mp h
  cases bare
  · rw [ite_eq_right Bool.false_ne_true] at h; simp at h
  rw [ite_eq_left rfl] at h
  obtain ⟨f, hf, h⟩ := bind_ok_iff.mp h
  cases f with
  | none => simp [core.option.Option.is_some] at h
  | some t =>
  split at hbare
  swap
  · simp at hbare
  rename_i hop
  split at hbare
  swap
  · simp at hbare
  rename_i hret
  obtain ⟨e, he, hbare⟩ := bind_ok_iff.mp hbare
  have he' := vec_is_empty_ok he
  cases e
  · rw [ite_eq_right Bool.false_ne_true] at hbare; simp at hbare
  rw [ite_eq_left rfl] at hbare
  have ha' := vec_is_empty_ok hbare
  unfold branchRow
  simp only [rowAbs, List.isEmpty_map]
  exact and_true_intro (and_true_intro (and_true_intro (and_true_intro
    (decide_eq_true (by rw [hop, none_val])) (decide_eq_true (by rw [hret, none_val]))) he'.symm)
    ha'.symm) (by rw [fused_compare_ok hf]; rfl)

theorem at_branch_ok {blk : ssa.SsaBlock} {k : Usize} {b : Bool}
    (h : mach_verify.cert.at_branch blk k = .ok b) :
    b = true ↔ k.val = blk.instrs.val.length ∧ isBranch blk.term = true := by
  unfold mach_verify.cert.at_branch at h
  dsimp only at h
  split at h
  · rename_i hk
    have hk' : k.val ≠ blk.instrs.val.length := fun e => by
      have : k ≠ alloc.vec.Vec.len blk.instrs := by simpa using hk
      exact this (UScalar.eq_of_val_eq (by rw [e]; simp [alloc.vec.Vec.len]))
    rw [← Result.ok_injective h]
    simp [hk']
  · rename_i hk
    have hk' : k.val = blk.instrs.val.length := by simpa using hk
    cases ht : blk.term <;> rw [ht] at h <;> rw [← Result.ok_injective h] <;>
      simp [hk', isBranch]

end

end BeamcProofs.Sim.F0.CertBridge
