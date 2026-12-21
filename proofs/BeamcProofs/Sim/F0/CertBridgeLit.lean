/-
# The Bridge: `lit_row`

The extracted `lit_row` returning `ok (Ok ())` implies the mirror's `litRow` on `absFx`
(`lit_row_ok`), and the literal's admission (`lit_row_admitted`: `lit_admitted` is `0`, so
`lit_kinds` is `0`: `LitKindsCovered`, `CertBridgeLitKinds.lean`).
-/
import BeamcProofs.Sim.F0.CertBridgeRows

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

theorem srcAbs_reg_iff {s : RSrc} {r : U8} : srcAbs s = .reg r.val ↔ s = .Reg r := by
  cases s with
  | Reg r' =>
    simp only [srcAbs, Src.reg.injEq]
    exact ⟨fun h => by rw [UScalar.eq_of_val_eq h], fun h => by cases h; rfl⟩
  | _ => simp [srcAbs]

/-- One entry: `lit_loc_ok`. -/
theorem lit_loc_ok_ok (ar : ArchRel x.a arch) (asc : RowsAscending x) {i k m : Usize} {d : U8}
    {dst : ssa.ValId} {e : RLoc}
    (h : mach_verify.cert.lit_loc_ok x i k m d dst e = .ok true) :
    litLocOk (absFx x arch) i.val k.val m.val d.val dst (locAbs e) = true := by
  unfold mach_verify.cert.lit_loc_ok at h
  obtain ⟨l2, hl2, h⟩ := bind_ok_iff.mp h
  have hl2' := src_of_vloc_ok hl2
  simp only [litLocOk, locAbs]
  split at h
  · rename_i hid
    have hb : (e.id.val == dst.val) = true := by simp [hid]
    rw [hb, cond_true]
    have := src_eq_ok h
    apply decide_eq_true
    show Src.ofVLoc (vlocAbs e.loc) = _
    rw [← hl2']
    exact srcAbs_reg_iff.mpr (by simpa using this.symm)
  · rename_i hid
    have hid' : ¬ e.id.val = dst.val := fun hv => hid (UScalar.eq_of_val_eq hv)
    have hb0 : (e.id.val == dst.val) = false := by simp [hid']
    rw [hb0, cond_false]
    obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
    have hb' := src_ok_ok hb
    split at h
    · rename_i hbt
      subst hbt
      obtain ⟨b1, hb1, h⟩ := bind_ok_iff.mp h
      have hb1' := src_eq_ok hb1
      split at h
      · simp at h
      · rename_i hb1f
        obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
        have ho' := loc_ok' (arch := arch) asc ho
        cases o with
        | none => simp at h
        | some l =>
          simp only at h
          obtain ⟨s, hs, h⟩ := bind_ok_iff.mp h
          have hs' := msrc_ok (arch := arch) ar hs
          obtain ⟨s1, hs1, h⟩ := bind_ok_iff.mp h
          have hs1' := src_of_vloc_ok hs1
          have heq := src_eq_ok h
          have hne : ¬ l2 = .Reg d := by
            intro e'; apply hb1f; rw [hb1']; simp [e']
          simp only [litLocOther, show (locAbs e).loc = vlocAbs e.loc from rfl, ← hl2', absFx_frame,
            absFx_save, ← hb', Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_false_iff_not]
          refine ⟨fun hc => hne (srcAbs_reg_iff.mp hc), ?_⟩
          simp at ho'
          rw [← ho']
          simp only [decide_eq_true_eq]
          rw [← hs', ← hs1']
          have e1 : s = s1 := by simpa using heq.symm
          rw [e1]
    · simp at h

theorem lit_locs_loop (ar : ArchRel x.a arch) (asc : RowsAscending x) {i k m : Usize} {d : U8}
    {dst : ssa.ValId} {r2 : RRow} :
    ∀ j ok1, mach_verify.cert.lit_row_loop x.a x.f x.mf.id x.mf.mod_atom x.mf.fun_atom x.mf.arity
      x.mf.nparams x.mf.nrets x.mf.frame_size x.mf.saved_csr_mask x.mf.num_labels x.mf.ops
      x.mf.jump_tables x.mf.safepoints x.mf.regalloc x.mf.regalloc_source x.mf.prims x.frame x.save
      x.label_at x.block_row x.cert i dst k m d r2 j ok1 = .ok true →
      ok1 = true ∧ ∀ q, j.val ≤ q → (hq : q < r2.loc.val.length) →
        litLocOk (absFx x arch) i.val k.val m.val d.val dst (locAbs r2.loc.val[q]) = true := by
  have H := loop_all_of r2.loc.val.length
    (fun q => ∀ hq : q < r2.loc.val.length,
      litLocOk (absFx x arch) i.val k.val m.val d.val dst (locAbs r2.loc.val[q]) = true)
    (fun j ok1 => mach_verify.cert.lit_row_loop x.a x.f x.mf.id x.mf.mod_atom x.mf.fun_atom
      x.mf.arity x.mf.nparams x.mf.nrets x.mf.frame_size x.mf.saved_csr_mask x.mf.num_labels
      x.mf.ops x.mf.jump_tables x.mf.safepoints x.mf.regalloc x.mf.regalloc_source x.mf.prims
      x.frame x.save x.label_at x.block_row x.cert i dst k m d r2 j ok1)
    (by
      intro j ok1 r hge h
      unfold mach_verify.cert.lit_row_loop at h
      simp only [alloc.vec.Vec.len] at h
      rw [if_neg (by scalar_tac)] at h
      simpa using h.symm)
    (by
      intro j ok1 hlt h
      unfold mach_verify.cert.lit_row_loop at h
      simp only [alloc.vec.Vec.len] at h
      rw [if_pos (by scalar_tac)] at h
      obtain ⟨le, hle, h⟩ := bind_ok_iff.mp h
      obtain ⟨_, hlv⟩ := vec_index_ok hle
      obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
      obtain ⟨o2, ho2, h⟩ := bind_ok_iff.mp h
      obtain ⟨j1, hj1, h⟩ := bind_ok_iff.mp h
      refine ⟨j1, o2, add_one_ok hj1, h, fun ht => ?_⟩
      have hbt : b = true ∧ ok1 = true := by
        cases b
        · simp at ho2; subst ho2; simp at ht
        · simp at ho2; subst ho2; exact ⟨rfl, ht⟩
      obtain ⟨hbt, hok⟩ := hbt
      subst hbt
      refine ⟨hok, fun hq => ?_⟩
      rw [← hlv]
      exact lit_loc_ok_ok ar asc hb)
  intro j ok1 h
  obtain ⟨h1, h2⟩ := H j ok1 h
  exact ⟨h1, fun q hq hq' => h2 q hq hq' hq'⟩

/-- **`lit_row` accepting** gives the mirror's `litRow` and the literal's admission. -/
theorem lit_row_ok (ar : ArchRel x.a arch) (asc : RowsAscending x)
    (hsmall : x.mf.ops.val.length + 3 ≤ NONE)
    {prog : BeamcCore.Mach.lower_rt.LowProgram} {i : Usize} {dst : ssa.ValId} {lit : U32}
    (h : mach_verify.cert.lit_row x prog i dst lit = .ok (.Ok ())) :
    litRow (absFx x arch) i.val dst lit.val = true ∧
      mach_verify.cert.lit_admitted (alloc.vec.Vec.deref prog.literals)
          (alloc.vec.Vec.deref prog.atom_table) lit = .ok 0#u16 := by
  unfold mach_verify.cert.lit_row at h
  obtain ⟨b, hb, hh1⟩ := bind_ok_iff.mp h
  have hb' := ty_is_ok (arch := arch) hb
  split at hh1
  swap
  · simp at hh1
  rename_i hbt
  subst hbt
  obtain ⟨why, hwhy, hh2⟩ := bind_ok_iff.mp hh1
  split at hh2
  · simp at hh2
  rename_i hwhy0
  have hwhy' : why = 0#u16 := UScalar.eq_of_val_eq (by simpa using hwhy0)
  subst hwhy'
  refine ⟨?_, hwhy⟩
  obtain ⟨i1, hi1, hh3⟩ := bind_ok_iff.mp hh2
  have hi1' := op_at_ok (arch := arch) hi1
  obtain ⟨k0, hk0, hh4⟩ := bind_ok_iff.mp hh3
  have hk0' := lift_ok hk0
  subst hk0'
  obtain ⟨mend, hmend, hh5⟩ := bind_ok_iff.mp hh4
  have hmend' := moves_end_ok hmend
  have hk : (UScalar.cast .Usize i1 : Usize).val = (absFx x arch).opAtR i.val := by
    rw [u32_usize]; exact hi1'
  have hmv : mend.val = movesEnd x.mf.ops.val ((absFx x arch).opAtR i.val) := by
    rw [← hk]; simpa [alloc.vec.Vec.deref] using hmend'
  obtain ⟨o, ho, hh6⟩ := bind_ok_iff.mp hh5
  have ho' := op_ok ho
  cases o with
  | none => simp at hh6
  | some mo =>
  cases mo with
  | LeaSym d sr =>
    cases sr with
    | Literal n =>
      simp only at hh6
      split at hh6
      swap
      · simp at hh6
      rename_i hn
      subst hn
      obtain ⟨b1, hb1, hh7⟩ := bind_ok_iff.mp hh6
      have hb1' := is_gpr_ok hb1
      split at hh7
      swap
      · simp at hh7
      rename_i hb1t
      subst hb1t
      obtain ⟨b2, hb2, hh8⟩ := bind_ok_iff.mp hh7
      have hb2' := pinned_ok ar hb2
      split at hh8
      · simp at hh8
      rename_i hb2f
      obtain ⟨b3, hb3, hh9⟩ := bind_ok_iff.mp hh8
      have hb3' := moves_ok_ok ar hb3
      split at hh9
      swap
      · simp at hh9
      rename_i hb3t
      subst hb3t
      obtain ⟨i2, hi2, hh10⟩ := bind_ok_iff.mp hh9
      have hi2' := add_one_ok hi2
      obtain ⟨i3, hi3, hh11⟩ := bind_ok_iff.mp hh10
      have hi3' := op_at_ok (arch := arch) hi3
      obtain ⟨i4, hi4, hh12⟩ := bind_ok_iff.mp hh11
      have hi4' := add_one_ok hi4
      obtain ⟨i5, hi5, hh13⟩ := bind_ok_iff.mp hh12
      have hi5' : i5.val = i4.val := by
        have := lift_ok hi5
        rw [this]
        have hlt : i4.val < 2 ^ 32 := by
          have : mend.val ≤ x.mf.ops.val.length := by
            have hm := hb3'.symm
            simp only [Fx.movesOk, movesOkB, Bool.and_eq_true, decide_eq_true_eq] at hm
            simpa [absFx_ops] using hm.1
          simp [NONE] at hsmall; omega
        rw [UScalar.cast_val_eq]; simp only [UScalarTy.U32_numBits_eq]; omega
      split at hh13
      swap
      · simp at hh13
      rename_i hi35
      obtain ⟨o1, ho1, hh14⟩ := bind_ok_iff.mp hh13
      have ho1' := row_ok (arch := arch) ho1
      cases o1 with
      | none => simp at hh14
      | some r2 =>
        simp only at hh14
        obtain ⟨ok1, hok1, hh15⟩ := bind_ok_iff.mp hh14
        split at hh15
        swap
        · simp at hh15
        rename_i hok1t
        subst hok1t
        obtain ⟨-, hlocs⟩ := lit_locs_loop ar asc _ _ hok1
        have hnext : (absFx x arch).opAtR (i.val + 1) =
            movesEnd x.mf.ops.val ((absFx x arch).opAtR i.val) + 1 := by
          rw [← hi2', ← hi3', hi35, hi5', hi4', hmv]
        have hop : x.mf.ops.val[movesEnd x.mf.ops.val ((absFx x arch).opAtR i.val)]? =
            some (.LeaSym d (.Literal n)) := by rw [← hmv, ← ho']
        have hmo : (absFx x arch).movesOk ((absFx x arch).opAtR i.val)
            (movesEnd x.mf.ops.val ((absFx x arch).opAtR i.val)) = true := by
          have := hb3'.symm; rwa [hk, hmv] at this
        have hrow : (absFx x arch).row (i.val + 1) = some (rowAbs r2) := by
          rw [← hi2', ← ho1']; rfl
        have hgpr : decide (d.val < 32) = true := by simpa using hb1'
        have hpin : pinnedB arch d.val = false := by rw [← hb2']; simpa using hb2f
        have hall : (rowAbs r2).loc.all (litLocOk (absFx x arch) i.val ((absFx x arch).opAtR i.val)
            (movesEnd x.mf.ops.val ((absFx x arch).opAtR i.val)) d.val dst) = true := by
          rw [List.all_eq_true]
          intro e he
          simp only [rowAbs, List.mem_map] at he
          obtain ⟨e0, he0, rfl⟩ := he
          obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem he0
          have := hlocs q (Nat.zero_le _) hq
          rwa [hk, hmv] at this
        simp only [litRow, ← hb', absFx_ops, absFx_arch, hop, hnext, hmo, hrow, hgpr, hpin, hall,
          eq_self_iff_true, decide_true, Bool.true_and, Bool.and_true, Bool.not_false]
    | _ => simp at hh6
  | _ => simp at hh6

end

end BeamcProofs.Sim.F0.CertBridge
