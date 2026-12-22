/-
# The Bridge: `cons_row`

The extracted `cons_row` returning `ok (Ok ())` implies the mirror's `consRow` on `absFx`
(`cons_row_ok`). Its per-location check is `lit_loc_ok` (`lit_loc_ok_ok`, `CertBridgeLit.lean`).
-/
import BeamcProofs.Sim.F0.CertBridgeLit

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

/-- `cons_off`: the cell word's offset (`consOff`). -/
theorem cons_off_ok {tail : Bool} {w : I32} (h : mach_verify.cert.cons_off tail = .ok w) :
    w.val = consOff tail := by
  unfold mach_verify.cert.cons_off at h
  have tag : ∀ i : I32, lift (UScalar.hcast .I32 BeamcCore.MachVerify.abi.TAG_PRIMARY_LIST) = .ok i → i.val = 1 := by
    intro i hi
    rw [lift_ok hi, UScalar.hcast_val_eq]
    unfold BeamcCore.MachVerify.abi.TAG_PRIMARY_LIST
    simp
  cases tail
  · simp only [Bool.false_eq_true, if_false] at h
    obtain ⟨i, hi, h⟩ := bind_ok_iff.mp h
    have hiv := tag i hi
    have e := IScalar.tryMk_eq .I32 (-i.val)
    have h' : IScalar.tryMk .I32 (-i.val) = .ok w := h
    rw [h'] at e
    obtain ⟨hv, -⟩ := e
    simp only [consOff, Bool.false_eq_true, if_false]
    omega
  · simp only [if_true] at h
    obtain ⟨i, hi, h⟩ := bind_ok_iff.mp h
    have hiv := tag i hi
    have e := IScalar.sub_equiv (8#i32) i
    rw [h] at e
    obtain ⟨-, hv, -⟩ := e
    simp only [consOff, if_true]
    rw [hv, hiv]
    simp

theorem cons_locs_loop (ar : ArchRel x.a arch) (asc : RowsAscending x) {i k m : Usize} {d : U8}
    {dst : ssa.ValId} {r2 : RRow} :
    ∀ j ok1, mach_verify.cert.cons_row_loop x.a x.f x.mf.id x.mf.mod_atom x.mf.fun_atom x.mf.arity
      x.mf.nparams x.mf.nrets x.mf.frame_size x.mf.saved_csr_mask x.mf.num_labels x.mf.ops
      x.mf.jump_tables x.mf.safepoints x.mf.regalloc x.mf.regalloc_source x.mf.prims x.frame x.save
      x.label_at x.block_row x.cert i dst k m d r2 j ok1 = .ok true →
      ok1 = true ∧ ∀ q, j.val ≤ q → (hq : q < r2.loc.val.length) →
        litLocOk (absFx x arch) i.val k.val m.val d.val dst (locAbs r2.loc.val[q]) = true := by
  have H := loop_all_of r2.loc.val.length
    (fun q => ∀ hq : q < r2.loc.val.length,
      litLocOk (absFx x arch) i.val k.val m.val d.val dst (locAbs r2.loc.val[q]) = true)
    (fun j ok1 => mach_verify.cert.cons_row_loop x.a x.f x.mf.id x.mf.mod_atom x.mf.fun_atom
      x.mf.arity x.mf.nparams x.mf.nrets x.mf.frame_size x.mf.saved_csr_mask x.mf.num_labels
      x.mf.ops x.mf.jump_tables x.mf.safepoints x.mf.regalloc x.mf.regalloc_source x.mf.prims
      x.frame x.save x.label_at x.block_row x.cert i dst k m d r2 j ok1)
    (by
      intro j ok1 r hge h
      unfold mach_verify.cert.cons_row_loop at h
      simp only [alloc.vec.Vec.len] at h
      rw [if_neg (by scalar_tac)] at h
      simpa using h.symm)
    (by
      intro j ok1 hlt h
      unfold mach_verify.cert.cons_row_loop at h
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

/-- **`cons_row` accepting** gives the mirror's `consRow`. -/
theorem cons_row_ok (ar : ArchRel x.a arch) (asc : RowsAscending x)
    (hsmall : x.mf.ops.val.length + 3 ≤ NONE)
    {i : Usize} {dst list : ssa.ValId} {tail : Bool}
    (h : mach_verify.cert.cons_row x i dst list tail = .ok (.Ok ())) :
    consRow (absFx x arch) i.val dst list tail = true := by
  unfold mach_verify.cert.cons_row at h
  obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
  have hb' := ty_is_ok (arch := arch) hb
  cases b
  · rw [if_neg Bool.false_ne_true] at h; cases Result.ok_injective h
  rw [if_pos rfl] at h
  obtain ⟨b1, hb1, h⟩ := bind_ok_iff.mp h
  have hb1' := ty_is_ok (arch := arch) hb1
  cases b1
  · rw [if_neg Bool.false_ne_true] at h; cases Result.ok_injective h
  rw [if_pos rfl] at h
  obtain ⟨want, hwant, h⟩ := bind_ok_iff.mp h
  have hwant' := cons_off_ok hwant
  obtain ⟨i1, hi1, h⟩ := bind_ok_iff.mp h
  have hi1' := op_at_ok (arch := arch) hi1
  obtain ⟨k, hk, h⟩ := bind_ok_iff.mp h
  have hkv : k.val = (absFx x arch).opAtR i.val := by rw [lift_ok hk, u32_usize]; exact hi1'
  obtain ⟨i2, hi2, h⟩ := bind_ok_iff.mp h
  have hi2' := add_one_ok hi2
  obtain ⟨i3, hi3, h⟩ := bind_ok_iff.mp h
  have hi3' := op_at_ok (arch := arch) hi3
  obtain ⟨n, hn, h⟩ := bind_ok_iff.mp h
  have hnv : n.val = (absFx x arch).opAtR (i.val + 1) := by
    rw [lift_ok hn, u32_usize, hi3', hi2']
  by_cases hnk : n <= k
  · rw [if_pos hnk] at h; cases Result.ok_injective h
  rw [if_neg hnk] at h
  by_cases hnlen : n > alloc.vec.Vec.len x.mf.ops
  · rw [if_pos hnlen] at h; cases Result.ok_injective h
  rw [if_neg hnlen] at h
  have hlt : k.val < n.val := by scalar_tac
  have hle : n.val ≤ x.mf.ops.val.length := by
    simp only [alloc.vec.Vec.len] at hnlen; scalar_tac
  obtain ⟨m1, hm1, h⟩ := bind_ok_iff.mp h
  have hm1v : m1.val = n.val - 1 := by
    have e := UScalar.sub_equiv n 1#usize
    rw [hm1] at e
    obtain ⟨-, hv, -⟩ := e
    simp at hv
    omega
  obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
  have ho' := op_ok ho
  cases o with
  | none => simp at h
  | some mo =>
  cases mo with
  | Load d b2 off =>
    simp only at h
    by_cases hoff : off = want
    swap
    · rw [if_neg hoff] at h; cases Result.ok_injective h
    rw [if_pos hoff] at h
    rw [← hoff] at hwant hwant'
    obtain ⟨b3, hb3, h⟩ := bind_ok_iff.mp h
    have hb3' := is_gpr_ok hb3
    cases b3
    · rw [if_neg Bool.false_ne_true] at h; cases Result.ok_injective h
    rw [if_pos rfl] at h
    obtain ⟨b4, hb4, h⟩ := bind_ok_iff.mp h
    have hb4' := is_gpr_ok hb4
    cases b4
    · rw [if_neg Bool.false_ne_true] at h; cases Result.ok_injective h
    rw [if_pos rfl] at h
    obtain ⟨b5, hb5, h⟩ := bind_ok_iff.mp h
    have hb5' := pinned_ok ar hb5
    cases b5
    swap
    · rw [if_pos rfl] at h; cases Result.ok_injective h
    rw [if_neg Bool.false_ne_true] at h
    obtain ⟨b6, hb6, h⟩ := bind_ok_iff.mp h
    have hb6' := src_ok_ok hb6
    cases b6
    · rw [if_neg Bool.false_ne_true] at h; cases Result.ok_injective h
    rw [if_pos rfl] at h
    obtain ⟨b7, hb7, h⟩ := bind_ok_iff.mp h
    have hb7' := moves_ok_ok ar hb7
    cases b7
    · rw [if_neg Bool.false_ne_true] at h; cases Result.ok_injective h
    rw [if_pos rfl] at h
    obtain ⟨o1, ho1, h⟩ := bind_ok_iff.mp h
    have ho1' := loc_ok' (arch := arch) asc ho1
    obtain ⟨bok, hbok, h⟩ := bind_ok_iff.mp h
    cases bok
    · rw [if_neg Bool.false_ne_true] at h; cases Result.ok_injective h
    rw [if_pos rfl] at h
    obtain ⟨o2, ho2, h⟩ := bind_ok_iff.mp h
    have ho2' := row_ok (arch := arch) ho2
    cases o2 with
    | none => simp at h
    | some r2 =>
      simp only at h
      obtain ⟨ok1, hok1, h⟩ := bind_ok_iff.mp h
      cases ok1
      · rw [if_neg Bool.false_ne_true] at h; cases Result.ok_injective h
      rw [if_pos rfl] at h
      obtain ⟨-, hlocs⟩ := cons_locs_loop ar asc _ _ hok1
      have hm : m1.val = (absFx x arch).opAtR (i.val + 1) - 1 := by rw [hm1v, hnv]
      have hop : x.mf.ops.val[(absFx x arch).opAtR (i.val + 1) - 1]? = some (.Load d b2 off) := by
        rw [← hm, ← ho']
      have hmo : (absFx x arch).movesOk ((absFx x arch).opAtR i.val)
          ((absFx x arch).opAtR (i.val + 1) - 1) = true := by
        have := hb7'.symm; rwa [hkv, hm] at this
      have hrow : (absFx x arch).row (i.val + 1) = some (rowAbs r2) := by
        rw [← hi2', ← ho2']; rfl
      have hbase : (match (absFx x arch).loc i.val list with
          | some l => decide ((absFx x arch).msrc ((absFx x arch).opAtR i.val)
              ((absFx x arch).opAtR (i.val + 1) - 1) (.reg b2.val) = Src.ofVLoc l)
          | none => false) = true := by
        rw [← ho1']
        cases o1 with
        | none => simp at hbok
        | some l =>
          simp only at hbok
          obtain ⟨s, hs, hbok⟩ := bind_ok_iff.mp hbok
          have hs' := msrc_ok (arch := arch) ar hs
          obtain ⟨s1, hs1, hbok⟩ := bind_ok_iff.mp hbok
          have hs1' := src_of_vloc_ok hs1
          have heq := src_eq_ok hbok
          have e1 : s = s1 := by simpa using heq.symm
          simp only [Option.map_some, decide_eq_true_eq]
          rw [← hkv, ← hm, ← hs1', ← e1, hs']
          rfl
      have hall : (rowAbs r2).loc.all (litLocOk (absFx x arch) i.val ((absFx x arch).opAtR i.val)
          ((absFx x arch).opAtR (i.val + 1) - 1) d.val dst) = true := by
        rw [List.all_eq_true]
        intro e he
        simp only [rowAbs, List.mem_map] at he
        obtain ⟨e0, he0, rfl⟩ := he
        obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem he0
        have := hlocs q (Nat.zero_le _) hq
        rwa [hkv, hm] at this
      have hgd : decide (d.val < 32) = true := by simpa using hb3'
      have hgb : decide (b2.val < 32) = true := by simpa using hb4'
      have hpin : pinnedB arch d.val = false := hb5'.symm
      have hsrc : srcOkB (absFx x arch).frame (absFx x arch).save (.reg b2.val) = true := by
        rw [absFx_frame, absFx_save, ← show srcAbs (.Reg b2) = Src.reg b2.val from rfl, ← hb6']
      have hlt' : decide ((absFx x arch).opAtR i.val < (absFx x arch).opAtR (i.val + 1)) = true := by
        rw [← hkv, ← hnv]; simpa using hlt
      have hle' : decide ((absFx x arch).opAtR (i.val + 1) ≤ (absFx x arch).ops.length) = true := by
        rw [← hnv, absFx_ops]; simpa using hle
      unfold consRow
      rw [← hb', ← hb1', hlt', hle']
      simp only [absFx_ops, absFx_arch, hop, hwant', hgd, hgb, hpin, hsrc, hmo, hrow, hall,
        decide_true, Bool.true_and, Bool.and_true, Bool.not_false]
      exact hbase
  | _ => simp at h

end

end BeamcProofs.Sim.F0.CertBridge
