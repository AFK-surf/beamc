/-
# The Bridge: `probe_ok` (the stack-probe prologue)

The extracted `probe_ok` answers the mirror's `probeOk` on `absFx` (draft by LV).
-/
import BeamcProofs.Sim.F0.CertBridgeEntry
import BeamcProofs.Sim.F0.CertBridgeRows

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0.CertBridge

open beamc_core BeamcProofs.Spec
open BeamcCore.Opt
open BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.CertCheck
open MachEv MachRel
open BeamcCore.MachVerify
open BeamcProofs.Ssa (bind_eq_ok vidx_ok sidx_ok add1_ok)
open Result

variable {x : RFx} {arch : Arch}


/-! ## `probe_ok` -/

theorem ctx_off_iff (o : I32) :
    o = BeamcCore.MachVerify.abi.CTX_OFF_STACK_LIMIT ↔ o.bv = BitVec.ofNat 32 0x10 := by
  constructor
  · intro h; unfold BeamcCore.MachVerify.abi.CTX_OFF_STACK_LIMIT at h; subst h; rfl
  · intro h; unfold BeamcCore.MachVerify.abi.CTX_OFF_STACK_LIMIT; cases o; simp at h; subst h; rfl

theorem neg_sext_toInt (off : I32) : (-(off.bv.signExtend 64)).toInt = -off.bv.toInt := by
  have h1 := off.bv.toInt_le
  have h2 := off.bv.le_toInt
  rw [BitVec.toInt_neg_of_ne_intMin, BitVec.toInt_signExtend_of_le (by decide)]
  intro h
  have := congrArg BitVec.toInt h
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_intMin] at this
  simp at this h1 h2
  omega

theorem toNat_of_toInt_nonneg (v : BitVec 64) (h : 0 ≤ v.toInt) : (v.toNat : Int) = v.toInt := by
  rw [BitVec.toInt_eq_toNat_cond] at *
  split at h <;> simp_all <;> omega

theorem neg_ok {i2 nn : I64} (h : (-. i2 : Result I64) = ok nn) : nn.val = -i2.val := by
  have := IScalar.tryMk_eq .I64 (-i2.val)
  have h' : IScalar.tryMk .I64 (-i2.val) = ok nn := h
  rw [h'] at this
  simp at this
  exact this.1

theorem shl31_ok {i5 : U64} (h : (1#u64 <<< 31#i32 : Result U64) = ok i5) : i5.val = 2 ^ 31 := by
  have e : (1#u64 <<< 31#i32 : Result U64) = ok 2147483648#u64 := by rfl
  rw [e] at h
  have := Result.ok_injective h
  subst this; rfl

theorem hcast_nonneg {nn : I64} (h : 0 ≤ nn.val) : (IScalar.hcast .U64 nn).val = nn.val.toNat := by
  rw [IScalar.hcast_val_eq]
  have := nn.hBounds
  congr 1
  apply Int.emod_eq_of_lt h
  simp at this ⊢; omega

/-- `probeOk` holds exactly on the five-op prologue with its conditions. -/
theorem probeOk_iff {fx : Fx} : probeOk fx = true ↔ ∃ s0 b0 n s1 c off a b cl l,
    fx.ops[0]? = some (mach.MachOp.Lea s0 b0 n) ∧ fx.ops[1]? = some (mach.MachOp.Load s1 c off) ∧
    fx.ops[2]? = some (mach.MachOp.CmpRR a b) ∧ fx.ops[3]? = some (mach.MachOp.Jcc .Ult cl) ∧
    fx.ops[4]? = some (mach.MachOp.Label l) ∧
    (decide (b0.val = fx.arch.spReg) && decide (c.val = fx.arch.ctxReg) &&
      decide (off.bv = BitVec.ofNat 32 0x10) && decide (a = s0) && decide (b = s1) &&
      decide (labelPos fx.labels cl.val ≠ NONE) &&
      (match fx.ops[labelPos fx.labels cl.val + 1]? with
        | some (mach.MachOp.GrowStack gs) => decide (fx.frame ≤ gs.val)
        | _ => false) &&
      jmpToAt fx.ops fx.labels (labelPos fx.labels cl.val + 2) 4 &&
      decide (0 ≤ (-(n.bv.signExtend 64)).toInt) &&
      decide (fx.frame ≤ (-(n.bv.signExtend 64)).toNat) &&
      decide ((-(n.bv.signExtend 64)).toNat < 2 ^ 31) &&
      decide (s0.val < 32) && decide (s1.val < 32) && !pinnedB fx.arch s0.val &&
      !pinnedB fx.arch s1.val && !decide (s0.val ∈ fx.arch.cArgs) &&
      !decide (s1.val ∈ fx.arch.cArgs) && decide (s0 ≠ s1)) = true := by
  unfold probeOk
  constructor
  · intro h
    split at h
    · exact ⟨_, _, _, _, _, _, _, _, _, _, by assumption, by assumption, by assumption,
        by assumption, by assumption, h⟩
    · cases h
  · rintro ⟨s0, b0, n, s1, c, off, a, b, cl, l, h0, h1, h2, h3, h4, hc⟩
    rw [h0, h1, h2, h3, h4]
    exact hc

/-- `h : ok false = ok true` (a rejecting branch of a check that answered `true`). -/
macro "nofalse" : tactic => `(tactic| exact absurd (Result.ok_injective ‹ok false = ok true›) (by decide))

set_option maxHeartbeats 3000000 in
/-- **`probe_ok`** answering `true`: the mirror's `probeOk` holds (the entry check only needs this
direction). -/
theorem probe_ok_true (ar : ArchRel x.a arch) (h : mach_verify.cert.probe_ok x = .ok true) :
    probeOk (absFx x arch) = true := by
  have hsp := ar.sp.symm
  have hctx := ar.ctx.symm
  have hca := ar.cArgs.symm
  unfold mach_verify.cert.probe_ok at h
  obtain ⟨o0, ho0, h⟩ := (bind_eq_ok _ _ _).mp h
  have e0 := (op_ok ho0).symm
  rcases o0 with _ | mo0
  · nofalse
  cases mo0 <;> try nofalse
  rename_i dst base off
  dsimp only at h
  by_cases hb : base = x.a.sp
  case neg => rw [if_neg hb] at h; nofalse
  rw [if_pos hb] at h
  have hbv : base.val = x.a.sp.val := by rw [hb]
  obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
  have e1 := (op_ok ho1).symm
  rcases o1 with _ | mo1
  · nofalse
  cases mo1 <;> try nofalse
  rename_i dst1 base1 off1
  dsimp only at h
  by_cases hb1 : base1 = x.a.ctx
  case neg => rw [if_neg hb1] at h; nofalse
  rw [if_pos hb1] at h
  have hb1v : base1.val = x.a.ctx.val := by rw [hb1]
  by_cases hoff : off1 = BeamcCore.MachVerify.abi.CTX_OFF_STACK_LIMIT
  case neg => rw [if_neg hoff] at h; nofalse
  rw [if_pos hoff] at h
  have hoffv : off1.bv = BitVec.ofNat 32 0x10 := (ctx_off_iff _).mp hoff
  obtain ⟨o2, ho2, h⟩ := (bind_eq_ok _ _ _).mp h
  have e2 := (op_ok ho2).symm
  obtain ⟨cmp, hcmp, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o3, ho3, h⟩ := (bind_eq_ok _ _ _).mp h
  have e3 := (op_ok ho3).symm
  obtain ⟨kc, hkc, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o4, ho4, h⟩ := (bind_eq_ok _ _ _).mp h
  have e4 := (op_ok ho4).symm
  obtain ⟨bk, hbk, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hc : cmp = true
  case neg => rw [if_neg hc] at h; nofalse
  rw [if_pos hc] at h
  by_cases hk : (kc != mach_verify.cert.NONE) = true
  case neg => rw [if_neg hk] at h; nofalse
  rw [if_pos hk] at h
  have hkv : kc.val ≠ NONE := by
    intro q
    have e : kc = mach_verify.cert.NONE := UScalar.eq_of_val_eq (by rw [q, none_val])
    rw [e] at hk; simp at hk
  by_cases hb4 : bk = true
  case neg => rw [if_neg hb4] at h; nofalse
  rw [if_pos hb4] at h
  -- the shapes of ops 2, 3, 4
  have s2 : o2 = some (mach.MachOp.CmpRR dst dst1) := by
    subst hc
    rcases o2 with _ | mo2
    · exact absurd (Result.ok_injective hcmp) (by decide)
    cases mo2 <;> try exact absurd (Result.ok_injective hcmp) (by decide)
    rename_i a b'
    dsimp only at hcmp
    by_cases ha : a = dst
    case neg => rw [if_neg ha] at hcmp; exact absurd (Result.ok_injective hcmp) (by decide)
    rw [if_pos ha] at hcmp
    by_cases hb' : b' = dst1
    case neg => rw [if_neg hb'] at hcmp; exact absurd (Result.ok_injective hcmp) (by decide)
    rw [ha, hb']
  obtain ⟨l3, s3, hkcl⟩ : ∃ l, o3 = some (mach.MachOp.Jcc .Ult l) ∧
      kc.val = labelPos (absFx x arch).labels l.val := by
    have none_kc : kc = mach_verify.cert.NONE → False := fun q => hkv (by rw [q, none_val])
    rcases o3 with _ | mo3
    · exact absurd (Result.ok_injective hkc).symm none_kc
    cases mo3 <;> try exact absurd (Result.ok_injective hkc).symm none_kc
    rename_i c l
    cases c <;> try exact absurd (Result.ok_injective hkc).symm none_kc
    exact ⟨l, rfl, label_pos_ok hkc⟩
  obtain ⟨l4, s4⟩ : ∃ l, o4 = some (mach.MachOp.Label l) := by
    subst hb4
    rcases o4 with _ | mo4
    · exact absurd (Result.ok_injective hbk) (by decide)
    cases mo4 <;> try exact absurd (Result.ok_injective hbk) (by decide)
    rename_i l
    exact ⟨l, rfl⟩
  clear hcmp hkc hbk ho0 ho1 ho2 ho3 ho4
  obtain ⟨kc1, hkc1, h⟩ := (bind_eq_ok _ _ _).mp h
  have hkc1v := cast_u32_usize hkc1
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have hiv := add1_ok _ _ hi
  obtain ⟨o5, ho5, h⟩ := (bind_eq_ok _ _ _).mp h
  have e5 := (op_ok ho5).symm
  obtain ⟨gr, hgr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  have hi1v : i1.val = kc1.val + 2 := by have := (uadd_val hi1).1; simpa using this
  obtain ⟨o6, ho6, h⟩ := (bind_eq_ok _ _ _).mp h
  have e6 := (op_ok ho6).symm
  obtain ⟨rj, hrj, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  have hi2v : i2.val = off.bv.toInt := by
    rw [lift_ok hi2]
    show (IScalar.cast .I64 off).bv.toInt = _
    rw [IScalar.cast_bv_eq, BitVec.toInt_signExtend_of_le (by decide)]
  obtain ⟨nn, hnn, h⟩ := (bind_eq_ok _ _ _).mp h
  have hnnv := neg_ok hnn
  have hT : (-(off.bv.signExtend 64)).toInt = nn.val := by
    rw [neg_sext_toInt, hnnv, hi2v]
  by_cases hg : gr = true
  case neg => rw [if_neg hg] at h; nofalse
  rw [if_pos hg] at h
  by_cases hr : rj = true
  case neg => rw [if_neg hr] at h; nofalse
  rw [if_pos hr] at h
  obtain ⟨gs, s5, hgs⟩ : ∃ gs, o5 = some (mach.MachOp.GrowStack gs) ∧ x.frame.val ≤ gs.val := by
    subst hg
    rcases o5 with _ | mo5
    · exact absurd (Result.ok_injective hgr) (by decide)
    cases mo5 <;> try exact absurd (Result.ok_injective hgr) (by decide)
    rename_i gs
    refine ⟨gs, rfl, ?_⟩
    dsimp only at hgr
    obtain ⟨c, hc, hgr⟩ := (bind_eq_ok _ _ _).mp hgr
    have hcv : c.val = gs.val := by rw [lift_ok hc]; exact U32.cast_U64_val_eq gs
    by_cases hle : x.frame ≤ c
    · have := (UScalar.le_equiv _ _).mp hle; omega
    · rw [if_neg hle] at hgr; exact absurd (Result.ok_injective hgr) (by decide)
  obtain ⟨gl, s6, hgl⟩ : ∃ gl, o6 = some (mach.MachOp.Jmp gl) ∧
      labelAtIs (absFx x arch).labels gl.val 4 = true := by
    subst hr
    rcases o6 with _ | mo6
    · exact absurd (Result.ok_injective hrj) (by decide)
    cases mo6 <;> try exact absurd (Result.ok_injective hrj) (by decide)
    rename_i gl
    exact ⟨gl, rfl, (label_at_is_ok hrj).symm⟩
  clear hgr hrj ho5 ho6 hi2 hnn
  by_cases hn : nn >= 0#i64
  case neg => rw [if_neg hn] at h; nofalse
  rw [if_pos hn] at h
  have hn0 : 0 ≤ nn.val := by have := (IScalar.le_equiv _ _).mp hn; simpa using this
  have hNat : (-(off.bv.signExtend 64)).toNat = nn.val.toNat := by
    have := toNat_of_toInt_nonneg _ (by rw [hT]; exact hn0)
    rw [hT] at this; omega
  obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
  have hi3v : i3.val = nn.val.toNat := by rw [lift_ok hi3]; exact hcast_nonneg hn0
  by_cases hf : i3 >= x.frame
  case neg => rw [if_neg hf] at h; nofalse
  rw [if_pos hf] at h
  have hfv : x.frame.val ≤ (-(off.bv.signExtend 64)).toNat := by
    rw [hNat, ← hi3v]; exact (UScalar.le_equiv _ _).mp hf
  obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
  have hi4v : i4.val = nn.val.toNat := by rw [lift_ok hi4]; exact hcast_nonneg hn0
  obtain ⟨i5, hi5, h⟩ := (bind_eq_ok _ _ _).mp h
  have hi5v := shl31_ok hi5
  by_cases hl : i4 < i5
  case neg => rw [if_neg hl] at h; nofalse
  rw [if_pos hl] at h
  have hlv : (-(off.bv.signExtend 64)).toNat < 2 ^ 31 := by
    rw [hNat, ← hi4v, ← hi5v]; exact (UScalar.lt_equiv _ _).mp hl
  clear hi3 hi4 hi5
  obtain ⟨g0, hg0, h⟩ := (bind_eq_ok _ _ _).mp h
  have hg0v := is_gpr_ok hg0
  by_cases hgf : g0 = true
  case neg => rw [if_neg hgf] at h; nofalse
  rw [if_pos hgf] at h
  have hd0 : dst.val < 32 := by rw [hg0v] at hgf; simpa using hgf
  obtain ⟨g1, hg1, h⟩ := (bind_eq_ok _ _ _).mp h
  have hg1v := is_gpr_ok hg1
  by_cases hgf1 : g1 = true
  case neg => rw [if_neg hgf1] at h; nofalse
  rw [if_pos hgf1] at h
  have hd1 : dst1.val < 32 := by rw [hg1v] at hgf1; simpa using hgf1
  obtain ⟨p0, hp0, h⟩ := (bind_eq_ok _ _ _).mp h
  have hp0v := pinned_ok ar hp0
  by_cases hpt : p0 = true
  case pos => rw [if_pos hpt] at h; nofalse
  rw [if_neg hpt] at h
  have hpd0 : pinnedB arch dst.val = false := by rw [hp0v] at hpt; simpa using hpt
  obtain ⟨p1, hp1, h⟩ := (bind_eq_ok _ _ _).mp h
  have hp1v := pinned_ok ar hp1
  by_cases hpt1 : p1 = true
  case pos => rw [if_pos hpt1] at h; nofalse
  rw [if_neg hpt1] at h
  have hpd1 : pinnedB arch dst1.val = false := by rw [hp1v] at hpt1; simpa using hpt1
  obtain ⟨c0, hc0, h⟩ := (bind_eq_ok _ _ _).mp h
  have hc0v := contains_u8_ok hc0
  simp only [BeamcProofs.Ssa.deref_val] at hc0v
  by_cases hct : c0 = true
  case pos => rw [if_pos hct] at h; nofalse
  rw [if_neg hct] at h
  have hcd0 : dst.val ∉ arch.cArgs := by rw [hc0v] at hct; rw [hca]; simpa using hct
  obtain ⟨c1, hc1, h⟩ := (bind_eq_ok _ _ _).mp h
  have hc1v := contains_u8_ok hc1
  simp only [BeamcProofs.Ssa.deref_val] at hc1v
  by_cases hct1 : c1 = true
  case pos => rw [if_pos hct1] at h; nofalse
  rw [if_neg hct1] at h
  have hcd1 : dst1.val ∉ arch.cArgs := by rw [hc1v] at hct1; rw [hca]; simpa using hct1
  have hd : dst ≠ dst1 := by
    intro q; rw [q] at h; simp at h
  subst s2 s3 s4 s5 s6
  have e5' : x.mf.ops.val[labelPos (absFx x arch).labels l3.val + 1]? =
      some (mach.MachOp.GrowStack gs) := by rw [← hkcl, ← hkc1v, ← hiv]; exact e5
  have e6' : x.mf.ops.val[labelPos (absFx x arch).labels l3.val + 2]? =
      some (mach.MachOp.Jmp gl) := by rw [← hkcl, ← hkc1v, ← hi1v]; exact e6
  have hkv' : labelPos (absFx x arch).labels l3.val ≠ NONE := by rw [← hkcl]; exact hkv
  have hT0 : 0 ≤ (-(off.bv.signExtend 64)).toInt := by rw [hT]; exact hn0
  apply probeOk_iff.mpr
  refine ⟨dst, base, off, dst1, base1, off1, dst, dst1, l3, l4, e0, e1, e2, e3, e4, ?_⟩
  simp only [absFx_ops, absFx_frame, absFx_arch, e5', jmpToAt, e6', hgl, hkv', hT0, hfv, hlv,
    hd0, hd1, hpd0, hpd1, hcd0, hcd1, hd, hoffv, hsp, hctx, hbv, hb1v, hgs, ne_eq,
    not_false_eq_true, decide_true, decide_false, Bool.not_false, Bool.and_true, Bool.true_and]

/-- **`entry_cert` accepting**: the mirror's `entryCert` holds. -/
theorem entry_cert_true (ar : ArchRel x.a arch)
    (h : mach_verify.cert.entry_cert x = .ok true) : entryCert (absFx x arch) = true := by
  unfold mach_verify.cert.entry_cert at h
  simp only [lift, bind_ok] at h
  unfold entryCert
  by_cases hg : x.frame ≤ UScalar.cast .U64 abi_names.native_thunk.LEAF_MAX_FRAME_NO_GROW
  · rw [if_pos hg] at h
    obtain ⟨b0, hb0, h⟩ := (bind_eq_ok _ _ _).mp h
    by_cases ht : b0 = true
    · subst ht
      have e0 : true = entryBody (absFx x arch) 0 := entry_body_ok ar (entry_body_small hb0) hb0
      have hgv : x.frame.val ≤ leafFrameMax := by
        rw [← leaf_frame_max_val]; exact (UScalar.le_equiv _ _).mp hg
      rw [← e0]; simp [hgv]
    · rw [if_neg ht] at h
      obtain ⟨p, hp, h⟩ := (bind_eq_ok _ _ _).mp h
      by_cases hpt : p = true
      · rw [if_pos hpt] at h
        rw [hpt] at hp
        have e5 : true = entryBody (absFx x arch) 5 := entry_body_ok ar (entry_body_small h) h
        rw [probe_ok_true ar hp, ← e5]; simp
      · rw [if_neg hpt] at h; nofalse
  · rw [if_neg hg] at h
    obtain ⟨p, hp, h⟩ := (bind_eq_ok _ _ _).mp h
    by_cases hpt : p = true
    · rw [if_pos hpt] at h
      rw [hpt] at hp
      have e5 : true = entryBody (absFx x arch) 5 := entry_body_ok ar (entry_body_small h) h
      rw [probe_ok_true ar hp, ← e5]; simp
    · rw [if_neg hpt] at h; nofalse

end BeamcProofs.Sim.F0.CertBridge
