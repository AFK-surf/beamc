/-
AArch64 `mov_imm`: materialising a 64-bit immediate never fails and the emitted instructions
(`movz` / `movn` of one halfword, `orr Xd, xzr, #bitmask`, or `movz`/`movn` + `movk`*) leave
exactly the requested value in the destination register, for every immediate; and the
large-offset branches of `load`/`store` (GPR and FP) that materialise the offset in `x16`.
-/
import BeamcProofs.EncodeAArch64.Emitter
import BeamcProofs.EncodeAArch64.Bitmask

open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace BeamcProofs.A64

open beamc_core BeamcProofs

/-- Halfword `h` (bits `16h .. 16h+15`) of a 64-bit value, as a natural number. -/
def hwN (x : Nat) (h : Nat) : Nat := x / 2 ^ (16 * h) % 65536

/-- Number of halfwords among `0 .. n-1` of `x` equal to `v`. -/
def cnt (x v : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => cnt x v n + if hwN x n = v then 1 else 0

theorem loop0_step (imm : Std.U64) (z o h : Std.I32) :
    encode.aarch64.A64Emitter.mov_imm_loop0 imm z o h =
      (do
        let r ← encode.aarch64.A64Emitter.mov_imm_loop0.body imm z o h
        match r with
        | ControlFlow.cont x => encode.aarch64.A64Emitter.mov_imm_loop0 imm x.1 x.2.1 x.2.2
        | ControlFlow.done x => ok x) := by
  unfold encode.aarch64.A64Emitter.mov_imm_loop0
  rw [loop]
  congr 1
  funext r
  rcases r with x | x
  · rfl
  · rfl

/-! ## Halfwords -/

/-- Halfword `h` of a 64-bit value. -/
def hwB (x : BitVec 64) (h : Nat) : BitVec 16 := x.extractLsb' (16 * h) 16

theorem hwB_toNat (x : BitVec 64) (h : Nat) : (hwB x h).toNat = hwN x.toNat h := by
  simp [hwB, hwN, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem eq_of_hwB {x y : BitVec 64} (H : ∀ h < 4, hwB x h = hwB y h) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have := congrArg (fun b : BitVec 16 => b.getLsbD (j % 16)) (H (j / 16) (by omega))
  simp only [hwB, BitVec.getLsbD_extractLsb'] at this
  rw [show 16 * (j / 16) + j % 16 = j by omega] at this
  simpa [show j % 16 < 16 by omega] using this

theorem hwB_not (x : BitVec 64) (h : Nat) (hh : h < 4) : hwB (~~~x) h = ~~~hwB x h := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [hwB, BitVec.getLsbD_extractLsb', hj]; omega

theorem movz_hw (i : BitVec 16) (s h : Nat) (hs : s < 4) (hh : h < 4) :
    hwB (i.setWidth 64 <<< (16 * s)) h = if h = s then i else 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [hwB, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  have h64 : 16 * h + j < 64 := by omega
  split
  · subst_vars; simp [hj, h64, show j < 64 by omega]
  · simp [hj, h64]; intro _ _; rw [BitVec.getLsbD_of_ge _ _ (by omega)]

theorem movn_hw (i : BitVec 16) (s h : Nat) (hs : s < 4) (hh : h < 4) :
    hwB (~~~(i.setWidth 64 <<< (16 * s))) h = if h = s then ~~~i else BitVec.allOnes 16 := by
  rw [hwB_not _ _ hh, movz_hw i s h hs hh]; split <;> simp

theorem ffff_bit (k : Nat) : (0xFFFF#64).getLsbD k = decide (k < 16) := by
  by_cases hk : k < 64
  · interval_cases k <;> rfl
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp; omega

theorem movk_hw (x : BitVec 64) (i : BitVec 16) (s h : Nat) (hs : s < 4) (hh : h < 4) :
    hwB ((x &&& ~~~(0xFFFF#64 <<< (16 * s))) ||| (i.setWidth 64 <<< (16 * s))) h =
      if h = s then i else hwB x h := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [hwB, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  have h64 : 16 * h + j < 64 := by omega
  split
  · subst_vars; simp [hj, h64, ffff_bit, show j < 64 by omega]
  · simp only [hj, decide_true, Bool.true_and, ffff_bit]
    have e2 : (16 * h + j < 16 * s) ∨ 16 * h + j - 16 * s ≥ 16 := by omega
    rcases e2 with e2 | e2
    · simp [e2, h64, hj]
    · rw [BitVec.getLsbD_of_ge i _ (by omega)]
      simp [h64, hj]
      intro _; exact Or.inr e2

/-! ## The halfword computation `(imm >> (16*h)) & 0xFFFF` -/

/-- `(imm >> (16*n)) & 0xFFFF`. -/
def partOf (imm : Std.U64) (n : Nat) : Std.U64 := (⟨imm.bv >>> (16 * n)⟩ : Std.U64) &&& 65535#u64

theorem partOf_val (imm : Std.U64) (n : Nat) : (partOf imm n).val = hwN imm.val n := by
  rw [partOf, UScalar.val_and, show (65535#u64 : Std.U64).val = 2 ^ 16 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  show (imm.bv >>> (16 * n)).toNat % 2 ^ 16 = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hwN]; rfl

theorem partOf_lt (imm : Std.U64) (n : Nat) : (partOf imm n).val < 65536 := by
  rw [partOf_val, hwN]; omega

theorem partOf_hw (imm : Std.U64) (n : Nat) : (partOf imm n).bv.setWidth 16 = hwB imm.bv n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, hwB_toNat]
  show (partOf imm n).val % 2 ^ 16 = hwN imm.val n
  rw [partOf_val]
  rw [Nat.mod_eq_of_lt (by rw [hwN]; omega)]

theorem partOf_eq (imm v : Std.U64) (n : Nat) : partOf imm n = v ↔ hwN imm.val n = v.val := by
  rw [UScalar.eq_equiv, partOf_val]

theorem part_bind_i {α} (imm : Std.U64) (h : Std.I32) (h0 : 0 ≤ h.val) (h4 : h.val < 4)
    (f : Std.U64 → Result α) :
    (do
        let i ← 16#i32 * h
        let i1 ← imm >>> i
        let part ← lift (i1 &&& 65535#u64)
        f part) = f (partOf imm h.toNat) := by
  obtain ⟨m, hm, vm⟩ := imul_ok (16#i32 : Std.I32) h (by simp [I32.min_eq]; omega)
    (by simp [I32.max_eq]; omega)
  have m0 : 0 ≤ m.val := by rw [vm]; simp; omega
  rw [hm, bind_ok, ushr_ok _ _ m0 (by simp [IScalar.toNat] at *; omega), bind_ok]
  simp only [lift, bind_ok, partOf]
  congr 4
  simp [IScalar.toNat] at *; omega

theorem part_bind_u {α} (imm : Std.U64) (c : Std.U32) (hc : c.val < 4)
    (f : Std.U64 → Result α) :
    (do
        let i ← 16#u32 * c
        let i1 ← imm >>> i
        let i2 ← lift (i1 &&& 65535#u64)
        f i2) = f (partOf imm c.val) := by
  obtain ⟨m, hm, vm⟩ := umul_ok (16#u32 : Std.U32) c (by
    simp [U32.max_eq]; omega)
  rw [hm, bind_ok, ushr_u_ok _ _ (by simp at vm; simp; omega), bind_ok]
  simp only [lift, bind_ok, partOf]
  congr 4

/-! ## Counting the all-zero / all-one halfwords -/

theorem cond_inc (c : Prop) [Decidable c] (z : Std.I32) (hz : 0 ≤ z.val) (hz' : z.val < 8) :
    ∃ z' : Std.I32, (if c then z + 1#i32 else ok z) = ok z' ∧
      z'.val = z.val + (if c then 1 else 0) := by
  split
  · obtain ⟨z', h1, h2⟩ := iadd_ok z (1#i32 : Std.I32) (by
      simp [IScalar.inBounds, I32.min_eq, I32.max_eq]; omega)
    exact ⟨z', h1, by rw [h2]; simp⟩
  · exact ⟨z, rfl, by simp⟩

theorem cnt_le (x v n : Nat) : cnt x v n ≤ n := by
  induction n with
  | zero => simp [cnt]
  | succ n ih => simp only [cnt]; split <;> omega

theorem loop0_spec (imm : Std.U64) : ∀ n (z o h : Std.I32) (k : Nat), h.val = k → k + n = 4 →
    z.val = cnt imm.val 0 k → o.val = cnt imm.val 65535 k →
    ∃ z' o' : Std.I32, encode.aarch64.A64Emitter.mov_imm_loop0 imm z o h = ok (z', o') ∧
      z'.val = cnt imm.val 0 4 ∧ o'.val = cnt imm.val 65535 4
  | 0, z, o, h, k, hk, hn, hz, ho => by
    rw [loop0_step]
    have : ¬ (h < 4#i32) := by
      show ¬ (h.val < (4#i32 : Std.I32).val); simp; omega
    simp only [encode.aarch64.A64Emitter.mov_imm_loop0.body, this, ite_false, bind_ok]
    exact ⟨z, o, rfl, by rw [hz, show k = 4 by omega], by rw [ho, show k = 4 by omega]⟩
  | n + 1, z, o, h, k, hk, hn, hz, ho => by
    rw [loop0_step]
    have hlt : h < 4#i32 := by show h.val < (4#i32 : Std.I32).val; simp; omega
    simp only [encode.aarch64.A64Emitter.mov_imm_loop0.body, hlt, ite_true]
    rw [part_bind_i imm h (by omega) (by omega)]
    have hkn : h.toNat = k := by simp [IScalar.toNat, hk]
    have cz := cnt_le imm.val 0 k
    have co := cnt_le imm.val 65535 k
    obtain ⟨z', ez, vz⟩ := cond_inc (partOf imm h.toNat = 0#u64) z (by omega) (by omega)
    obtain ⟨o', eo, vo⟩ := cond_inc (partOf imm h.toNat = 65535#u64) o (by omega) (by omega)
    obtain ⟨h', eh, vh⟩ := iadd_ok h (1#i32 : Std.I32) (by
      simp [IScalar.inBounds, I32.min_eq, I32.max_eq]; omega)
    rw [ez, bind_ok, eo, bind_ok, eh, bind_ok, bind_ok]
    apply loop0_spec imm n z' o' h' (k + 1) (by rw [vh]; simp [hk]) (by omega)
    · by_cases q : hwN imm.val k = 0 <;> simp [vz, hz, hkn, cnt, partOf_eq, q]
    · by_cases q : hwN imm.val k = 65535 <;> simp [vo, ho, hkn, cnt, partOf_eq, q]

/-! ## `last_hw_not`: the highest halfword (from 3 down) not equal to `v`, or 0 -/

theorem lhn_step (imm v : Std.U64) (hw : Std.U32) :
    encode.aarch64.last_hw_not_loop imm v hw =
      (do
        let r ← encode.aarch64.last_hw_not_loop.body imm v hw
        match r with
        | ControlFlow.cont x => encode.aarch64.last_hw_not_loop imm v x
        | ControlFlow.done x => ok x) := by
  unfold encode.aarch64.last_hw_not_loop
  rw [loop]
  congr 1
  funext r
  rcases r with x | x
  · rfl
  · rfl

theorem lhn_spec (imm v : Std.U64) : ∀ k (hw : Std.U32), hw.val = k → k ≤ 3 →
    (∀ h, k < h → h < 4 → hwN imm.val h = v.val) →
    ∃ c : Std.U32, encode.aarch64.last_hw_not_loop imm v hw = ok c ∧ c.val ≤ k ∧
      (∀ h, c.val < h → h < 4 → hwN imm.val h = v.val) ∧ (c.val = 0 ∨ hwN imm.val c.val ≠ v.val)
  | 0, hw, hk, _, habove => by
    rw [lhn_step]
    have : ¬ (hw > 0#u32) := by show ¬ ((0#u32 : Std.U32).val < hw.val); simp; omega
    simp only [encode.aarch64.last_hw_not_loop.body, this, ite_false, bind_ok]
    exact ⟨hw, rfl, by omega, by rw [hk]; exact habove, Or.inl hk⟩
  | k + 1, hw, hk, hk3, habove => by
    rw [lhn_step]
    have hgt : hw > 0#u32 := by show (0#u32 : Std.U32).val < hw.val; simp; omega
    simp only [encode.aarch64.last_hw_not_loop.body, hgt, ite_true]
    rw [part_bind_u imm hw (by omega)]
    by_cases he : partOf imm hw.val = v
    · obtain ⟨h1, e1, v1⟩ := usub_ok hw (1#u32 : Std.U32) (by simp; omega)
      simp only [he, if_true, e1, bind_ok]
      obtain ⟨c, ec, c1, c2, c3⟩ := lhn_spec imm v k h1 (by simp at v1; omega) (by omega)
        (fun h a b => by
          rcases Nat.lt_or_ge (k + 1) h with q | q
          · exact habove h q b
          · rw [partOf_eq] at he; rw [show h = k + 1 by omega, ← hk]; exact he)
      exact ⟨c, ec, by omega, c2, c3⟩
    · simp only [he, ite_false, bind_ok]
      exact ⟨hw, rfl, by omega, by rw [hk]; exact habove, Or.inr (by rwa [partOf_eq] at he)⟩

theorem lhn_ok (imm v : Std.U64) :
    ∃ c : Std.U32, encode.aarch64.last_hw_not imm v = ok c ∧ c.val < 4 ∧
      (∀ h, c.val < h → h < 4 → hwN imm.val h = v.val) ∧ (c.val = 0 ∨ hwN imm.val c.val ≠ v.val) := by
  obtain ⟨c, ec, c1, c2, c3⟩ := lhn_spec imm v 3 3#u32 rfl (by omega) (fun h a b => by omega)
  exact ⟨c, ec, by omega, c2, c3⟩

/-- With at most one halfword different from `v`, the one `last_hw_not` returns is the only
candidate: every other halfword equals `v`. -/
theorem others_eq (x v c : Nat) (hc : c < 4) (hcnt : 3 ≤ cnt x v 4)
    (habove : ∀ h, c < h → h < 4 → hwN x h = v) (hstop : c = 0 ∨ hwN x c ≠ v) :
    ∀ h < 4, h ≠ c → hwN x h = v := by
  intro h hh hne
  simp only [cnt] at hcnt
  have a1 := habove 1; have a2 := habove 2; have a3 := habove 3
  interval_cases c <;> interval_cases h <;> simp_all <;> split_ifs at hcnt <;> omega

/-! ## Semantics of the emitted instructions -/

/-- Effect on `Xd` (previous value `x`) of the instructions `mov_imm` emits: Arm `MOVZ`,
`MOVN`, `MOVK` (`opc` 2 / 0 / 3) and `ORR Xd, XZR, #bitmask` (Arm `DecodeBitMasks`). -/
def MovStep (x : BitVec 64) : Inst → BitVec 64 → Prop
  | .movWide opc _ imm hw, y =>
      (opc = 2 ∧ y = imm.setWidth 64 <<< (16 * hw.toNat)) ∨
      (opc = 0 ∧ y = ~~~(imm.setWidth 64 <<< (16 * hw.toNat))) ∨
      (opc = 3 ∧ y = (x &&& ~~~(0xFFFF#64 <<< (16 * hw.toNat))) |||
        (imm.setWidth 64 <<< (16 * hw.toNat)))
  | .logicImm opc _ rn bm, y => opc = 1 ∧ rn = 31 ∧ ArmBitMask bm.toNat y
  | _, _ => False

/-- Running a sequence of such instructions from `Xd = x` leaves `Xd = y`. -/
def MovRun : BitVec 64 → List Inst → BitVec 64 → Prop
  | x, [], y => y = x
  | x, i :: is, y => ∃ z, MovStep x i z ∧ MovRun z is y

/-- Destination register of a `movWide` / `logicImm` instruction. -/
def instRd : Inst → Option Reg
  | .movWide _ rd _ _ => some rd
  | .logicImm _ rd _ _ => some rd
  | _ => none

theorem armBitMask_unique {bm : Nat} {v w : BitVec 64} (hv : ArmBitMask bm v)
    (hw : ArmBitMask bm w) : v = w := by
  obtain ⟨l1, _, _, b1, c1, _, f1⟩ := hv
  obtain ⟨l2, _, _, b2, c2, _, f2⟩ := hw
  have hl : l1 = l2 := by
    rcases Nat.lt_trichotomy l1 l2 with h | h | h
    · have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show l1 + 1 ≤ l2 by omega); omega
    · exact h
    · have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show l2 + 1 ≤ l1 by omega); omega
  subst hl
  apply BitVec.eq_of_getLsbD_eq; intro j hj; rw [f1 j hj, f2 j hj]

theorem movStep_det {x : BitVec 64} {i : Inst} {y z : BitVec 64} (hy : MovStep x i y)
    (hz : MovStep x i z) : y = z := by
  cases i <;> simp only [MovStep] at hy hz
  case movWide opc rd imm hw =>
    rcases hy with ⟨o1, rfl⟩ | ⟨o1, rfl⟩ | ⟨o1, rfl⟩ <;>
    rcases hz with ⟨o2, rfl⟩ | ⟨o2, rfl⟩ | ⟨o2, rfl⟩ <;> subst o1 <;> first | rfl | (cases o2)
  case logicImm => exact armBitMask_unique hy.2.2 hz.2.2

theorem movRun_det : ∀ {x : BitVec 64} {is : List Inst} {y z : BitVec 64},
    MovRun x is y → MovRun x is z → y = z
  | _, [], _, _, hy, hz => by simp only [MovRun] at hy hz; rw [hy, hz]
  | _, _ :: _, _, _, hy, hz => by
    obtain ⟨a, ha, ra⟩ := hy
    obtain ⟨b, hb, rb⟩ := hz
    rw [movStep_det ha hb] at ra
    exact movRun_det ra rb

theorem movRun_snoc : ∀ {x : BitVec 64} {is : List Inst} {y z : BitVec 64} {i : Inst},
    MovRun x is y → MovStep y i z → MovRun x (is ++ [i]) z
  | _, [], _, _, _, hy, hs => by simp only [MovRun] at hy; subst hy; exact ⟨_, hs, rfl⟩
  | _, _ :: _, _, _, _, hy, hs => by
    obtain ⟨a, ha, ra⟩ := hy
    exact ⟨a, ha, movRun_snoc ra hs⟩

/-! ## The `movz`/`movn` + `movk`* loop -/

theorem loop1_step (d : Std.U8) (imm : Std.U64) (inv : Bool) (skip : Std.U64)
    (e : encode.aarch64.A64Emitter) (first : Bool) (hw : Std.I32) :
    encode.aarch64.A64Emitter.mov_imm_loop1 e d imm inv skip first hw =
      (do
        let r ← encode.aarch64.A64Emitter.mov_imm_loop1.body d imm inv skip e first hw
        match r with
        | ControlFlow.cont x => encode.aarch64.A64Emitter.mov_imm_loop1 x.1 d imm inv skip x.2.1 x.2.2
        | ControlFlow.done x => ok x) := by
  unfold encode.aarch64.A64Emitter.mov_imm_loop1
  rw [loop]
  congr 1
  funext r
  rcases r with x | x
  · rfl
  · rfl

theorem hcast_u32_bv' (x : Std.I32) : U32.bv (IScalar.hcast .U32 x) = x.bv := by
  simp only [IScalar.hcast]; exact BitVec.signExtend_eq x.bv

theorem hcast_val (x : Std.I32) (k : Nat) (h : x.val = k) (hk : k < 4) :
    (IScalar.hcast .U32 x).val = k := by
  show (U32.bv (IScalar.hcast .U32 x)).toNat = k
  rw [hcast_u32_bv']
  have : x.bv.toInt = k := by rw [← h]; rfl
  have c := BitVec.toInt_eq_toNat_cond x.bv
  have b := x.bv.isLt
  split at c <;> omega

theorem flat_len (ws : List (BitVec 32)) : ((ws.map le32).flatten).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [le32] at *; omega

theorem cast16 (p : Std.U64) : (UScalar.cast .U32 p).bv.setWidth 16 = p.bv.setWidth 16 := by
  rw [UScalar.cast_bv_eq]; simp

theorem cast16_not (p : Std.U64) :
    (UScalar.cast .U32 (~~~p &&& 65535#u64)).bv.setWidth 16 = ~~~(p.bv.setWidth 16) := by
  rw [cast16]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [UScalar.bv_and, UScalar.bv_not, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    BitVec.getLsbD_not]
  have : (65535#u64 : Std.U64).bv = 0xFFFF#64 := rfl
  rw [this, ffff_bit]; simp [hj]; omega

theorem hwB_of_hwN (x : BitVec 64) (h v : Nat) (hv : v < 65536) (e : hwN x.toNat h = v) :
    hwB x h = BitVec.ofNat 16 v := by
  apply BitVec.eq_of_toNat_eq; rw [hwB_toNat, e]; simp; omega

theorem hw2_toNat (hw : Std.I32) (k : Nat) (hk : hw.val = k) (hk4 : k < 4) :
    ((IScalar.hcast .U32 hw).bv.setWidth 2).toNat = k := by
  rw [BitVec.toNat_setWidth]
  show (IScalar.hcast .U32 hw).val % 2 ^ 2 = k
  rw [hcast_val hw k hk hk4]; omega

theorem flat_snoc (ws : List (BitVec 32)) (w : BitVec 32) :
    ((ws ++ [w]).map le32).flatten = (ws.map le32).flatten ++ le32 w := by simp

theorem rd_snoc (insts : List Inst) (i : Inst) (r : Reg) (hr : ∀ i ∈ insts, instRd i = some r)
    (hi : instRd i = some r) : ∀ j ∈ insts ++ [i], instRd j = some r := by
  intro j hj; simp only [List.mem_append, List.mem_singleton] at hj
  rcases hj with hj | rfl
  · exact hr j hj
  · exact hi

/-- Loop invariant of the `movz`/`movn` + `movk`* loop after halfwords `0 .. k-1`: either no
instruction yet and all those halfwords are `skip`, or the emitted instructions leave a value
whose halfwords below `k` are those of `imm` and the others `skip`. -/
theorem loop1_spec (d : Std.U8) (imm : Std.U64) (inv : Bool) (skip : Std.U64)
    (hskip : skip = if inv then 65535#u64 else 0#u64) (e0 : encode.aarch64.A64Emitter)
    (hb : e0.buf.val.length + 16 ≤ U32.max) :
    ∀ n (e : encode.aarch64.A64Emitter) (first : Bool) (hw : Std.I32) (k : Nat)
      (ws : List (BitVec 32)) (insts : List Inst),
      hw.val = k → k + n = 4 → e.buf.val = e0.buf.val ++ (ws.map le32).flatten → ws.length ≤ k →
      ws.map decodeA64 = insts.map some → (∀ i ∈ insts, instRd i = some (d.bv.setWidth 5)) →
      (first = true → insts = [] ∧ ∀ h < k, hwN imm.val h = skip.val) →
      (first = false → ∃ y, (∀ x0, MovRun x0 insts y) ∧
        ∀ h < 4, hwB y h = if h < k then hwB imm.bv h else skip.bv.setWidth 16) →
      ∃ (e' : encode.aarch64.A64Emitter) (fin : Bool) (ws' : List (BitVec 32)) (insts' : List Inst),
        encode.aarch64.A64Emitter.mov_imm_loop1 e d imm inv skip first hw = ok e' ∧
        e'.buf.val = e0.buf.val ++ (ws'.map le32).flatten ∧ ws'.length ≤ 4 ∧
        ws'.map decodeA64 = insts'.map some ∧ (∀ i ∈ insts', instRd i = some (d.bv.setWidth 5)) ∧
        (fin = true → ∀ h < 4, hwN imm.val h = skip.val) ∧
        (fin = false → ∃ y, (∀ x0, MovRun x0 insts' y) ∧ ∀ h < 4, hwB y h = hwB imm.bv h)
  | 0, e, first, hw, k, ws, insts, hk, hn, he, hl, hd, hr, hT, hF => by
    rw [loop1_step]
    have : ¬ (hw < 4#i32) := by show ¬ (hw.val < (4#i32 : Std.I32).val); simp; omega
    simp only [encode.aarch64.A64Emitter.mov_imm_loop1.body, this, ite_false, bind_ok]
    refine ⟨e, first, ws, insts, rfl, he, by omega, hd, hr,
      fun hf h hh => (hT hf).2 h (by omega), fun hf => ?_⟩
    obtain ⟨y, hy, hh⟩ := hF hf
    exact ⟨y, hy, fun h hh' => by rw [hh h hh']; simp [show h < k by omega]⟩
  | n + 1, e, first, hw, k, ws, insts, hk, hn, he, hl, hd, hr, hT, hF => by
    rw [loop1_step]
    have hlt : hw < 4#i32 := by show hw.val < (4#i32 : Std.I32).val; simp; omega
    simp only [encode.aarch64.A64Emitter.mov_imm_loop1.body, hlt, ite_true]
    rw [part_bind_i imm hw (by omega) (by omega)]
    have hkn : hw.toNat = k := by simp [IScalar.toNat, hk]
    simp only [hkn]
    obtain ⟨h', eh, vh⟩ := iadd_ok hw (1#i32 : Std.I32) (by
      simp [IScalar.inBounds, I32.min_eq, I32.max_eq]; omega)
    have vh' : h'.val = (k + 1 : Nat) := by rw [vh, hk]; simp
    have hbuf : e.buf.val.length + 4 ≤ U32.max := by
      rw [he, List.length_append, flat_len]; omega
    have hk4 : k < 4 := by omega
    have hpk := partOf_hw imm k
    by_cases hps : partOf imm k = skip
    · simp only [hps, bne_self_eq_false, Bool.false_eq_true, ite_false, bind_ok, eh]
      simp only [uncurry_apply_pair, bind_ok]
      apply loop1_spec d imm inv skip hskip e0 hb n e first h' (k + 1) ws insts vh' (by omega)
        he (by omega) hd hr
      · intro hf
        obtain ⟨a, c⟩ := hT hf
        refine ⟨a, fun h hh => ?_⟩
        rcases Nat.lt_or_ge h k with q | q
        · exact c h q
        · rw [show h = k by omega, ← partOf_val, hps]
      · intro hf
        obtain ⟨y, hy, hh⟩ := hF hf
        refine ⟨y, hy, fun h hh4 => ?_⟩
        rw [hh h hh4]
        rcases Nat.lt_trichotomy h k with q | q | q
        · simp [q, show h < k + 1 by omega]
        · subst q; simp only [Nat.lt_irrefl, ite_false, show h < h + 1 by omega, ite_true]
          rw [← hpk, hps]
        · simp [show ¬ h < k by omega, show ¬ h < k + 1 by omega]
    · have hne : (partOf imm k != skip) = true := by simpa [bne_iff_ne] using hps
      simp only [hne, ite_true]
      have hc4 : (IScalar.hcast .U32 hw).val < 4 := by rw [hcast_val hw k hk hk4]; exact hk4
      have h2 := hw2_toNat hw k hk hk4
      cases first
      · -- `movk` of halfword `k`
        simp only [Bool.false_eq_true, ite_false]
        obtain ⟨w, hw1, hdw⟩ := movk_spec d (UScalar.cast .U32 (partOf imm k))
          (IScalar.hcast .U32 hw) hc4
        obtain ⟨e', he', hb'⟩ := w_spec e w hbuf
        simp only [lift, bind_ok, hw1, he', eh]
        simp only [uncurry_apply_pair, bind_ok]
        obtain ⟨y, hy, hh⟩ := hF rfl
        apply loop1_spec d imm inv skip hskip e0 hb n e' false h' (k + 1) (ws ++ [w.bv])
          (insts ++ [.movWide 3 (d.bv.setWidth 5)
            ((UScalar.cast .U32 (partOf imm k)).bv.setWidth 16) ((IScalar.hcast .U32 hw).bv.setWidth 2)]) vh' (by omega) (by rw [hb', he, flat_snoc, List.append_assoc])
          (by simp; omega) (by simp [hd, hdw]) (rd_snoc _ _ _ hr rfl) (fun h => by simp at h)
        intro _
        refine ⟨_, fun x0 => movRun_snoc (hy x0) (Or.inr (Or.inr ⟨rfl, rfl⟩)), fun h hh4 => ?_⟩
        rw [h2, movk_hw _ _ _ _ hk4 hh4, cast16, hpk]
        rcases Nat.lt_trichotomy h k with q | q | q
        · simp [q, show h ≠ k by omega, show h < k + 1 by omega, hh h hh4]
        · subst q; simp
        · simp [show h ≠ k by omega, show ¬ h < k by omega, show ¬ h < k + 1 by omega, hh h hh4]
      · obtain ⟨hi0, hall⟩ := hT rfl
        subst hi0
        have hws : ws = [] := by
          cases ws with
          | nil => rfl
          | cons _ _ => simp at hd
        subst hws
        simp only [ite_true]
        cases inv
        · -- `movz` of the first non-zero halfword
          simp only [Bool.false_eq_true, ite_false] at hskip ⊢
          subst hskip
          obtain ⟨w, hw1, hdw⟩ := movz_spec d (UScalar.cast .U32 (partOf imm k))
            (IScalar.hcast .U32 hw) hc4
          obtain ⟨e', he', hb'⟩ := w_spec e w hbuf
          simp only [lift, bind_ok, hw1, he', eh]
          simp only [uncurry_apply_pair, bind_ok]
          apply loop1_spec d imm false _ rfl e0 hb n e' false h' (k + 1) [w.bv]
            [.movWide 2 (d.bv.setWidth 5) ((UScalar.cast .U32 (partOf imm k)).bv.setWidth 16)
              ((IScalar.hcast .U32 hw).bv.setWidth 2)] vh' (by omega) (by rw [hb', he]; simp) (by simp) (by simp [hdw])
            (rd_snoc [] _ _ (by simp) rfl) (fun h => by simp at h)
          intro _
          refine ⟨_, fun x0 => ⟨_, Or.inl ⟨rfl, rfl⟩, rfl⟩, fun h hh4 => ?_⟩
          rw [h2, movz_hw _ _ _ hk4 hh4, cast16, hpk]
          rcases Nat.lt_trichotomy h k with q | q | q
          · simp only [show h ≠ k by omega, ite_false, show h < k + 1 by omega, ite_true]
            rw [hwB_of_hwN _ _ _ (by decide) (hall h q)]; rfl
          · subst q; simp
          · simp only [show h ≠ k by omega, ite_false, show ¬ h < k + 1 by omega]; rfl
        · -- `movn` of the first non-all-ones halfword
          simp only [ite_true] at hskip ⊢
          subst hskip
          obtain ⟨w, hw1, hdw⟩ := movn_spec d (UScalar.cast .U32 (~~~(partOf imm k) &&& 65535#u64))
            (IScalar.hcast .U32 hw) hc4
          obtain ⟨e', he', hb'⟩ := w_spec e w hbuf
          simp only [lift, bind_ok, hw1, he', eh]
          simp only [uncurry_apply_pair, bind_ok]
          apply loop1_spec d imm true _ rfl e0 hb n e' false h' (k + 1) [w.bv]
            [.movWide 0 (d.bv.setWidth 5)
              ((UScalar.cast .U32 (~~~(partOf imm k) &&& 65535#u64)).bv.setWidth 16) ((IScalar.hcast .U32 hw).bv.setWidth 2)] vh' (by omega) (by rw [hb', he]; simp) (by simp) (by simp [hdw])
            (rd_snoc [] _ _ (by simp) rfl) (fun h => by simp at h)
          intro _
          refine ⟨_, fun x0 => ⟨_, Or.inr (Or.inl ⟨rfl, rfl⟩), rfl⟩, fun h hh4 => ?_⟩
          rw [h2, movn_hw _ _ _ hk4 hh4, cast16_not, hpk]
          rcases Nat.lt_trichotomy h k with q | q | q
          · simp only [show h ≠ k by omega, ite_false, show h < k + 1 by omega, ite_true]
            rw [hwB_of_hwN _ _ _ (by decide) (hall h q)]; rfl
          · subst q; simp
          · simp only [show h ≠ k by omega, ite_false, show ¬ h < k + 1 by omega]; rfl

/-! ## `mov_imm` -/

theorem cnt_all (x v : Nat) (H : ∀ h < 4, hwN x h = v) : cnt x v 4 = 4 := by
  simp [cnt, H 0 (by omega), H 1 (by omega), H 2 (by omega), H 3 (by omega)]

theorem u32_hw2 (c : Std.U32) (hc : c.val < 4) : (c.bv.setWidth 2).toNat = c.val := by
  rw [BitVec.toNat_setWidth]; show c.val % 2 ^ 2 = c.val; omega

/-- Loop-free view of the final `movz`/`movn` + `movk`* loop of `mov_imm`. -/
theorem mov_imm_loop1_ok (e : encode.aarch64.A64Emitter) (d : Std.U8) (imm : Std.U64)
    (inv : Bool) (skip : Std.U64) (hskip : skip = if inv then 65535#u64 else 0#u64)
    (hb : e.buf.val.length + 16 ≤ U32.max)
    (hnot : ¬ ∀ h < 4, hwN imm.val h = skip.val) :
    ∃ (e' : encode.aarch64.A64Emitter) (ws : List (BitVec 32)) (insts : List Inst),
      encode.aarch64.A64Emitter.mov_imm_loop1 e d imm inv skip true 0#i32 = ok e' ∧
      e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length ≤ 4 ∧
      ws.map decodeA64 = insts.map some ∧ (∀ i ∈ insts, instRd i = some (d.bv.setWidth 5)) ∧
      ∀ x0, MovRun x0 insts imm.bv := by
  obtain ⟨e', fin, ws, insts, h1, h2, h3, h4, h5, h6, h7⟩ :=
    loop1_spec d imm inv skip hskip e hb 4 e true 0#i32 0 [] [] rfl rfl (by simp) (by simp) rfl
      (by simp) (fun _ => ⟨rfl, fun h hh => absurd hh (by omega)⟩) (fun h => absurd h (by simp))
  refine ⟨e', ws, insts, h1, h2, h3, h4, h5, ?_⟩
  cases fin
  · obtain ⟨y, hy, hh⟩ := h7 rfl
    have : y = imm.bv := eq_of_hwB hh
    subst this; exact hy
  · exact absurd (h6 rfl) hnot

/-- **`mov_imm` (full semantics).** Materialising any 64-bit immediate never fails (while the
code buffer has room for four more words): it appends at most four instruction words, which
decode to `movz`/`movn`/`movk`/`orr Xd, xzr, #bitmask` instructions writing `Xd`, and running
them from any initial `Xd` leaves exactly `imm` in `Xd` (and nothing else). -/
theorem mov_imm_spec (e : encode.aarch64.A64Emitter) (d : Std.U8) (imm : Std.U64)
    (hb : e.buf.val.length + 16 ≤ U32.max) :
    ∃ (e' : encode.aarch64.A64Emitter) (ws : List (BitVec 32)) (insts : List Inst),
      encode.aarch64.A64Emitter.mov_imm e d imm = ok e' ∧
      e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length ≤ 4 ∧
      ws.map decodeA64 = insts.map some ∧ (∀ i ∈ insts, instRd i = some (d.bv.setWidth 5)) ∧
      ∀ x0, MovRun x0 insts imm.bv ∧ ∀ y, MovRun x0 insts y → y = imm.bv := by
  suffices H : ∃ (e' : encode.aarch64.A64Emitter) (ws : List (BitVec 32)) (insts : List Inst),
      encode.aarch64.A64Emitter.mov_imm e d imm = ok e' ∧
      e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length ≤ 4 ∧
      ws.map decodeA64 = insts.map some ∧ (∀ i ∈ insts, instRd i = some (d.bv.setWidth 5)) ∧
      ∀ x0, MovRun x0 insts imm.bv by
    obtain ⟨e', ws, insts, a, b, c, d', f, g⟩ := H
    exact ⟨e', ws, insts, a, b, c, d', f, fun x0 => ⟨g x0, fun y hy => movRun_det hy (g x0)⟩⟩
  obtain ⟨z, o, h0, vz, vo⟩ := loop0_spec imm 4 0#i32 0#i32 0#i32 0 rfl rfl rfl rfl
  have hbuf : e.buf.val.length + 4 ≤ U32.max := by omega
  have z0 : (0#u64 : Std.U64).val = 0 := rfl
  have z1 : (65535#u64 : Std.U64).val = 65535 := rfl
  unfold encode.aarch64.A64Emitter.mov_imm
  rw [h0]
  simp only [uncurry_apply_pair, bind_ok]
  by_cases hz3 : 3 ≤ cnt imm.val 0 4
  · -- a single (or no) non-zero halfword: `movz`
    have : z ≥ 3#i32 := by show (3#i32 : Std.I32).val ≤ z.val; simp; omega
    simp only [this, ite_true]
    obtain ⟨c, ec, c4, cab, cst⟩ := lhn_ok imm 0#u64
    rw [z0] at cab cst
    rw [ec, bind_ok, part_bind_u imm c c4]
    obtain ⟨w, hw1, hdw⟩ := movz_spec d (UScalar.cast .U32 (partOf imm c.val)) c c4
    obtain ⟨e', he', hb'⟩ := w_spec e w hbuf
    simp only [lift, bind_ok, hw1, he']
    refine ⟨e', [w.bv], [.movWide 2 (d.bv.setWidth 5)
      ((UScalar.cast .U32 (partOf imm c.val)).bv.setWidth 16) (c.bv.setWidth 2)], rfl,
      by simp [hb'], by simp, by simp [hdw], by simp [instRd],
      fun x0 => ⟨_, Or.inl ⟨rfl, rfl⟩, ?_⟩⟩
    show imm.bv = _
    apply eq_of_hwB; intro h hh
    rw [u32_hw2 c c4, movz_hw _ _ _ c4 hh, cast16, partOf_hw]
    split
    · subst_vars; rfl
    · rw [hwB_of_hwN _ _ 0 (by omega) (others_eq imm.val 0 c.val c4 hz3 cab cst h hh
        (by assumption))]; rfl
  have : ¬ z ≥ 3#i32 := by show ¬ (3#i32 : Std.I32).val ≤ z.val; simp; omega
  simp only [this, ite_false]
  by_cases ho3 : 3 ≤ cnt imm.val 65535 4
  · -- a single (or no) non-all-ones halfword: `movn`
    have : o ≥ 3#i32 := by show (3#i32 : Std.I32).val ≤ o.val; simp; omega
    simp only [this, ite_true]
    obtain ⟨c, ec, c4, cab, cst⟩ := lhn_ok imm 65535#u64
    rw [z1] at cab cst
    rw [ec, bind_ok, show (lift (~~~imm) : Result Std.U64) = ok (~~~imm) from rfl, bind_ok,
      part_bind_u (~~~imm) c c4]
    obtain ⟨w, hw1, hdw⟩ := movn_spec d (UScalar.cast .U32 (partOf (~~~imm) c.val)) c c4
    obtain ⟨e', he', hb'⟩ := w_spec e w hbuf
    simp only [lift, bind_ok, hw1, he']
    refine ⟨e', [w.bv], [.movWide 0 (d.bv.setWidth 5)
      ((UScalar.cast .U32 (partOf (~~~imm) c.val)).bv.setWidth 16) (c.bv.setWidth 2)], rfl,
      by simp [hb'], by simp, by simp [hdw], by simp [instRd],
      fun x0 => ⟨_, Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩⟩
    show imm.bv = _
    apply eq_of_hwB; intro h hh
    rw [u32_hw2 c c4, movn_hw _ _ _ c4 hh, cast16, partOf_hw,
      show (~~~imm).bv = ~~~imm.bv from rfl, hwB_not _ _ c4]
    split
    · subst_vars; simp
    · rw [hwB_of_hwN _ _ 65535 (by omega) (others_eq imm.val 65535 c.val c4 ho3 cab cst h hh
        (by assumption))]; rfl
  have : ¬ o ≥ 3#i32 := by show ¬ (3#i32 : Std.I32).val ≤ o.val; simp; omega
  simp only [this, ite_false]
  obtain ⟨r, er, hr⟩ := encode_bitmask_spec imm
  rw [er, bind_ok]
  cases r with
  | some bm =>
    -- a logical immediate: `orr Xd, xzr, #bitmask`
    obtain ⟨b8, hdec⟩ := hr bm rfl
    obtain ⟨w, hw1, hdw⟩ := logic_imm_spec 1#u32 d encode.aarch64.XZR bm (by decide)
      (by simpa using b8)
    obtain ⟨e', he', hb'⟩ := w_spec e w hbuf
    simp only [hw1, he', bind_ok]
    refine ⟨e', [w.bv], [.logicImm ((1#u32 : Std.U32).bv.setWidth 2) (d.bv.setWidth 5)
      (encode.aarch64.XZR.bv.setWidth 5) (bm.bv.setWidth 13)], rfl,
      by simp [hb'], by simp, by simp [hdw], by simp [instRd],
      fun x0 => ⟨_, ⟨by decide, by rw [encode.aarch64.XZR]; decide, ?_⟩, rfl⟩⟩
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by simpa using b8)]
    exact decodeV_some bm imm hdec
  | none =>
    -- the general case: `movz`/`movn` of the first halfword + `movk` of the others
    have hz : ¬ ∀ h < 4, hwN imm.val h = (0#u64 : Std.U64).val := fun H => by
      rw [z0] at H; have := cnt_all _ _ H; omega
    have ho : ¬ ∀ h < 4, hwN imm.val h = (65535#u64 : Std.U64).val := fun H => by
      rw [z1] at H; have := cnt_all _ _ H; omega
    by_cases hoz : o > z
    · simp only [hoz, ite_true, decide_true, bind_ok]
      exact mov_imm_loop1_ok e d imm true _ rfl hb ho
    · simp only [hoz, ite_false, decide_false, bind_ok]
      exact mov_imm_loop1_ok e d imm false _ rfl hb hz

/-! ## Large load/store offsets: `mov_imm x16, off` + register-offset access -/

/-- Emission of a load/store whose offset needs materialising: `mov_imm` of the sign-extended
offset into `IP0` (`x16`) (`ws`, the instructions `insts`, which leave exactly that value in `x16`),
then one register-offset access word `w` decoding to `inst`. -/
def LargeOffEmit (r : Result encode.aarch64.A64Emitter) (e : encode.aarch64.A64Emitter)
    (off : Std.I32) (inst : Inst) : Prop :=
  ∃ (e' : encode.aarch64.A64Emitter) (ws : List (BitVec 32)) (insts : List Inst) (w : BitVec 32),
    r = ok e' ∧ e'.buf.val = e.buf.val ++ (ws.map le32).flatten ++ le32 w ∧ ws.length ≤ 4 ∧
    ws.map decodeA64 = insts.map some ∧ (∀ i ∈ insts, instRd i = some 16#5) ∧
    (∀ x0, MovRun x0 insts (off.bv.signExtend 64) ∧
      ∀ y, MovRun x0 insts y → y = off.bv.signExtend 64) ∧
    decodeA64 w = some inst

theorem ip0_5 : (encode.aarch64.IP0).bv.setWidth 5 = 16#5 := by
  rw [encode.aarch64.IP0]; decide

theorem large_tail (e : encode.aarch64.A64Emitter) (off : Std.I32) (word : Result Std.U32)
    (w : Std.U32) (hw : word = ok w) {inst : Inst} (hd : decodeA64 w.bv = some inst)
    (h : e.buf.val.length + 20 ≤ U32.max) :
    LargeOffEmit (do
        let i ← lift (IScalar.cast .I64 off)
        let i1 ← lift (IScalar.hcast .U64 i)
        let self1 ← encode.aarch64.A64Emitter.mov_imm e encode.aarch64.IP0 i1
        let i2 ← word
        encode.aarch64.A64Emitter.w self1 i2) e off inst := by
  have hsx : (IScalar.hcast .U64 (IScalar.cast .I64 off)).bv = off.bv.signExtend 64 := by
    rw [IScalar.hcast_bv_eq, IScalar.cast_bv_eq]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp [BitVec.getLsbD_signExtend]
  obtain ⟨e1, ws, insts, h1, h2, h3, h4, h5, h6⟩ :=
    mov_imm_spec e encode.aarch64.IP0 (IScalar.hcast .U64 (IScalar.cast .I64 off)) (by omega)
  have hb1 : e1.buf.val.length + 4 ≤ U32.max := by
    rw [h2, List.length_append, flat_len]; omega
  obtain ⟨e', he', hb'⟩ := w_spec e1 w hb1
  simp only [lift, bind_ok, h1, hw, he']
  refine ⟨e', ws, insts, w.bv, rfl, by rw [hb', h2], h3, h4,
    fun i hi => by rw [h5 i hi, ip0_5], fun x0 => by rw [← hsx]; exact h6 x0, hd⟩

theorem unscaled_of (off : Std.I32) (g1 : off >= (-256)#i32) (g2 : off <= 255#i32) :
    -256 ≤ off.val ∧ off.val ≤ 255 := by
  have a : ((-256)#i32 : Std.I32).val = -256 := by decide
  have b : (255#i32 : Std.I32).val = 255 := by decide
  have c1 : ((-256)#i32 : Std.I32).val ≤ off.val := g1
  have c2 : off.val ≤ (255#i32 : Std.I32).val := g2
  omega

-- Close a leaf of the `load`/`store` offset dispatch: the materialising tail, or a contradiction
-- with the offset not being scaled / unscaled-encodable.
set_option hygiene false in
macro "large_close" : tactic => `(tactic| first
  | exact tail
  | exact absurd ‹_ < 4096#i32› (not_scaled_bits off _ _ hns ‹off >= 0#i32› vr ‹_ = 0#i32› vq)
  | exact absurd (unscaled_of off ‹_› ‹_›) hu)

theorem load_large_spec (e : encode.aarch64.A64Emitter) (t n : Std.U8) (off : Std.I32)
    (ht : t.val < 32) (hns : ¬ ScaledOff off) (hu : ¬ (-256 ≤ off.val ∧ off.val ≤ 255))
    (h : e.buf.val.length + 20 ≤ U32.max) :
    LargeOffEmit (encode.aarch64.A64Emitter.load e t n off) e off
      (.ldStReg true false (t.bv.setWidth 5) (n.bv.setWidth 5) 16#5) := by
  have hf : ¬ (t >= mach.FPR_BASE) := by
    intro hc; have : (mach.FPR_BASE : Std.U8).val ≤ t.val := hc
    simp only [mach.FPR_BASE] at this; simp at this; omega
  obtain ⟨r, hr, vr⟩ := i32_rem8_val off
  obtain ⟨q, hq, vq⟩ := i32_div8_val off
  obtain ⟨w, hw, hd⟩ := ldr_reg_spec t n encode.aarch64.IP0
  have tail := large_tail e off _ w hw (by rw [hd, ip0_5]) h
  unfold encode.aarch64.A64Emitter.load
  simp only [hf, ite_false, ite_true, hr, hq, bind_ok]
  split_ifs <;> large_close

theorem store_large_spec (e : encode.aarch64.A64Emitter) (t n : Std.U8) (off : Std.I32)
    (ht : t.val < 32) (hns : ¬ ScaledOff off) (hu : ¬ (-256 ≤ off.val ∧ off.val ≤ 255))
    (h : e.buf.val.length + 20 ≤ U32.max) :
    LargeOffEmit (encode.aarch64.A64Emitter.store e t n off) e off
      (.ldStReg false false (t.bv.setWidth 5) (n.bv.setWidth 5) 16#5) := by
  have hf : ¬ (t >= mach.FPR_BASE) := by
    intro hc; have : (mach.FPR_BASE : Std.U8).val ≤ t.val := hc
    simp only [mach.FPR_BASE] at this; simp at this; omega
  obtain ⟨r, hr, vr⟩ := i32_rem8_val off
  obtain ⟨q, hq, vq⟩ := i32_div8_val off
  obtain ⟨w, hw, hd⟩ := str_reg_spec t n encode.aarch64.IP0
  have tail := large_tail e off _ w hw (by rw [hd, ip0_5]) h
  unfold encode.aarch64.A64Emitter.store
  simp only [hf, ite_false, ite_true, hr, hq, bind_ok]
  split_ifs <;> large_close

theorem load_d_large_spec (e : encode.aarch64.A64Emitter) (t n : Std.U8) (off : Std.I32)
    (ht : 32 ≤ t.val) (hns : ¬ ScaledOff off) (hu : ¬ (-256 ≤ off.val ∧ off.val ≤ 255))
    (h : e.buf.val.length + 20 ≤ U32.max) :
    LargeOffEmit (encode.aarch64.A64Emitter.load e t n off) e off
      (.ldStReg true true (t.bv.setWidth 5) (n.bv.setWidth 5) 16#5) := by
  have hf : t >= mach.FPR_BASE := by
    show (mach.FPR_BASE : Std.U8).val ≤ t.val
    simp only [mach.FPR_BASE]; simp; omega
  obtain ⟨r, hr, vr⟩ := i32_rem8_val off
  obtain ⟨q, hq, vq⟩ := i32_div8_val off
  obtain ⟨w, hw, hd⟩ := ldr_d_reg_spec t n encode.aarch64.IP0
  have tail := large_tail e off _ w hw (by rw [hd, ip0_5]) h
  unfold encode.aarch64.A64Emitter.load
  simp only [hf, ite_false, ite_true, hr, hq, bind_ok]
  split_ifs <;> large_close

theorem store_d_large_spec (e : encode.aarch64.A64Emitter) (t n : Std.U8) (off : Std.I32)
    (ht : 32 ≤ t.val) (hns : ¬ ScaledOff off) (hu : ¬ (-256 ≤ off.val ∧ off.val ≤ 255))
    (h : e.buf.val.length + 20 ≤ U32.max) :
    LargeOffEmit (encode.aarch64.A64Emitter.store e t n off) e off
      (.ldStReg false true (t.bv.setWidth 5) (n.bv.setWidth 5) 16#5) := by
  have hf : t >= mach.FPR_BASE := by
    show (mach.FPR_BASE : Std.U8).val ≤ t.val
    simp only [mach.FPR_BASE]; simp; omega
  obtain ⟨r, hr, vr⟩ := i32_rem8_val off
  obtain ⟨q, hq, vq⟩ := i32_div8_val off
  obtain ⟨w, hw, hd⟩ := str_d_reg_spec t n encode.aarch64.IP0
  have tail := large_tail e off _ w hw (by rw [hd, ip0_5]) h
  unfold encode.aarch64.A64Emitter.store
  simp only [hf, ite_false, ite_true, hr, hq, bind_ok]
  split_ifs <;> large_close

end BeamcProofs.A64
