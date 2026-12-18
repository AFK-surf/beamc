import BeamcProofs.Sim.MachToIsa.VerifyEntryX86
import BeamcProofs.Sim.MachEvXShiftOps
import BeamcProofs.EncodeX86.Memory

/-!
# `encode_xentry`'s shift loop on x86-64 (bytes → blocks)

`encode_xentry`'s second loop (`encode/x86_64.rs:1494-1510`) moves argument `i` (`6 ≤ i < n`) to
x register `i - 6` through `r10`, reading / writing the overflow buffer through `r11`
(`ctx.x_extra` at `[r15 + 232]`). `xentry_loop1_spec`: its bytes are blocks, each a `BlockInX86`
of a `Load` / `Store`, whose ops are `shiftOps x86Cfg` (the ops `xentry_run_shift` runs).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim.VerifyLocalX86

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach BeamcProofs.Top BeamcProofs.Sim
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcCore.Mach BeamcCore.Verify

/-- The `I32` with value `x` (in range). -/
def i32c (x : Int) : Std.I32 := ⟨BitVec.ofInt 32 x⟩

theorem i32c_of_val {z : Std.I32} {x : Int} (h : z.val = x) : z = i32c x := by
  cases z with
  | mk bv =>
    simp only [i32c, IScalar.mk.injEq]
    have : bv.toInt = x := h
    rw [← this, BitVec.ofInt_toInt]

/-- The x86-64 shift loop: base `r15`, value `r10`, pointer `r11`, `ctx.x_regs[i]` at
`104 + 8 i`, `ctx.x_extra` at `232`, buffer word `k` at `8 k`. -/
def x86Cfg : MachEv.ShiftCfg where
  b := 15
  s0 := 10
  s1 := 11
  nreg := 6
  xRegs := 16
  offX := fun i => i32c (104 + 8 * i)
  offXE := i32c 232
  offE := fun k => i32c (8 * k)

theorem load_block (e : Em) (d b : Std.U8) (off : Std.I32) (hd : d.val < 16) (hb : b.val < 16)
    (h : e.buf.val.length + 8 ≤ U32.max) :
    ∃ bs, Emits (encode.x86_64.X86Emitter.load e d b off) e bs ∧ bs.length ≤ 8 ∧
      BlockInX86 bs (effOp (.Load d b off)) := by
  obtain ⟨bs, he, hl, dec⟩ := load_full_spec e d b off h
  have hne : 0 < bs.length := by
    rcases bs with _ | _
    · simp [decodeX86] at dec
    · simp
  exact ⟨bs, he, hl, x86_load_blockIn hd hb hne dec⟩

theorem store_block (e : Em) (r b : Std.U8) (off : Std.I32) (hr : r.val < 16) (hb : b.val < 16)
    (h : e.buf.val.length + 8 ≤ U32.max) :
    ∃ bs, Emits (encode.x86_64.X86Emitter.store e r b off) e bs ∧ bs.length ≤ 8 ∧
      BlockInX86 bs (effOp (.Store r b off)) := by
  obtain ⟨bs, he, hl, dec⟩ := store_full_spec e r b off h
  have hne : 0 < bs.length := by
    rcases bs with _ | _
    · simp [decodeX86] at dec
    · simp
  exact ⟨bs, he, hl, x86_store_blockIn hr hb hne dec⟩

theorem ctx_off_x_extra : beamc_core.abi.CTX_OFF_X_EXTRA = ok (i32c 232) := by
  rw [BeamcProofs.Abi.ctx_derived_constants.1, i32c_of_val (z := 232#i32) (x := 232) (by decide)]

theorem i32c_val {x : Int} (h1 : -(2 ^ 31 : Int) ≤ x) (h2 : x < 2 ^ 31) : (i32c x).val = x :=
  BitVec.toInt_ofInt_eq_self (by decide) h1 h2

theorem hcast_val (u : Std.Usize) (hu : u.val ≤ 256) : (UScalar.hcast .I32 u).val = u.val := by
  rw [UScalar.hcast_val_eq]
  apply Int.bmod_eq_of_le <;> simp [IScalarTy.numBits] <;> omega

theorem mul8_eq (u : Std.Usize) (hu : u.val ≤ 256) :
    (8#i32 * UScalar.hcast .I32 u : Result Std.I32) = ok (i32c (8 * u.val)) := by
  have h8 : (8#i32 : Std.I32).val = 8 := by decide
  obtain ⟨z, hz, hv⟩ := imul_ok (8#i32 : Std.I32) (UScalar.hcast .I32 u)
    (by rw [h8, hcast_val u hu]; scalar_tac)
    (by rw [h8, hcast_val u hu]; scalar_tac)
  rw [hz, i32c_of_val (z := z) (by rw [hv, h8, hcast_val u hu])]

theorem add104_eq (k : Nat) (hk : k ≤ 256) :
    (beamc_core.abi.CTX_OFF_X_REGS + i32c (8 * k) : Result Std.I32) = ok (i32c (104 + 8 * k)) := by
  have h104 : (beamc_core.abi.CTX_OFF_X_REGS).val = 104 := by
    unfold beamc_core.abi.CTX_OFF_X_REGS; decide
  have hv8 : (i32c (8 * k)).val = 8 * k := i32c_val (by omega) (by omega)
  obtain ⟨z, hz, hv⟩ := iadd_ok beamc_core.abi.CTX_OFF_X_REGS (i32c (8 * k))
    (by rw [h104, hv8]; simp only [IScalar.inBounds]; scalar_tac)
  rw [hz, i32c_of_val (z := z) (by rw [hv, h104, hv8])]

/-- **One step of the shift loop** (`6 ≤ i < n ≤ 256`): its bytes are the blocks of
`stepOps x86Cfg i`. -/
theorem loop1_body (n i : Std.Usize) (xe : Em) (hi : i.val < n.val) (h6 : 6 ≤ i.val)
    (hn : n.val ≤ 256) (hl : xe.buf.val.length + 32 ≤ U32.max) :
    ∃ (xe2 : Em) (i' : Std.Usize) (sb : List (List Std.U8 × mach.MachOp)),
      encode.x86_64.encode_xentry_loop1.body n 6#usize xe i = ok (cont (xe2, i')) ∧
      i'.val = i.val + 1 ∧ xe2.buf.val = xe.buf.val ++ sb.flatMap (·.1) ∧
      (sb.flatMap (·.1)).length ≤ 32 ∧ (∀ e ∈ sb, BlockInX86 e.1 (effOp e.2)) ∧
      sb.map (·.2) = MachEv.stepOps x86Cfg 15#u8 10#u8 11#u8 i.val := by
  have hmax := usize_max_ge
  have hlt : i < n := hi
  obtain ⟨j, hj, vj⟩ := usub_ok i (6#usize) (by simp; omega)
  obtain ⟨i', hi', vi'⟩ := uadd_ok i (1#usize) (by simp; omega)
  have v6 : (6#usize : Std.Usize).val = 6 := by simp
  have v1 : (1#usize : Std.Usize).val = 1 := by simp
  rw [v6] at vj; rw [v1] at vi'
  have r10 : encode.x86_64.R10 = 10#u8 := by simp [encode.x86_64.R10]
  have r11 : encode.x86_64.R11 = 11#u8 := by simp [encode.x86_64.R11]
  have r15 : encode.x86_64.R15 = 15#u8 := by simp [encode.x86_64.R15]
  have c16 : beamc_core.abi.CTX_X_REG_COUNT = 16#usize := by simp [beamc_core.abi.CTX_X_REG_COUNT]
  unfold encode.x86_64.encode_xentry_loop1.body
  simp only [hlt, ite_true, lift, bind_ok, r10, r11, r15, c16, ctx_off_x_extra, hj, hi']
  have hjlt : j.val < i.val := by omega
  by_cases hi16 : i.val < 16
  · have hj16 : j.val < 16 := by omega
    have c1 : i < 16#usize := by show i.val < (16#usize : Std.Usize).val; simp; omega
    have c2 : j < 16#usize := by show j.val < (16#usize : Std.Usize).val; simp; omega
    simp only [c1, c2, ite_true, mul8_eq i (by omega), mul8_eq j (by omega), bind_ok,
      add104_eq i.val (by omega), add104_eq j.val (by omega)]
    obtain ⟨bs1, ⟨e1, he1, hb1⟩, hl1, blk1⟩ :=
      load_block xe 10#u8 15#u8 (i32c (104 + 8 * i.val)) (by decide) (by decide) (by omega)
    rw [he1, bind_ok]
    obtain ⟨bs2, ⟨e2, he2, hb2⟩, hl2, blk2⟩ :=
      store_block e1 10#u8 15#u8 (i32c (104 + 8 * j.val)) (by decide) (by decide)
        (by rw [hb1]; simp; omega)
    rw [he2, bind_ok]
    refine ⟨e2, i', [(bs1, .Load 10#u8 15#u8 (i32c (104 + 8 * i.val))),
      (bs2, .Store 10#u8 15#u8 (i32c (104 + 8 * j.val)))], rfl, vi', ?_, ?_, ?_, ?_⟩
    · rw [hb2, hb1]; simp
    · simp; omega
    · intro e he; simp at he; rcases he with rfl | rfl; exact blk1; exact blk2
    · have hk : i.val - 6 = j.val := by omega
      simp [MachEv.stepOps, x86Cfg, hi16, hk, hj16]
  · have c1 : ¬ i < 16#usize := by show ¬ i.val < (16#usize : Std.Usize).val; simp; omega
    obtain ⟨i2, hi2, vi2⟩ := usub_ok i (16#usize) (by simp; omega)
    have v16 : (16#usize : Std.Usize).val = 16 := by simp
    rw [v16] at vi2
    simp only [c1, ite_false, hi2, mul8_eq i2 (by omega), bind_ok]
    obtain ⟨bs1, ⟨e1, he1, hb1⟩, hl1, blk1⟩ :=
      load_block xe 11#u8 15#u8 (i32c 232) (by decide) (by decide) (by omega)
    rw [he1, bind_ok]
    obtain ⟨bs2, ⟨e2, he2, hb2⟩, hl2, blk2⟩ :=
      load_block e1 10#u8 11#u8 (i32c (8 * i2.val)) (by decide) (by decide)
        (by rw [hb1]; simp; omega)
    rw [he2, bind_ok]
    have hoffE : i32c (8 * i2.val) = x86Cfg.offE (i.val - 16) := by
      simp only [x86Cfg]; rw [vi2]
    by_cases hj16 : j.val < 16
    · have c2 : j < 16#usize := by show j.val < (16#usize : Std.Usize).val; simp; omega
      simp only [c2, ite_true, mul8_eq j (by omega), bind_ok, add104_eq j.val (by omega)]
      obtain ⟨bs3, ⟨e3, he3, hb3⟩, hl3, blk3⟩ :=
        store_block e2 10#u8 15#u8 (i32c (104 + 8 * j.val)) (by decide) (by decide)
          (by rw [hb2, hb1]; simp; omega)
      rw [he3, bind_ok]
      refine ⟨e3, i', [(bs1, .Load 11#u8 15#u8 (i32c 232)),
        (bs2, .Load 10#u8 11#u8 (i32c (8 * i2.val))),
        (bs3, .Store 10#u8 15#u8 (i32c (104 + 8 * j.val)))], rfl, vi', ?_, ?_, ?_, ?_⟩
      · rw [hb3, hb2, hb1]; simp
      · simp; omega
      · intro e he; simp at he; rcases he with rfl | rfl | rfl; exact blk1; exact blk2; exact blk3
      · have hk : i.val - 6 = j.val := by omega
        simp [MachEv.stepOps, x86Cfg, hi16, hk, hj16, vi2]
    · have c2 : ¬ j < 16#usize := by show ¬ j.val < (16#usize : Std.Usize).val; simp; omega
      obtain ⟨j2, hj2, vj2⟩ := usub_ok j (16#usize) (by simp; omega)
      rw [v16] at vj2
      simp only [c2, ite_false, hj2, mul8_eq j2 (by omega), bind_ok]
      obtain ⟨bs3, ⟨e3, he3, hb3⟩, hl3, blk3⟩ :=
        load_block e2 11#u8 15#u8 (i32c 232) (by decide) (by decide)
          (by rw [hb2, hb1]; simp; omega)
      rw [he3, bind_ok]
      obtain ⟨bs4, ⟨e4, he4, hb4⟩, hl4, blk4⟩ :=
        store_block e3 10#u8 11#u8 (i32c (8 * j2.val)) (by decide) (by decide)
          (by rw [hb3, hb2, hb1]; simp; omega)
      rw [he4, bind_ok]
      refine ⟨e4, i', [(bs1, .Load 11#u8 15#u8 (i32c 232)),
        (bs2, .Load 10#u8 11#u8 (i32c (8 * i2.val))),
        (bs3, .Load 11#u8 15#u8 (i32c 232)),
        (bs4, .Store 10#u8 11#u8 (i32c (8 * j2.val)))], rfl, vi', ?_, ?_, ?_, ?_⟩
      · rw [hb4, hb3, hb2, hb1]; simp
      · simp; omega
      · intro e he; simp at he
        rcases he with rfl | rfl | rfl | rfl; exact blk1; exact blk2; exact blk3; exact blk4
      · have hk : i.val - 6 = j.val := by omega
        simp [MachEv.stepOps, x86Cfg, hi16, hk, hj16, vi2, vj2]

/-- **The shift loop's bytes** (`6 ≤ i ≤ n ≤ 256`): blocks whose ops are the steps `i .. n`. -/
theorem xentry_loop1_spec (n : Std.Usize) (hn : n.val ≤ 256) :
    ∀ m (xe : Em) (i : Std.Usize) {xe' : Em}, n.val - i.val = m → 6 ≤ i.val → i.val ≤ n.val →
      xe.buf.val.length + 32 * (n.val - i.val) ≤ U32.max →
      encode.x86_64.encode_xentry_loop1 xe n 6#usize i = ok xe' →
      ∃ sb : List (List Std.U8 × mach.MachOp),
        xe'.buf.val = xe.buf.val ++ sb.flatMap (·.1) ∧
        (sb.flatMap (·.1)).length ≤ 32 * (n.val - i.val) ∧
        (∀ e ∈ sb, BlockInX86 e.1 (effOp e.2)) ∧
        sb.map (·.2) = (List.range (n.val - i.val)).flatMap
          (fun t => MachEv.stepOps x86Cfg 15#u8 10#u8 11#u8 (i.val + t)) := by
  intro m
  induction m with
  | zero =>
    intro xe i xe' hm h6 hi hl h
    have hge : ¬ (i < n) := by intro hc; have : i.val < n.val := hc; omega
    unfold encode.x86_64.encode_xentry_loop1 at h
    rw [loop] at h
    simp only [encode.x86_64.encode_xentry_loop1.body, hge, ite_false, bind_ok] at h
    cases Result.ok_injective h
    refine ⟨[], by simp, by simp, by simp, ?_⟩
    have : n.val - i.val = 0 := by omega
    simp [this]
  | succ m ih =>
    intro xe i xe' hm h6 hi hl h
    have hlt : i.val < n.val := by omega
    obtain ⟨xe2, i', sb, hb, vi', hbuf, hlen, hblk, hops⟩ :=
      loop1_body n i xe hlt h6 hn (by omega)
    unfold encode.x86_64.encode_xentry_loop1 at h
    rw [loop] at h
    dsimp only at h
    rw [hb, bind_ok] at h
    try dsimp only at h
    obtain ⟨sb', hbuf', hlen', hblk', hops'⟩ := ih xe2 i' (by omega) (by omega) (by omega)
      (by rw [hbuf, List.length_append]; omega) h
    refine ⟨sb ++ sb', by rw [hbuf', hbuf]; simp, ?_, ?_, ?_⟩
    · simp only [List.flatMap_append, List.length_append]; omega
    · intro e he; rcases List.mem_append.mp he with h1 | h1; exact hblk e h1; exact hblk' e h1
    · have hk : n.val - i.val = (n.val - i'.val) + 1 := by omega
      rw [List.map_append, hops, hops', hk, List.range_succ_eq_map, List.flatMap_cons]
      simp only [Nat.add_zero, List.flatMap_map]
      congr 1
      apply List.flatMap_congr
      intro t _
      rw [vi', show i.val + 1 + t = i.val + t.succ by omega]

theorem xentry_loop0_spec6 (n : Std.Usize) (h6n : 6 ≤ n.val) :
    ∀ m (xe : Em) (i : Std.Usize) {xe' : Em} {i' : Std.Usize}, 6 - i.val = m → i.val ≤ 6 →
      xe.buf.val.length + 10 * (6 - i.val) ≤ U32.max →
      encode.x86_64.encode_xentry_loop0 xe n 6#usize i = ok (xe', i') →
      i'.val = 6 ∧ xe'.buf.val.length ≤ xe.buf.val.length + 7 * (6 - i.val) ∧
      ∃ bss : Nat → List Std.U8,
        (∀ k, i.val ≤ k → k < 6 → XEntryLoad k (bss k)) ∧
        xe'.buf.val = xe.buf.val ++ (List.range' i.val (6 - i.val)).flatMap bss := by
  have hmax := usize_max_ge
  intro m
  induction m with
  | zero =>
    intro xe i xe' i' hm hi hl h
    have hge : ¬ (i < 6#usize) := by intro hc; have : i.val < (6#usize : Std.Usize).val := hc; simp at this; omega
    unfold encode.x86_64.encode_xentry_loop0 at h
    rw [loop] at h
    simp only [encode.x86_64.encode_xentry_loop0.body, hge, ite_false, ite_self, bind_ok] at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    refine ⟨by omega, by omega, fun _ => [], fun k h1 h2 => by omega, ?_⟩
    have : 6 - i.val = 0 := by omega
    simp [this]
  | succ m ih =>
    intro xe i xe' i' hm hi hl h
    have hlt : i < n := by show i.val < n.val; omega
    have hlt6 : i < 6#usize := by show i.val < (6#usize : Std.Usize).val; simp; omega
    obtain ⟨i5, hi5, vi5⟩ := uadd_ok i 1#usize (by simp; scalar_tac)
    unfold encode.x86_64.encode_xentry_loop0 at h
    rw [loop] at h
    obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.x86_64.encode_xentry_loop0.body, hlt, hlt6, ite_true, lift, bind_ok] at hc
    have hia : i.val < encode.X86_ARGS.val.length := by rw [x86_args_len]; omega
    have hix : Std.Array.index_usize encode.X86_ARGS i = ok (encode.X86_ARGS.val[i.val]) := by
      unfold Std.Array.index_usize
      rw [Std.Array.getElem?_Usize_eq, List.getElem?_eq_getElem hia]
    rw [hix, bind_ok] at hc
    obtain ⟨i3, hi3, hc⟩ := (bind_eq_ok _ _ _).mp hc
    obtain ⟨i4, hi4, hc⟩ := (bind_eq_ok _ _ _).mp hc
    obtain ⟨xe1, hxe1, hc⟩ := (bind_eq_ok _ _ _).mp hc
    rw [hi5, bind_ok] at hc
    cases Result.ok_injective hc
    dsimp only at h
    have v2 : (UScalar.hcast .I32 i).val = i.val := by
      rw [UScalar.hcast_val_eq]
      apply Int.bmod_eq_of_le <;> simp [IScalarTy.numBits] <;> omega
    have v3 : i3.val = 8 * i.val := by
      have hs := IScalar.mul_spec (x := (8#i32 : Std.I32)) (y := UScalar.hcast .I32 i)
        (by have := v2; scalar_tac) (by have := v2; scalar_tac)
      rw [hi3, WP.spec_ok] at hs
      rw [hs, v2]; simp
    have v4 : i4.val = 104 + 8 * i.val := by
      rw [VerifyBranchX86.iadd_val hi4, v3]
      simp [beamc_core.abi.CTX_OFF_X_REGS]
    obtain ⟨bs, ⟨e1, he1, hb1⟩, hlen, hdec⟩ := load_spec xe (encode.X86_ARGS.val[i.val]) 15#u8 i4
      (by rw [v4]; omega) (by decide) (by omega)
    have hr15 : encode.x86_64.R15 = 15#u8 := by simp [encode.x86_64.R15]
    rw [hr15, he1] at hxe1
    cases Result.ok_injective hxe1
    have hbs : bs.length ≤ 7 := by rw [hlen]; split <;> omega
    obtain ⟨hi', hlen', bss, hbss, hbuf⟩ := ih _ i5 (by simp at vi5; omega) (by simp at vi5; omega)
      (by rw [hb1]; simp at vi5 ⊢; omega) h
    refine ⟨hi', by rw [hb1] at hlen'; simp at hlen' vi5; omega,
      fun k => if k = i.val then bs else bss k, fun k h1 h2 => ?_, ?_⟩
    · by_cases hk : k = i.val
      · subst hk
        simp only [ite_true]
        exact ⟨_, i4, List.getElem?_eq_getElem hia, by rw [v4], by rw [hlen]; omega, hdec⟩
      · simp only [hk, ite_false]
        exact hbss k (by simp at vi5; omega) h2
    · rw [hbuf, hb1]
      have hsplit : 6 - i.val = (6 - i5.val) + 1 := by simp at vi5; omega
      rw [hsplit, List.range'_succ]
      simp only [List.flatMap_cons, ite_true, List.append_assoc]
      congr 2
      have h5 : i5.val = i.val + 1 := by simp at vi5; omega
      rw [h5]
      apply List.flatMap_congr
      intro k hk
      have : k ≠ i.val := by
        rw [List.mem_range'] at hk; omega
      simp [this]


/-- **`encode_xentry`'s bytes for `6 ≤ nparams ≤ 256`**: the six argument loads, the shift loop's
blocks (ops `shiftOps x86Cfg`), then `jmp rel32` whose field is the function's fixup. -/
theorem expected_xentry_shift {fi : Std.Usize} {f : mach.PhysMachFunction}
    {b : alloc.vec.Vec Std.U8} {fx : alloc.vec.Vec encode.FuncFixup} (h6 : 6 ≤ f.nparams.val)
    (hn : f.nparams.val ≤ 256) (h : encode.x86_64.expected_entry fi f 1#u8 = ok (b, fx)) :
    ∃ (bss : Nat → List Std.U8) (sb : List (List Std.U8 × mach.MachOp)) (p : Std.U32),
      (∀ k < 6, XEntryLoad k (bss k)) ∧ (∀ e ∈ sb, BlockInX86 e.1 (effOp e.2)) ∧
      sb.map (·.2) = MachEv.shiftOps x86Cfg 15#u8 10#u8 11#u8 (f.nparams.val - 6) ∧
      b.val = (List.range 6).flatMap bss ++ sb.flatMap (·.1) ++ jmp32Bytes 0 ∧
      p.val = ((List.range 6).flatMap bss ++ sb.flatMap (·.1)).length + 1 ∧
      fx.val = [⟨p, UScalar.cast .U32 fi⟩] := by
  have hmax := usize_max_ge
  unfold encode.x86_64.expected_entry at h
  simp only [encode.x86_64.X86Emitter.new, bind_ok] at h
  rw [if_neg (by decide), if_pos (by decide)] at h
  obtain ⟨⟨_, p⟩, hp, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  unfold encode.x86_64.encode_xentry at hp
  simp only [lift, bind_ok] at hp
  have hnv : (UScalar.cast .Usize f.nparams).val = f.nparams.val := VerifyStepAddr.cast_usize_u32 _
  have hs : Slice.len (Array.to_slice encode.X86_ARGS) = 6#usize := by
    apply UScalar.eq_of_val_eq; simp [encode.X86_ARGS, Array.make, Array.to_slice]
  rw [hs] at hp
  obtain ⟨⟨xe, i1⟩, hl0, hp⟩ := (bind_eq_ok _ _ _).mp hp
  obtain ⟨hi1, hlenb, bss, hbss, hbuf⟩ := xentry_loop0_spec6 _ (by (try rw [hnv]); omega) _ _ 0#usize
    rfl (by simp) (by simp [alloc.vec.Vec.new, U32.max_eq]) hl0
  try dsimp only at hp
  obtain ⟨xe1, hl1, hp⟩ := (bind_eq_ok _ _ _).mp hp
  have hxl : xe.buf.val.length ≤ 42 := by
    have := hlenb; simp [alloc.vec.Vec.new] at this; omega
  have hi1v : i1 = 6#usize := by apply UScalar.eq_of_val_eq; rw [hi1]; simp
  rw [hi1v] at hl1
  obtain ⟨sb, hbuf1, hlen1, hblk, hops⟩ := xentry_loop1_spec _ (by (try rw [hnv]); omega) _ xe 6#usize
    rfl (by simp) (by simp; (try rw [hnv]); omega) (by simp; (try rw [hnv]); rw [U32.max_eq]; omega) hl1
  have hbl : xe1.buf.val.length + 5 ≤ U32.max := by
    rw [hbuf1, List.length_append, U32.max_eq]; (try rw [hnv] at hlen1); omega
  obtain ⟨pos, xe2, hj, hpos, hb2, -⟩ := jmp32_spec xe1 hbl
  rw [hj] at hp
  simp only [bind_ok] at hp
  try dsimp only at hp
  simp only [push_ok (alloc.vec.Vec.new encode.FuncFixup) _ (by simp [alloc.vec.Vec.new, U32.max_eq]),
    bind_ok] at hp
  obtain ⟨_, _, hp⟩ := (bind_eq_ok _ _ _).mp hp
  have e2 := Result.ok_injective hp
  simp only [Prod.mk.injEq] at e2
  obtain ⟨-, rfl⟩ := e2
  have hfl : List.range' 0 6 = List.range 6 := by rw [List.range_eq_range']
  have h6v : (6#usize : Std.Usize).val = 6 := by simp
  refine ⟨bss, sb, UScalar.cast .U32 pos, fun k hk => hbss k (Nat.zero_le _) hk, hblk, ?_, ?_, ?_, ?_⟩
  · rw [hops, hnv, h6v]; rfl
  · show xe2.buf.val = _
    rw [hb2, hbuf1, hbuf, ← hfl]
    simp [alloc.vec.Vec.new, jmp32Bytes]
  · have hpv : (UScalar.cast .U32 pos).val = pos.val := by
      have : xe1.buf.val.length + 5 ≤ U32.max := hbl
      rw [UScalar.cast_val_eq]; simp; rw [U32.max_eq] at this; omega
    rw [hpv, hpos, hbuf1, hbuf, ← hfl]
    simp [alloc.vec.Vec.new]
  · first | rfl | simp [alloc.vec.Vec.from, Slice.from_val, alloc.vec.Vec.new]

end BeamcProofs.Sim.VerifyLocalX86
