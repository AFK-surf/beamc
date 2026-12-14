/-
Workflow E, E3-In (x86-64): the env-reading data ops' blocks (`DivRem`, `FloatNeg`, `PrimDesc`)
with their runs inside their bytes (`BlockInX86`), for `X86EnvLayout.block`.
-/
import BeamcProofs.Sim.MachToIsa.X86BlockIn
import BeamcProofs.Sim.MachToIsa.X86BlockDivRem
import BeamcProofs.Sim.MachToIsa.X86BlockFloatNeg
import BeamcProofs.Sim.MachToIsa.X86BlockSym

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach

/-- Run one decoded instruction (outside the NaN case) at the head of a byte run, inside it,
then the rest inside its bytes. -/
theorem x86_run_consIn {code : List Std.U8} {s t u : X86St} {bs rest : List Std.U8} {i : Inst}
    (hb : X86BytesAt code s.pc (bs ++ rest)) (hd : decodeX86 (bs.map (·.bv)) = some i)
    (hx : ExecX86 bs.length s i t) (ht : t.pc = s.pc + bs.length)
    (hrest : X86BytesAt code t.pc rest →
      RunWithin (x86LTS code) X86St.pc t.pc (t.pc + rest.length) t u)
    (hn : ¬ X86NanSelf s i := by exact x86_not_nanSelf_of_pfx_ne (by simp)) :
    RunWithin (x86LTS code) X86St.pc s.pc (s.pc + (bs ++ rest).length) s u := by
  obtain ⟨pre, post, hc, hl⟩ := hb
  have h1 : X86BytesAt code s.pc bs := ⟨pre, rest ++ post, by simp [hc], hl⟩
  have h2 : X86BytesAt code t.pc rest := ⟨pre ++ bs, post, by simp [hc], by simp [ht, hl]⟩
  have hstep := x86_step h1 hd hx
  have hpos := x86_bytes_pos_of_dec hd
  have run1 : RunWithin (x86LTS code) X86St.pc s.pc (s.pc + bs.length) s t :=
    RunWithin.single (Nat.le_refl _) (by omega) hstep (x86_step_only h1 hd hn hstep)
  have run2 := hrest h2
  rw [ht] at run2
  rw [List.length_append, ← Nat.add_assoc]
  exact x86_runWithin_append run1 run2 (by omega) (by omega)

theorem x86_run_lastIn {code : List Std.U8} {s t : X86St} {bs : List Std.U8} {i : Inst}
    (hb : X86BytesAt code s.pc bs) (hd : decodeX86 (bs.map (·.bv)) = some i)
    (hx : ExecX86 bs.length s i t)
    (hn : ¬ X86NanSelf s i := by exact x86_not_nanSelf_of_pfx_ne (by simp)) :
    RunWithin (x86LTS code) X86St.pc s.pc (s.pc + bs.length) s t := by
  have hstep := x86_step hb hd hx
  have hpos := x86_bytes_pos_of_dec hd
  exact RunWithin.single (Nat.le_refl _) (by omega) hstep (x86_step_only hb hd hn hstep)

theorem x86_read64_write64_nextIn (mem : Memory) (base word : BitVec 64) :
    (mem.write64 base word).read64 (base + 8) = mem.read64 (base + 8) := by
  have different (i j : Nat) (hi : i < 8) (hj : j < 8) :
      base + 8 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j := by
    intro eq
    rw [add_assoc, add_left_cancel_iff] at eq
    have values := congrArg BitVec.toNat eq
    norm_num [BitVec.toNat_add, BitVec.toNat_ofNat] at values
    omega
  have keep (i : Nat) (hi : i < 8) :
      (mem.write64 base word) (base + 8 + BitVec.ofNat 64 i) = mem (base + 8 + BitVec.ofNat 64 i) := by
    simp only [Memory.write64, List.range_succ, List.range_zero, List.foldl_append, List.foldl_nil,
      List.foldl_cons, Function.update_of_ne (different i 0 hi (by decide)),
      Function.update_of_ne (different i 1 hi (by decide)), Function.update_of_ne (different i 2 hi (by decide)),
      Function.update_of_ne (different i 3 hi (by decide)), Function.update_of_ne (different i 4 hi (by decide)),
      Function.update_of_ne (different i 5 hi (by decide)), Function.update_of_ne (different i 6 hi (by decide)),
      Function.update_of_ne (different i 7 hi (by decide))]
  have first : (mem.write64 base word) (base + 8) = mem (base + 8) := by
    have atZero := keep 0 (by decide)
    change (mem.write64 base word) (base + 8 + 0) = mem (base + 8 + 0) at atZero
    simpa only [add_zero] using atZero
  have b1 : (mem.write64 base word) (base + 8 + 1) = mem (base + 8 + 1) := keep 1 (by decide)
  have b2 : (mem.write64 base word) (base + 8 + 2) = mem (base + 8 + 2) := keep 2 (by decide)
  have b3 : (mem.write64 base word) (base + 8 + 3) = mem (base + 8 + 3) := keep 3 (by decide)
  have b4 : (mem.write64 base word) (base + 8 + 4) = mem (base + 8 + 4) := keep 4 (by decide)
  have b5 : (mem.write64 base word) (base + 8 + 5) = mem (base + 8 + 5) := keep 5 (by decide)
  have b6 : (mem.write64 base word) (base + 8 + 6) = mem (base + 8 + 6) := keep 6 (by decide)
  have b7 : (mem.write64 base word) (base + 8 + 7) = mem (base + 8 + 7) := keep 7 (by decide)
  simp only [Memory.read64, first, b1, b2, b3, b4, b5, b6, b7]


theorem x86_divrem_runIn (code : List Std.U8) (s : X86St) (rem : Bool)
    (hb : X86BytesAt code s.pc (divRemBytes rem)) (hz : s.r 11 ≠ 0)
    (hov : s.r 10 ≠ BitVec.intMin 64 ∨ s.r 11 ≠ -1) :
    ∃ t, RunWithin (x86LTS code) X86St.pc s.pc (s.pc + 15) s t ∧ t.pc = s.pc + 15 ∧
      t.r = Function.update s.r 10 (divRemVal rem (s.r 10) (s.r 11)) ∧
      t.mem = divRemSaved s.mem (s.r 4) (s.r 0) (s.r 2) ∧
      t.flags = ⟨none, none, none, none, none⟩ := by
  -- the intermediate states, in the shapes the `ExecX86` rules produce
  let s1 := (s.push (s.r (0 : BitVec 4).toNat)).adv 1
  let s2 := (s1.push (s1.r (2 : BitVec 4).toNat)).adv 1
  let s3 := (s2.write 0 (s2.r (10 : BitVec 4).toNat)).adv 3
  let s4 := (s3.write 2 (if (s3.r 0).msb then -1 else 0)).adv 2
  let q := s4.dividend.tdiv (s4.r 11).toInt
  let r := s4.dividend.tmod (s4.r 11).toInt
  let s5 := ((({ s4 with flags := ⟨none, none, none, none, none⟩ } : X86St).write 0
    (BitVec.ofInt 64 q)).write 2 (BitVec.ofInt 64 r)).adv 3
  let src : BitVec 4 := if rem then 2 else 0
  let s6 := (s5.write 10 (s5.r src.toNat)).adv 3
  let s7 := (s6.pop 2).adv 1
  let s8 := (s7.pop 0).adv 1
  -- register and memory facts along the way
  have r1 : ∀ k, k ≠ 4 → s1.r k = s.r k := by
    intro k hk; simp [s1, X86St.adv, X86St.push, X86St.write, Function.update, hk]
  have sp1 : s1.r 4 = s.r 4 - 8 := by simp [s1, X86St.adv, X86St.push, X86St.write]
  have r2 : ∀ k, k ≠ 4 → s2.r k = s.r k := by
    intro k hk
    rw [← r1 k hk]; simp [s2, X86St.adv, X86St.push, X86St.write, Function.update, hk]
  have sp2 : s2.r 4 = s.r 4 - 8 - 8 := by
    rw [← sp1]; simp [s2, X86St.adv, X86St.push, X86St.write]
  have mem2 : s2.mem = divRemSaved s.mem (s.r 4) (s.r 0) (s.r 2) := by
    simp [s2, s1, X86St.adv, X86St.push, X86St.write, Function.update, divRemSaved]
  have r4 : ∀ k, k ≠ 0 → k ≠ 2 → k ≠ 4 → s4.r k = s.r k := by
    intro k h0 h2 h4
    rw [← r2 k h4]; simp [s4, s3, X86St.adv, X86St.write, Function.update, h0, h2]
  have a4 : s4.r 0 = s.r 10 := by
    rw [← r2 10 (by decide)]; simp [s4, s3, X86St.adv, X86St.write, Function.update]
  have d4 : s4.r 2 = if (s.r 10).msb then -1 else 0 := by
    have : s3.r 0 = s.r 10 := by
      rw [← r2 10 (by decide)]; simp [s3, X86St.adv, X86St.write, Function.update]
    simp [s4, X86St.adv, X86St.write, Function.update, this]
  have sp4 : s4.r 4 = s.r 4 - 8 - 8 := by
    rw [← sp2]; simp [s4, s3, X86St.adv, X86St.write, Function.update]
  have mem4 : s4.mem = s2.mem := by simp [s4, s3, X86St.adv, X86St.write]
  have div4 : s4.r 11 = s.r 11 := r4 11 (by decide) (by decide) (by decide)
  have dividend : s4.dividend = (s.r 10).toInt := by
    simp only [X86St.dividend, d4, a4]
    exact cqo_dividend (s.r 10)
  have hz' : (s.r 11).toInt ≠ 0 := by
    intro h; apply hz; apply BitVec.toInt_inj.mp; rw [h]; decide
  have hq : q = (BitVec.sdiv (s.r 10) (s.r 11)).toInt := by
    simp only [q, dividend, div4]
    exact (BitVec.toInt_sdiv_of_ne_or_ne _ _ hov).symm
  have hr : r = (BitVec.srem (s.r 10) (s.r 11)).toInt := by
    simp only [r, dividend, div4]
    exact (BitVec.toInt_srem _ _).symm
  have qlo : -2 ^ 63 ≤ q := by rw [hq]; exact BitVec.le_toInt _
  have qhi : q < 2 ^ 63 := by rw [hq]; exact BitVec.toInt_lt
  have r5 : ∀ k, k ≠ 0 → k ≠ 2 → k ≠ 4 → s5.r k = s.r k := by
    intro k h0 h2 h4
    rw [← r4 k h0 h2 h4]; simp [s5, X86St.adv, X86St.write, Function.update, h0, h2]
  have v5 : s5.r src.toNat = divRemVal rem (s.r 10) (s.r 11) := by
    cases rem
    · have e0 : s5.r 0 = BitVec.ofInt 64 q := by
        simp [s5, X86St.adv, X86St.write, Function.update]
      have hs : src.toNat = 0 := by simp [src]
      rw [hs, e0, hq, BitVec.ofInt_toInt]; rfl
    · have e2 : s5.r 2 = BitVec.ofInt 64 r := by
        simp [s5, X86St.adv, X86St.write, Function.update]
      have hs : src.toNat = 2 := by simp [src]
      rw [hs, e2, hr, BitVec.ofInt_toInt]; rfl
  have sp5 : s5.r 4 = s.r 4 - 8 - 8 := by
    rw [← sp4]; simp [s5, X86St.adv, X86St.write, Function.update]
  have mem5 : s5.mem = s2.mem := by rw [← mem4]; simp [s5, X86St.adv, X86St.write]
  have sp6 : s6.r 4 = s.r 4 - 8 - 8 := by
    rw [← sp5]; simp [s6, X86St.adv, X86St.write, Function.update]
  have mem6 : s6.mem = s2.mem := by rw [← mem5]; simp [s6, X86St.adv, X86St.write]
  have mem7 : s7.mem = s2.mem := by rw [← mem6]; simp [s7, X86St.adv, X86St.pop, X86St.write]
  have sp7 : s7.r 4 = s.r 4 - 8 := by
    simp [s7, X86St.adv, X86St.pop, X86St.write, Function.update, sp6, sub_add_cancel]
  have rdx7 : s7.r 2 = s.r 2 := by
    have : s7.r 2 = s6.mem.read64 (s6.r 4) := by
      simp [s7, X86St.adv, X86St.pop, X86St.write, Function.update]
    rw [this, mem6, mem2, sp6, divRemSaved, Memory.read64_write64_same]
  have rax8 : s8.r 0 = s.r 0 := by
    have hread : (divRemSaved s.mem (s.r 4) (s.r 0) (s.r 2)).read64 (s.r 4 - 8) = s.r 0 := by
      have h := x86_read64_write64_nextIn (s.mem.write64 (s.r 4 - 8) (s.r 0)) (s.r 4 - 8 - 8) (s.r 2)
      rw [sub_add_cancel] at h
      rw [divRemSaved, h, Memory.read64_write64_same]
    have : s8.r 0 = s7.mem.read64 (s7.r 4) := by
      simp [s8, X86St.adv, X86St.pop, X86St.write, Function.update]
    rw [this, mem7, mem2, sp7, hread]
  have regs8 : s8.r = Function.update s.r 10 (divRemVal rem (s.r 10) (s.r 11)) := by
    funext k
    by_cases k0 : k = 0
    · subst k0; rw [rax8]; simp [Function.update]
    by_cases k2 : k = 2
    · subst k2
      rw [show s8.r 2 = s7.r 2 by simp [s8, X86St.adv, X86St.pop, X86St.write, Function.update],
        rdx7]
      simp [Function.update]
    by_cases k4 : k = 4
    · subst k4
      simp [s8, X86St.adv, X86St.pop, X86St.write, Function.update, sp7, sub_add_cancel]
    by_cases k10 : k = 10
    · subst k10
      have : s8.r 10 = s6.r 10 := by
        simp [s8, s7, X86St.adv, X86St.pop, X86St.write, Function.update]
      rw [this]
      simp [s6, X86St.adv, X86St.write, Function.update, v5]
    · have : s8.r k = s5.r k := by
        simp [s8, s7, s6, X86St.adv, X86St.pop, X86St.write, Function.update, k0, k2, k4, k10]
      rw [this, r5 k k0 k2 k4]
      simp [Function.update, k10]
  refine ⟨s8, ?_, ?_, regs8, ?_, ?_⟩
  · cases rem
    · have hb' : X86BytesAt code s.pc ([80#u8] ++ ([82#u8] ++ ([76#u8, 137#u8, 208#u8] ++
          ([72#u8, 153#u8] ++ ([73#u8, 247#u8, 251#u8] ++ ([73#u8, 137#u8, 194#u8] ++
          ([90#u8] ++ [88#u8]))))))) := hb
      exact x86_run_consIn hb' decode_push_rax ExecX86.push rfl fun h2 =>
        x86_run_consIn h2 decode_push_rdx ExecX86.push rfl fun h3 =>
        x86_run_consIn h3 decode_mov_rax_r10 ExecX86.movRR rfl fun h4 =>
        x86_run_consIn h4 decode_cqo ExecX86.cqo rfl fun h5 =>
        x86_run_consIn h5 decode_idiv_r11
          (ExecX86.idiv (show (s4.r 11).toInt ≠ 0 by rw [div4]; exact hz') qlo qhi) rfl fun h6 =>
        x86_run_consIn h6 decode_mov_r10_rax ExecX86.movRR rfl fun h7 =>
        x86_run_consIn h7 decode_pop_rdx ExecX86.pop rfl fun h8 =>
        x86_run_lastIn h8 decode_pop_rax ExecX86.pop
    · have hb' : X86BytesAt code s.pc ([80#u8] ++ ([82#u8] ++ ([76#u8, 137#u8, 208#u8] ++
          ([72#u8, 153#u8] ++ ([73#u8, 247#u8, 251#u8] ++ ([73#u8, 137#u8, 210#u8] ++
          ([90#u8] ++ [88#u8]))))))) := hb
      exact x86_run_consIn hb' decode_push_rax ExecX86.push rfl fun h2 =>
        x86_run_consIn h2 decode_push_rdx ExecX86.push rfl fun h3 =>
        x86_run_consIn h3 decode_mov_rax_r10 ExecX86.movRR rfl fun h4 =>
        x86_run_consIn h4 decode_cqo ExecX86.cqo rfl fun h5 =>
        x86_run_consIn h5 decode_idiv_r11
          (ExecX86.idiv (show (s4.r 11).toInt ≠ 0 by rw [div4]; exact hz') qlo qhi) rfl fun h6 =>
        x86_run_consIn h6 decode_mov_r10_rdx ExecX86.movRR rfl fun h7 =>
        x86_run_consIn h7 decode_pop_rdx ExecX86.pop rfl fun h8 =>
        x86_run_lastIn h8 decode_pop_rax ExecX86.pop
  · simp only [s8, s7, s6, s5, s4, s3, s2, s1, X86St.adv, X86St.pop, X86St.push, X86St.write] <;>
      omega
  · rw [show s8.mem = s7.mem by simp [s8, X86St.adv, X86St.pop, X86St.write], mem7, mem2]
  · simp [s8, s7, s6, s5, X86St.adv, X86St.pop, X86St.write]

/-- `MachOp::DivRem` on x86-64 from a related state: the (unique, `x86_exec_det`) run ends related
to the Mach effect, with every arithmetic flag undefined (`idiv` leaves them `none`). -/
theorem x86_divrem_run_relIn (rem : Bool) {code : List Std.U8} {s : X86St} {m : MState}
    (hb : X86BytesAt code s.pc (divRemBytes rem)) (hr : RegsRelX86 m s)
    (hdef : EffPre (.DivRem rem) m) (henv : m.env.div = some ⟨10, 11, true⟩) :
    ∃ t, RunWithin (x86LTS code) X86St.pc s.pc (s.pc + (divRemBytes rem).length) s t ∧
      t.pc = s.pc + (divRemBytes rem).length ∧
      t.flags.cf = none ∧ RegsRelX86 (effOp (.DivRem rem) m) t := by
  have h0 : s.r 0 = m.regs 0 := hr.regs 0 (by decide)
  have h2 : s.r 2 = m.regs 2 := hr.regs 2 (by decide)
  have h4 : s.r 4 = m.regs 4 := hr.regs 4 (by decide)
  have h10 : s.r 10 = m.regs 10 := hr.regs 10 (by decide)
  have h11 : s.r 11 = m.regs 11 := hr.regs 11 (by decide)
  simp only [EffPre, MState.divDefined, MState.divCfg, henv, Option.getD_some, Option.isSome_some,
    true_and] at hdef
  obtain ⟨hz, hov⟩ := hdef
  obtain ⟨t, run, pc, regs, mem, flags⟩ :=
    x86_divrem_runIn code s rem hb (by rw [h11]; exact hz) (by rw [h10, h11]; exact hov)
  refine ⟨t, by rw [divRemBytes_length]; exact run, by rw [pc, divRemBytes_length], by rw [flags], ?_⟩
  simp only [effOp, MState.divRem, MState.divCfg, henv, Option.getD_some, ite_true]
  refine ⟨fun r hr' => ?_, fun a b hab => ?_, ?_, fun ov hov' => ?_, fun src hs => ?_⟩
  · rw [regs]
    by_cases hr10 : r = 10
    · subst hr10; simp [MState.set, MState.setFlags, h10, h11]
    · simp [MState.set, MState.setFlags, Function.update, hr10, hr.tracked r hr']
  · simp [MState.set, MState.setFlags] at hab
  · rw [mem, hr.mem, h4, h0, h2]; simp [MState.set, MState.setFlags, divRemSaved]
  · simp [MState.set, MState.setFlags] at hov'
  · simp [MState.set, MState.setFlags] at hs

/-- `MachOp::DivRem` on x86-64 as a block. -/
theorem x86_divrem_blockIn (rem : Bool) :
    BlockInX86 (divRemBytes rem) (effOp (.DivRem rem))
      (fun m => EffPre (.DivRem rem) m ∧ m.env.div = some ⟨10, 11, true⟩) := by
  intro code s m hb hr ⟨hdef, henv⟩
  obtain ⟨t, run, pc, -, rel⟩ := x86_divrem_run_relIn rem hb hr hdef henv
  exact ⟨t, run, pc, rel⟩


/-! ## `FloatNeg` -/

theorem x86_fs1_relIn {m s} (h : RegsRelX86 m s) (v : BitVec 64) :
    RegsRelX86 (m.set 47 v) (s.writeXmm 15 v) := by
  have := xmm_write_keep h (47#u8) v (by unfold X86Fpr; decide)
  rwa [show (47#u8 : Std.U8).bv.setWidth 4 = 15#4 by decide] at this

theorem x86_fneg_mask_blockIn :
    BlockInX86 (fnegOnesBytes ++ fnegShiftBytes) (fun m => m.set 47 signMask) := by
  intro code s m hall h _
  obtain ⟨pre, post, hcode, hpc⟩ := hall
  have hb1 : X86BytesAt code s.pc fnegOnesBytes :=
    ⟨pre, fnegShiftBytes ++ post, by simpa [List.append_assoc] using hcode, hpc⟩
  have hx1 := ExecX86.pcmpeqd (n := fnegOnesBytes.length) (s := s) (d := 15) (r := 15)
  rw [pcmpeqdLow_self] at hx1
  let t := (s.writeXmm 15 (BitVec.allOnes 64)).adv fnegOnesBytes.length
  have hb2 : X86BytesAt code t.pc fnegShiftBytes :=
    ⟨pre ++ fnegOnesBytes, post, by simpa [List.append_assoc] using hcode,
      by simp [t, X86St.adv, X86St.writeXmm, hpc]⟩
  have hx2 := ExecX86.psllq (n := fnegShiftBytes.length) (s := t) (r := 15) (amt := 63)
  have hx : t.xmm 15 = BitVec.allOnes 64 := by
    simp [t, X86St.xmm, X86St.adv, X86St.writeXmm]
  have hv : ∀ x : BitVec 64, x = BitVec.allOnes 64 →
      (if BitVec.toNat (63 : BitVec 8) < 64 then x <<< BitVec.toNat (63 : BitVec 8) else 0) =
        signMask := by
    rintro x rfl; decide
  rw [hv _ hx] at hx2
  have run2 := x86_run_lastIn hb2 fneg_shift_decode hx2
  have hpc1 : t.pc = s.pc + fnegOnesBytes.length := by simp [t, X86St.adv, X86St.writeXmm]
  have run := x86_run_consIn (bs := fnegOnesBytes) (rest := fnegShiftBytes)
    ⟨pre, post, hcode, hpc⟩ fneg_ones_decode hx1 hpc1 (fun _ => run2)
  refine ⟨_, run, ?_, ?_⟩
  · simp [t, X86St.adv, X86St.writeXmm, fnegOnesBytes, fnegShiftBytes] <;> omega
  · have := x86_fs1_relIn (x86_fs1_relIn h (BitVec.allOnes 64)) signMask
    simpa [t, RegsRelX86, X86St.adv, X86St.writeXmm, MState.set, Function.update_idem] using this

theorem x86_xorpd_fs1_blockIn {bs : List Std.U8} {d : Std.U8} (hd : X86Fpr d.val)
    (dec : decodeX86 (bs.map (·.bv)) =
      some ⟨0x66, false, [0x0F, 0x57], d.bv.setWidth 4, some (.reg 15), []⟩) :
    BlockInX86 bs (fun m => m.set d.val (m.regs d.val ^^^ m.regs 47)) := by
  refine x86_blockIn_one' dec (fun _ _ _ _ => x86_not_nanSelf_of_pfx_ne (by simp)) ?_
  intro s m h _
  refine ⟨_, ExecX86.xorpd, rfl, ?_⟩
  have h47 : s.xmm 15 = m.regs 47 := h.tracked 47 (.inr (by unfold X86Fpr; decide))
  simpa only [RegsRelX86, xmm_rel h hd, h47, X86St.adv] using
    xmm_write_keep h d (m.regs d.val ^^^ m.regs 47) hd

theorem x86_fneg_effIn (m : MState) {d s : Nat} (hd : d ≠ 47) (hs : s ≠ 47)
    (henv : m.fnegScratch = some 47) :
    (let m1 := m.set 47 signMask
     let m2 := m1.set d (m1.regs s)
     m2.set d (m2.regs d ^^^ m2.regs 47)) = m.floatNeg d s := by
  simp only [MState.floatNeg, henv, MState.set]
  congr 1
  funext r
  by_cases hrd : r = d
  · subst hrd; simp [Function.update, hd, hs]
  · by_cases hr47 : r = 47
    · subst hr47; simp [Function.update, hrd]
    · simp [Function.update, hrd, hr47]

theorem x86_floatNeg_blockIn {mid post : List Std.U8} {d s : Std.U8}
    (hd : X86Fpr d.val) (hs : X86Fpr s.val)
    (hmid : (d = s ∧ mid = []) ∨
      (d ≠ s ∧ decodeX86 (mid.map (·.bv)) = some (movapsInst d s)))
    (hpost : decodeX86 (post.map (·.bv)) =
      some ⟨0x66, false, [0x0F, 0x57], d.bv.setWidth 4, some (.reg 15), []⟩) :
    BlockInX86 (fnegOnesBytes ++ fnegShiftBytes ++ mid ++ post) (effOp (.FloatNeg d s))
      (fun m => EffPre (.FloatNeg d s) m ∧ m.env.fneg = some ⟨some 47⟩) := by
  have scratch {m : MState} (henv : m.env.fneg = some ⟨some 47⟩) : m.fnegScratch = some 47 := by
    simp [MState.fnegScratch, henv]
  rcases hmid with ⟨rfl, rfl⟩ | ⟨_, hmov⟩
  · rw [List.append_nil]
    refine BlockInX86.congr (BlockInX86.seq x86_fneg_mask_blockIn (x86_xorpd_fs1_blockIn hd hpost)
      (fun _ _ => ⟨trivial, trivial⟩)) ?_
    intro m hm
    have h47 := hm.1.2 47 (scratch hm.2)
    rw [effOp, ← x86_fneg_effIn m h47.1 h47.2 (scratch hm.2)]
    simp [MState.set]
  · have inner := BlockInX86.seq (en := fun _ => True) x86_fneg_mask_blockIn
      (x86_movaps_blockIn hd hs hmov) (fun _ _ => ⟨trivial, trivial⟩)
    refine BlockInX86.congr (BlockInX86.seq inner (x86_xorpd_fs1_blockIn hd hpost)
      (fun _ _ => ⟨trivial, trivial⟩)) ?_
    intro m hm
    have h47 := hm.1.2 47 (scratch hm.2)
    exact (x86_fneg_effIn m h47.1 h47.2 (scratch hm.2)).symm

/-! ## `PrimDesc` -/

theorem x86_primDesc_blockIn (d : Std.U8) (l : Std.U32) (id : BitVec 32) (hd : d.val < 16) :
    BlockInX86 (primIdBytes d id) (effOp (.PrimDesc d l))
      (fun m => EffPre (.PrimDesc d l) m ∧ m.env.prims l = id.setWidth 64) := by
  obtain ⟨i, hdec, hpfx, himm⟩ := prim_id_decode d id
  refine x86_blockIn_one' hdec (fun _ _ _ _ => x86_not_nanSelf_of_pfx_ne (by rw [hpfx]; decide)) ?_
  intro s m hr ⟨_, hid⟩
  refine ⟨_, ExecX86.movRI hpfx himm, rfl, ?_⟩
  simp only [effOp, hid]
  exact ⟨x86_write_regs hr d _ hd, hr.cmp, hr.mem, hr.overflow, hr.xflags⟩

open Result in
theorem x86_emit_floatNegIn (e : Em) (st : encode.x86_64.OpsState) (ops : Slice mach.MachOp)
    (i : Std.Usize) (pb : Std.U32) (d s : Std.U8) (hop : ops.val[i.val]? = some (.FloatNeg d s))
    (hd : X86Fpr d.val) (hs : X86Fpr s.val) (h : e.buf.val.length + 21 ≤ U32.max) :
    ∃ e' bs, encode.x86_64.emit_op e st ops i pb = ok (1#usize, e', st) ∧
      e'.buf.val = e.buf.val ++ bs ∧ bs.length ≤ 21 ∧
      BlockInX86 bs (effOp (.FloatNeg d s))
        (fun m => EffPre (.FloatNeg d s) m ∧ m.env.fneg = some ⟨some 47⟩) := by
  unfold encode.x86_64.emit_op
  rw [slice_index_ok' ops i _ hop, bind_ok]
  obtain ⟨e1, he1, hb1⟩ := fneg_ones_emits e (by omega)
  obtain ⟨e2, he2, hb2⟩ := fneg_shift_emits e1 (by rw [hb1]; simp [fnegOnesBytes]; omega)
  have hl2 : e2.buf.val.length = e.buf.val.length + 11 := by
    rw [hb2, hb1]; simp [fnegOnesBytes, fnegShiftBytes]
  have fs1 : (encode.x86_64.XMM_FS1).bv.setWidth 4 = 15#4 := by
    unfold encode.x86_64.XMM_FS1; decide
  by_cases halias : d = s
  · subst halias
    obtain ⟨bs, ⟨e4, he4, hb4⟩, hlen, hdec⟩ := xorpd_spec e2 d encode.x86_64.XMM_FS1 (by omega)
    rw [fs1] at hdec
    refine ⟨e4, fnegOnesBytes ++ fnegShiftBytes ++ [] ++ bs, ?_, ?_, ?_,
      x86_floatNeg_blockIn hd hd (.inl ⟨rfl, rfl⟩) hdec⟩
    · simp [he1, he2, he4]
    · rw [hb4, hb2, hb1]; simp
    · simp [fnegOnesBytes, fnegShiftBytes]; omega
  · obtain ⟨⟨e3, he3, hb3⟩, hd3⟩ := movaps_spec e2 d s (by omega)
    have hl3 := rr2Bytes_bound false 40#u8 d s false
    obtain ⟨bs, ⟨e4, he4, hb4⟩, hlen, hdec⟩ := xorpd_spec e3 d encode.x86_64.XMM_FS1 (by
      rw [hb3, List.length_append, hl2]; omega)
    rw [fs1] at hdec
    refine ⟨e4, fnegOnesBytes ++ fnegShiftBytes ++ rr2Bytes false 40#u8 d s false ++ bs, ?_, ?_, ?_,
      x86_floatNeg_blockIn hd hs (.inr ⟨halias, hd3⟩) hdec⟩
    · simp [he1, he2, halias, he3, he4]
    · rw [hb4, hb3, hb2, hb1]; simp
    · simp [fnegOnesBytes, fnegShiftBytes]; omega

end BeamcProofs.Sim
