/- The fifteen bytes of the x86-64 `DivRem` expansion compute the signed quotient or remainder
of `r10` by `r11` into `r10`, restore RAX, RDX and RSP, and leave the saved words below RSP. -/
import BeamcProofs.Sim.MachToIsa.X86Block
import BeamcProofs.Sim.MachToIsa.SpillReadWrite
import BeamcProofs.EncodeX86.DivRem

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach

/-- Run one decoded instruction at the head of a byte run, then the rest. -/
private theorem run_cons {code : List Std.U8} {s t u : X86St} {bs rest : List Std.U8} {i : Inst}
    (hb : X86BytesAt code s.pc (bs ++ rest)) (hd : decodeX86 (bs.map (·.bv)) = some i)
    (hx : ExecX86 bs.length s i t) (ht : t.pc = s.pc + bs.length)
    (hrest : X86BytesAt code t.pc rest → Star (x86LTS code) t [] u) :
    Star (x86LTS code) s [] u := by
  obtain ⟨pre, post, hc, hl⟩ := hb
  have h1 : X86BytesAt code s.pc bs := ⟨pre, rest ++ post, by simp [hc], hl⟩
  have h2 : X86BytesAt code t.pc rest := ⟨pre ++ bs, post, by simp [hc], by simp [ht, hl]⟩
  exact (x86_run_one h1 hd hx).trans (hrest h2)

private theorem run_last {code : List Std.U8} {s t : X86St} {bs : List Std.U8} {i : Inst}
    (hb : X86BytesAt code s.pc bs) (hd : decodeX86 (bs.map (·.bv)) = some i)
    (hx : ExecX86 bs.length s i t) : Star (x86LTS code) s [] t :=
  x86_run_one hb hd hx

/-- After `cqo`, `RDX:RAX` is the sign extension of `RAX`. -/
theorem cqo_dividend (a : BitVec 64) :
    (if a.msb then (-1 : BitVec 64) else 0).toInt * 2 ^ 64 + (a.toNat : Int) = a.toInt := by
  have neg : (-1 : BitVec 64).toInt = -1 := by decide
  rw [BitVec.toInt_eq_msb_cond a]
  cases a.msb
  · simp
  · simp only [↓reduceIte, neg]
    ring

private theorem read64_write64_next (mem : Memory) (base word : BitVec 64) :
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

/-- The machine memory after the two `push`es: old RAX at `RSP-8`, old RDX at `RSP-16`. -/
def divRemSaved (mem : Memory) (rsp rax rdx : BitVec 64) : Memory :=
  (mem.write64 (rsp - 8) rax).write64 (rsp - 8 - 8) rdx

/-- `push rax; push rdx; mov rax, r10; cqo; idiv r11; mov r10, rdx|rax; pop rdx; pop rax`
leaves every register but `r10` as it was, `r10` the quotient or remainder, the two saved words
below `RSP`, and the arithmetic flags undefined (`cf` is whatever `idiv` left). -/
theorem x86_divrem_run (code : List Std.U8) (s : X86St) (rem cf : Bool)
    (hb : X86BytesAt code s.pc (divRemBytes rem)) (hz : s.r 11 ≠ 0)
    (hov : s.r 10 ≠ BitVec.intMin 64 ∨ s.r 11 ≠ -1) :
    ∃ t, Star (x86LTS code) s [] t ∧ t.pc = s.pc + 15 ∧
      t.r = Function.update s.r 10 (divRemVal rem (s.r 10) (s.r 11)) ∧
      t.mem = divRemSaved s.mem (s.r 4) (s.r 0) (s.r 2) ∧
      t.flags = ⟨none, none, cf, none, none⟩ := by
  -- the intermediate states, in the shapes the `ExecX86` rules produce
  let s1 := (s.push (s.r (0 : BitVec 4).toNat)).adv 1
  let s2 := (s1.push (s1.r (2 : BitVec 4).toNat)).adv 1
  let s3 := (s2.write 0 (s2.r (10 : BitVec 4).toNat)).adv 3
  let s4 := (s3.write 2 (if (s3.r 0).msb then -1 else 0)).adv 2
  let q := s4.dividend.tdiv (s4.r 11).toInt
  let r := s4.dividend.tmod (s4.r 11).toInt
  let s5 := ((({ s4 with flags := ⟨none, none, cf, none, none⟩ } : X86St).write 0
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
      have h := read64_write64_next (s.mem.write64 (s.r 4 - 8) (s.r 0)) (s.r 4 - 8 - 8) (s.r 2)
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
      exact run_cons hb' decode_push_rax ExecX86.push rfl fun h2 =>
        run_cons h2 decode_push_rdx ExecX86.push rfl fun h3 =>
        run_cons h3 decode_mov_rax_r10 ExecX86.movRR rfl fun h4 =>
        run_cons h4 decode_cqo ExecX86.cqo rfl fun h5 =>
        run_cons h5 decode_idiv_r11
          (ExecX86.idiv (cf := cf) (show (s4.r 11).toInt ≠ 0 by rw [div4]; exact hz') qlo qhi) rfl fun h6 =>
        run_cons h6 decode_mov_r10_rax ExecX86.movRR rfl fun h7 =>
        run_cons h7 decode_pop_rdx ExecX86.pop rfl fun h8 =>
        run_last h8 decode_pop_rax ExecX86.pop
    · have hb' : X86BytesAt code s.pc ([80#u8] ++ ([82#u8] ++ ([76#u8, 137#u8, 208#u8] ++
          ([72#u8, 153#u8] ++ ([73#u8, 247#u8, 251#u8] ++ ([73#u8, 137#u8, 210#u8] ++
          ([90#u8] ++ [88#u8]))))))) := hb
      exact run_cons hb' decode_push_rax ExecX86.push rfl fun h2 =>
        run_cons h2 decode_push_rdx ExecX86.push rfl fun h3 =>
        run_cons h3 decode_mov_rax_r10 ExecX86.movRR rfl fun h4 =>
        run_cons h4 decode_cqo ExecX86.cqo rfl fun h5 =>
        run_cons h5 decode_idiv_r11
          (ExecX86.idiv (cf := cf) (show (s4.r 11).toInt ≠ 0 by rw [div4]; exact hz') qlo qhi) rfl fun h6 =>
        run_cons h6 decode_mov_r10_rdx ExecX86.movRR rfl fun h7 =>
        run_cons h7 decode_pop_rdx ExecX86.pop rfl fun h8 =>
        run_last h8 decode_pop_rax ExecX86.pop
  · simp only [s8, s7, s6, s5, s4, s3, s2, s1, X86St.adv, X86St.pop, X86St.push, X86St.write] <;>
      omega
  · rw [show s8.mem = s7.mem by simp [s8, X86St.adv, X86St.pop, X86St.write], mem7, mem2]
  · simp [s8, s7, s6, s5, X86St.adv, X86St.pop, X86St.write]

/-- `MachOp::DivRem` on x86-64 for **every** value `idiv` leaves in the undefined CF: whichever
of `ExecX86.idiv`'s outcomes the hardware takes, the run ends related to the Mach effect. -/
theorem x86_divrem_block_every_cf (rem cf : Bool) {code : List Std.U8} {s : X86St} {m : MState}
    (hb : X86BytesAt code s.pc (divRemBytes rem)) (hr : RegsRelX86 m s)
    (hdef : EffPre (.DivRem rem) m) (henv : m.env.div = some ⟨10, 11, true⟩) :
    ∃ t, Star (x86LTS code) s [] t ∧ t.pc = s.pc + (divRemBytes rem).length ∧
      t.flags.cf = cf ∧ RegsRelX86 (effOp (.DivRem rem) m) t := by
  have h0 : s.r 0 = m.regs 0 := hr.regs 0 (by decide)
  have h2 : s.r 2 = m.regs 2 := hr.regs 2 (by decide)
  have h4 : s.r 4 = m.regs 4 := hr.regs 4 (by decide)
  have h10 : s.r 10 = m.regs 10 := hr.regs 10 (by decide)
  have h11 : s.r 11 = m.regs 11 := hr.regs 11 (by decide)
  simp only [EffPre, MState.divDefined, MState.divCfg, henv, Option.getD_some, Option.isSome_some,
    true_and] at hdef
  obtain ⟨hz, hov⟩ := hdef
  obtain ⟨t, run, pc, regs, mem, flags⟩ :=
    x86_divrem_run code s rem cf hb (by rw [h11]; exact hz) (by rw [h10, h11]; exact hov)
  refine ⟨t, run, by rw [pc, divRemBytes_length], by rw [flags], ?_⟩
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

/-- `MachOp::DivRem` on x86-64 as a block (the run with CF cleared; `x86_divrem_block_every_cf`
gives every CF). -/
theorem x86_divrem_block (rem : Bool) :
    BlockX86 (divRemBytes rem) (effOp (.DivRem rem))
      (fun m => EffPre (.DivRem rem) m ∧ m.env.div = some ⟨10, 11, true⟩) := by
  intro code s m hb hr ⟨hdef, henv⟩
  obtain ⟨t, run, pc, -, rel⟩ := x86_divrem_block_every_cf rem false hb hr hdef henv
  exact ⟨t, run, pc, rel⟩

end BeamcProofs.Sim

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 Result

/-- The `DivRem` arm of the extracted `emit_op` appends exactly `divRemBytes rem`. -/
theorem x86_emit_divrem (e : Em) (st : encode.x86_64.OpsState) (ops : Slice mach.MachOp)
    (i : Std.Usize) (pb : Std.U32) (rem : Bool) (hop : ops.val[i.val]? = some (.DivRem rem))
    (h : e.buf.val.length + 15 ≤ U32.max) :
    ∃ e', encode.x86_64.emit_op e st ops i pb = ok (1#usize, e', st) ∧
      e'.buf.val = e.buf.val ++ divRemBytes rem := by
  unfold encode.x86_64.emit_op
  rw [slice_index_ok' ops i _ hop, bind_ok]
  obtain ⟨e8, hb, hrun⟩ := divrem_run e rem h (fun e8 => (ok (1#usize, e8, st) : Result _))
  refine ⟨e8, ?_, hb⟩
  cases rem <;> exact hrun

end BeamcProofs.Sim
