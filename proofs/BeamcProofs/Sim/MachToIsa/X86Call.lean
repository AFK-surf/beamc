/- Instruction-level runs of the x86-64 call ops (`CallFunc`, `TailJmpFunc`, and the `CallRt`
prefix up to and including its call) over the bytes `X86CallEmit` proves the production emitter
appends, with the rel32 field holding any displacement whose `x86Target` is `t` (the value the
`FuncFixup` / `RtCall` relocation resolves to). -/
import BeamcProofs.Sim.MachToIsa.X86CallEmit
import BeamcProofs.Sim.MachToIsa.X86Frame

open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach

/-- `call rel32` executes as one near call to `t`. -/
theorem x86_call32_exec (s : X86St) (d : BitVec 32) (t : Nat) (ht : x86Target s.pc 5 d = some t) :
    ExecX86 (call32Bytes d).length s ⟨0, false, [0xE8], 0, none, (le32 d).map (·.bv)⟩ (s.call 5 t) := by
  rw [call32Bytes_length]
  simp only [le32, List.map_cons, List.map_nil]
  apply ExecX86.call
  convert ht using 2
  exact le32val_le32 d

/-- `CallFunc` (`E8 rel32`, rel32 resolved to `t`): one `call` step: `pc := t`, `rsp -= 8`,
`[rsp'] :=` the address after the call; other registers, flags unchanged. -/
theorem x86_callFunc_run (code : List Std.U8) (s : X86St) (d : BitVec 32) (t : Nat)
    (hb : X86BytesAt code s.pc (call32Bytes d)) (ht : x86Target s.pc 5 d = some t) :
    ∃ u, Star (x86LTS code) s [] u ∧ u.pc = t ∧
      u.r = Function.update s.r 4 (s.r 4 - 8) ∧
      u.mem = s.mem.write64 (s.r 4 - 8) (BitVec.ofNat 64 (s.pc + 5)) ∧ u.flags = s.flags := by
  refine ⟨s.call 5 t, x86_run_one hb (decode_call32 d) (x86_call32_exec s d t ht), rfl, ?_, rfl, rfl⟩
  simp [X86St.call, X86St.write, toNat_four4]

/-- `TailJmpFunc` (`E9 rel32`, rel32 resolved to `t`): `pc := t`, nothing else changes. -/
theorem x86_tailJmpFunc_run (code : List Std.U8) (s : X86St) (d : BitVec 32) (t : Nat)
    (hb : X86BytesAt code s.pc (jmp32Bytes d)) (ht : x86Target s.pc 5 d = some t) :
    Star (x86LTS code) s [] { s with pc := t } := by
  refine x86_run_one hb (decode_jmp32 d) ?_
  rw [jmp32Bytes_length]
  simp only [le32, List.map_cons, List.map_nil]
  apply ExecX86.jmp
  convert ht using 2
  exact le32val_le32 d

/-- `CallInd r` (`call r64`, the bytes `x86_emit_callInd` gives): one `call` step to the
register's value read before RSP changes: `pc := (s.r r).toNat`, `rsp -= 8`, `[rsp'] :=` the
address after the call; other registers, flags unchanged. -/
theorem x86_callInd_run (code : List Std.U8) (s : X86St) (r : Std.U8) (hr16 : r.val < 16)
    (bs : List Std.U8) (hb : X86BytesAt code s.pc bs)
    (hd : decodeX86 (bs.map (·.bv)) = some ⟨0, false, [0xFF], 2, some (.reg (r.bv.setWidth 4)), []⟩) :
    ∃ u, Star (x86LTS code) s [] u ∧ u.pc = (s.r r.val).toNat ∧
      u.r = Function.update s.r 4 (s.r 4 - 8) ∧
      u.mem = s.mem.write64 (s.r 4 - 8) (BitVec.ofNat 64 (s.pc + bs.length)) ∧
      u.flags = s.flags := by
  refine ⟨_, x86_run_one hb hd ExecX86.callReg, ?_, ?_, rfl, rfl⟩
  · simp [X86St.call, x86_reg4 r hr16]
  · simp [X86St.call, X86St.write, toNat_four4]

/-! ## `CallRt` prefix -/

theorem decode_store_r13_r15_0 :
    decodeX86 [77#8, 137#8, 47#8] = some ⟨0, true, [0x89], 13, some (.mem 15 0), []⟩ := by
  decide
theorem decode_store_r14_r15_32 :
    decodeX86 [77#8, 137#8, 119#8, 32#8] = some ⟨0, true, [0x89], 14, some (.mem 15 32), []⟩ := by
  decide
theorem decode_store_r11_r15_80 :
    decodeX86 [77#8, 137#8, 95#8, 80#8] = some ⟨0, true, [0x89], 11, some (.mem 15 80), []⟩ := by
  decide

theorem callRtPrefix_split (d : BitVec 32) :
    callRtPrefixBytes ++ call32Bytes d =
      [77#u8, 137#u8, 47#u8] ++ ([77#u8, 137#u8, 119#u8, 32#u8] ++ ([73#u8, 137#u8, 103#u8, 88#u8] ++
      (leaRipBytes 11#u8 13 ++ ([77#u8, 137#u8, 95#u8, 80#u8] ++ ([73#u8, 139#u8, 103#u8, 24#u8] ++
      call32Bytes d))))) := by
  simp [callRtPrefixBytes]

theorem far_ctx (b : BitVec 64) (x y : Nat) (hx : x < 256) (hy : y < 256)
    (h : x + 8 ≤ y ∨ y + 8 ≤ x) :
    Far (b + BitVec.ofNat 64 x) (b + BitVec.ofNat 64 y) := by
  have e : b + BitVec.ofNat 64 x - (b + BitVec.ofNat 64 y) = BitVec.ofNat 64 x - BitVec.ofNat 64 y := by
    abel
  unfold Far
  rw [e, BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show y < 2 ^ 64 by omega)]
  omega

theorem toNat_eleven4 : (11 : BitVec 4).toNat = 11 := rfl
theorem toNat_thirteen4 : (13 : BitVec 4).toNat = 13 := rfl
theorem toNat_fourteen4 : (14 : BitVec 4).toNat = 14 := rfl

/-- The `ctx` writes of the `CallRt` prefix: heap top (`[r15+0]` := `r13`), reductions
(`[r15+32]` := `r14`), saved SP (`[r15+88]` := `rsp`), saved PC (`[r15+80]` := `ra`). -/
def callRtCtxMem (s : X86St) (ra : BitVec 64) : Memory :=
  (((s.mem.write64 (s.r 15) (s.r 13)).write64 (s.r 15 + 32) (s.r 14)).write64 (s.r 15 + 88)
    (s.r 4)).write64 (s.r 15 + 80) ra

/-- `CallRt` up to and including its call (rel32 resolved to `tgt`, the runtime symbol): the
`ctx` heap-top, reductions, saved-SP and saved-PC fields are written (`callRtCtxMem`, with the
saved PC the return address `ra = pc + 31`, the address after the call), `r11 := ra`, RSP is
switched to the OS stack `os = [r15+24]` (read from the entry memory: field 24 is disjoint from
the four written fields), and the call pushes `ra` at `os - 8`. Flags are unchanged. -/
theorem x86_callRt_prefix_run (code : List Std.U8) (s : X86St) (d : BitVec 32) (tgt : Nat)
    (hb : X86BytesAt code s.pc (callRtPrefixBytes ++ call32Bytes d))
    (ht : x86Target (s.pc + 26) 5 d = some tgt) :
    ∃ u, Star (x86LTS code) s [] u ∧ u.pc = tgt ∧
      u.r = Function.update (Function.update s.r 11 (BitVec.ofNat 64 (s.pc + 31))) 4
        (s.mem.read64 (s.r 15 + 24) - 8) ∧
      u.mem = (callRtCtxMem s (BitVec.ofNat 64 (s.pc + 31))).write64
        (s.mem.read64 (s.r 15 + 24) - 8) (BitVec.ofNat 64 (s.pc + 31)) ∧
      u.flags = s.flags := by
  rw [callRtPrefix_split] at hb
  set ra := BitVec.ofNat 64 (s.pc + 31) with hra
  have h11 : ((11#u8 : Std.U8).bv.setWidth 4) = (11 : BitVec 4) := by decide
  have hdl := lea_rip_decode 11#u8 13
  rw [h11] at hdl
  let s1 : X86St := ({ s with mem := s.mem.write64 (s.addr 15 0) (s.r (13 : BitVec 4).toNat) }).adv 3
  let s2 : X86St := ({ s1 with mem := s1.mem.write64 (s1.addr 15 32) (s1.r (14 : BitVec 4).toNat) }).adv 4
  let s3 : X86St := ({ s2 with mem := s2.mem.write64 (s2.addr 15 88) (s2.r (4 : BitVec 4).toNat) }).adv 4
  let v4 : BitVec 64 := BitVec.ofNat 64 (s3.pc + 7) + (13 : BitVec 32).signExtend 64
  let s4 : X86St := (s3.write 11 v4).adv 7
  let s5 : X86St := ({ s4 with mem := s4.mem.write64 (s4.addr 15 80) (s4.r (11 : BitVec 4).toNat) }).adv 4
  let s6 : X86St := (s5.write 4 (s5.mem.read64 (s5.addr 15 24))).adv 4
  have p6 : s6.pc = s.pc + 26 := rfl
  have hbig : X86BytesAt code s.pc ([77#u8, 137#u8, 47#u8] ++ ([77#u8, 137#u8, 119#u8, 32#u8] ++
      ([73#u8, 137#u8, 103#u8, 88#u8] ++ (leaRipBytes 11#u8 13 ++ ([77#u8, 137#u8, 95#u8, 80#u8] ++
      ([73#u8, 139#u8, 103#u8, 24#u8] ++ call32Bytes d)))))) := hb
  have run : Star (x86LTS code) s [] (s6.call 5 tgt) := by
    refine run_cons hbig decode_store_r13_r15_0 ExecX86.store64 rfl fun hb1 => ?_
    refine run_cons hb1 decode_store_r14_r15_32 ExecX86.store64 rfl fun hb2 => ?_
    refine run_cons hb2 decode_store_rsp_r15 ExecX86.store64 rfl fun hb3 => ?_
    refine run_cons (t := s4) hb3 hdl (by rw [leaRipBytes_length]; exact ExecX86.leaRip) rfl
      fun hb4 => ?_
    refine run_cons hb4 decode_store_r11_r15_80 ExecX86.store64 rfl fun hb5 => ?_
    refine run_cons hb5 decode_load_rsp_r15_24 ExecX86.load64 rfl fun hb6 => ?_
    exact x86_run_one hb6 (decode_call32 d) (x86_call32_exec s6 d tgt (by rw [p6]; exact ht))
  have hv : v4 = ra := by
    show BitVec.ofNat 64 (s.pc + 11 + 7) + (13 : BitVec 32).signExtend 64 = ra
    rw [hra]
    apply BitVec.eq_of_toNat_eq
    have : ((13 : BitVec 32).signExtend 64) = BitVec.ofNat 64 13 := by decide
    rw [this, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  have r5 : s5.r = Function.update s.r 11 ra := by
    show Function.update s.r (11 : BitVec 4).toNat v4 = _
    rw [hv]; rfl
  have e0 : (0 : BitVec 32).signExtend 64 = 0 := by decide
  have e32 : (32 : BitVec 32).signExtend 64 = 32 := by decide
  have e80 : (80 : BitVec 32).signExtend 64 = 80 := by decide
  have m5 : s5.mem = callRtCtxMem s ra := by
    show ((((s.mem.write64 (s.r 15 + (0 : BitVec 32).signExtend 64) (s.r 13)).write64
      (s.r 15 + (32 : BitVec 32).signExtend 64) (s.r 14)).write64
      (s.r 15 + (88 : BitVec 32).signExtend 64) (s.r 4)).write64
      (s.r 15 + (80 : BitVec 32).signExtend 64) (Function.update s.r 11 v4 11)) = _
    rw [e0, e32, sext88, e80, add_zero, hv, Function.update_self]
    rfl
  have far_r15 : ∀ x y : BitVec 64, Far x y → Far (s.r 15 + x) (s.r 15 + y) := by
    intro x y h
    unfold Far at *
    rw [show s.r 15 + x - (s.r 15 + y) = x - y by abel]
    exact h
  have os : s5.mem.read64 (s5.addr 15 24) = s.mem.read64 (s.r 15 + 24) := by
    have a15 : s5.addr 15 24 = s.r 15 + 24 := by
      show Function.update s.r (11 : BitVec 4).toNat v4 15 + (24 : BitVec 32).signExtend 64 = _
      rw [sext24]; rfl
    rw [a15, m5, callRtCtxMem,
      read64_write64_far _ (s.r 15 + 24) (s.r 15 + 80) _ (far_r15 24 80 (by unfold Far; decide)),
      read64_write64_far _ (s.r 15 + 24) (s.r 15 + 88) _ (far_r15 24 88 (by unfold Far; decide)),
      read64_write64_far _ (s.r 15 + 24) (s.r 15 + 32) _ (far_r15 24 32 (by unfold Far; decide)),
      read64_write64_far _ (s.r 15 + 24) (s.r 15) _ (by
        have := far_r15 24 0 (by unfold Far; decide); rwa [add_zero] at this)]
  have r6 : s6.r = Function.update (Function.update s.r 11 ra) 4 (s.mem.read64 (s.r 15 + 24)) := by
    show Function.update s5.r (4 : BitVec 4).toNat (s5.mem.read64 (s5.addr 15 24)) = _
    rw [os, r5]; rfl
  refine ⟨s6.call 5 tgt, run, rfl, ?_, ?_, ?_⟩
  · show Function.update s6.r 4 (s6.r 4 - 8) = _
    rw [r6]
    simp
  · show s6.mem.write64 (s6.r 4 - 8) (BitVec.ofNat 64 (s6.pc + 5)) = _
    have m6 : s6.mem = s5.mem := rfl
    rw [r6, p6, m6, m5, show s.pc + 26 + 5 = s.pc + 31 by omega, ← hra]
    simp
  · rfl

end BeamcProofs.Sim
