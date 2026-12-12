import BeamcProofs.Top.ThunkReturnA64

/-!
# A runtime call's site on AArch64: to the thunk entry

`CallRt` (`aarch64.rs:913`): `str x26, [x28, #heap_top]`, `str x27, [x28, #reds_left]`,
`add x16, sp, #0`, `str x16, [x28, #saved_sp]`, `adr x16, after`, `str x16, [x28, #saved_pc]`,
`ldr x16, [x28, #sched_os_sp]`, `add sp, x16, #0`, `bl thunk` (a relocation). From a related state
the nine words are quiet steps to the thunk entry in the state `A64RtEnter` describes
(`a64_callRt_enter`).
-/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std
open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.DiffFuzz (execA64Step execA64Step_sound)

variable {W : Type} {code : List Std.U8} {relocs : List Reloc} {abi : EventABI A64St W}
  {reds : RedsBackend A64St} {costs : Nat → Option Nat}

/-- A quiet instruction step in a plain zone (any decoded word that is not the NaN case, its
execution computed by `execA64Step`). -/
theorem a64_qstep (quiet : CodeQuietA64 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {lo hi : Nat} (zone : A64PlainZone code relocs costs lo hi) {s s' : A64St} {w : BitVec 32}
    {i : Inst} (hlo : lo ≤ s.pc) (hhi : s.pc < hi) (hf : fetch32 code s.pc = some w)
    (hd : decodeA64 w = some i) (nn : ∀ t, ¬ A64NanSelf t i) (he : execA64Step s i = some s') :
    QuietPoint (a64LTSR code relocs) abi reds costs s ∧ (a64LTSR code relocs).step s none s' := by
  obtain ⟨-, notExtern, noReloc⟩ := zone.2 _ hlo hhi
  exact ⟨quietPointA64 quiet pcOf zone hlo hhi hf hd nn,
    a64LTSR_step_of notExtern noReloc (a64_step hf hd (execA64Step_sound he))⟩

/-- **A `CallRt` site at `p`** (AArch64): its nine words, the `ctx` offsets of their fields (`osOff`
the scheduler's OS stack pointer), the `adr` to the address after the `bl`, the `bl` an external
branch with a relocation to `S`, the first eight words plain. -/
def A64CallRtSite (code : List Std.U8) (relocs : List Reloc) (costs : Nat → Option Nat)
    (mabi : Abi) (p osOff : Nat) (S : String) : Prop :=
  ∃ (w0 w1 w2 w3 w4 w5 w6 w7 w8 : BitVec 32) (iHT iRL iSS iPC iOS : BitVec 12) (lo : BitVec 2)
    (hi : BitVec 19),
    CodeAt code p [w0, w1, w2, w3, w4, w5, w6, w7, w8] ∧
    decodeA64 w0 = some (.ldStImm false false 26 28 iHT) ∧
    decodeA64 w1 = some (.ldStImm false false 27 28 iRL) ∧
    decodeA64 w2 = some (.addSubImm false false false 16 31 0) ∧
    decodeA64 w3 = some (.ldStImm false false 16 28 iSS) ∧
    decodeA64 w4 = some (.adr false 16 lo hi) ∧
    decodeA64 w5 = some (.ldStImm false false 16 28 iPC) ∧
    decodeA64 w6 = some (.ldStImm true false 16 28 iOS) ∧
    decodeA64 w7 = some (.addSubImm false false false 31 16 0) ∧
    iHT.setWidth 64 * 8 = BitVec.ofNat 64 (mabi.ctxOff .heapTop) ∧
    iRL.setWidth 64 * 8 = BitVec.ofNat 64 (mabi.ctxOff .redsLeft) ∧
    iSS.setWidth 64 * 8 = BitVec.ofNat 64 (mabi.ctxOff .savedSp) ∧
    iPC.setWidth 64 * 8 = BitVec.ofNat 64 (mabi.ctxOff .savedPc) ∧
    iOS.setWidth 64 * 8 = BitVec.ofNat 64 osOff ∧
    BitVec.ofNat 64 (p + 16) + (hi ++ lo).signExtend 64 = BitVec.ofNat 64 (p + 36) ∧
    A64ExternAt code relocs (p + 32) ∧ w8.getLsbD 31 = true ∧ RelocAtA64 relocs (p + 32) S ∧
    A64PlainZone code relocs costs p (p + 32) ∧ costs (p + 32) = none

theorem A64St.rsp_ne (s : A64St) {r : Reg} (h : r ≠ 31) : s.rsp r = s.x r.toNat := if_neg h
theorem A64St.rz_ne (s : A64St) {r : Reg} (h : r ≠ 31) : s.rz r = s.x r.toNat := if_neg h
theorem A64St.wz_ne (s : A64St) {r : Reg} (h : r ≠ 31) (v : BitVec 64) :
    s.wz r v = { s with x := Function.update s.x r.toNat v } := if_neg h
theorem A64St.wsp_ne (s : A64St) {r : Reg} (h : r ≠ 31) (v : BitVec 64) :
    s.wsp r v = { s with x := Function.update s.x r.toNat v } := if_neg h
theorem A64St.wsp_31 (s : A64St) (v : BitVec 64) : s.wsp 31 v = { s with sp := v } := if_pos rfl
theorem A64St.rsp_31 (s : A64St) : s.rsp 31 = s.sp := if_pos rfl

theorem ex_str (s : A64St) (rt rn : Reg) (off : BitVec 12) (hrt : rt ≠ 31) (hrn : rn ≠ 31) :
    ∃ s', execA64Step s (.ldStImm false false rt rn off) = some s' ∧ s'.pc = s.pc + 4 ∧
      s'.x = s.x ∧ s'.sp = s.sp ∧
      s'.mem = s.mem.write64 (s.x rn.toNat + off.setWidth 64 * 8) (s.x rt.toNat) :=
  ⟨_, rfl, rfl, rfl, rfl, by simp only [A64St.transfer64, A64St.adv, Bool.false_eq_true, ite_false,
    A64St.rz_ne _ hrt, A64St.rsp_ne _ hrn]⟩

theorem ex_ldr (s : A64St) (rt rn : Reg) (off : BitVec 12) (hrt : rt ≠ 31) (hrn : rn ≠ 31) :
    ∃ s', execA64Step s (.ldStImm true false rt rn off) = some s' ∧ s'.pc = s.pc + 4 ∧
      s'.x = Function.update s.x rt.toNat (s.mem.read64 (s.x rn.toNat + off.setWidth 64 * 8)) ∧
      s'.sp = s.sp ∧ s'.mem = s.mem ∧ s'.nzcv = s.nzcv := by
  refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [A64St.transfer64, A64St.adv, ite_true, Bool.false_eq_true, ite_false, A64St.wz_ne _ hrt, A64St.rsp_ne _ hrn] <;>
    (try simp)

theorem ex_movFromSp (s : A64St) (rd : Reg) (hrd : rd ≠ 31) :
    ∃ s', execA64Step s (.addSubImm false false false rd 31 0) = some s' ∧ s'.pc = s.pc + 4 ∧
      s'.x = Function.update s.x rd.toNat s.sp ∧ s'.sp = s.sp ∧ s'.mem = s.mem := by
  refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩ <;>
    simp only [A64St.transfer64, A64St.adv, ite_true, Bool.false_eq_true, ite_false, A64St.wsp_ne _ hrd, A64St.rsp_31] <;>
    (try simp)

theorem ex_movToSp (s : A64St) (rn : Reg) (hrn : rn ≠ 31) :
    ∃ s', execA64Step s (.addSubImm false false false 31 rn 0) = some s' ∧ s'.pc = s.pc + 4 ∧
      s'.x = s.x ∧ s'.sp = s.x rn.toNat ∧ s'.mem = s.mem ∧ s'.nzcv = s.nzcv := by
  refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [A64St.transfer64, A64St.adv, ite_true, Bool.false_eq_true, ite_false, A64St.wsp_31, A64St.rsp_ne _ hrn] <;>
    (try simp)

theorem ex_adr (s : A64St) (rd : Reg) (lo : BitVec 2) (hi : BitVec 19) (hrd : rd ≠ 31) :
    ∃ s', execA64Step s (.adr false rd lo hi) = some s' ∧ s'.pc = s.pc + 4 ∧
      s'.x = Function.update s.x rd.toNat (BitVec.ofNat 64 s.pc + (hi ++ lo).signExtend 64) ∧
      s'.sp = s.sp ∧ s'.mem = s.mem := by
  refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩ <;>
    simp only [A64St.transfer64, A64St.adv, ite_true, Bool.false_eq_true, ite_false, A64St.wz_ne _ hrd] <;>
    (try simp)

/-- **To the thunk entry** (AArch64): from a state related to the call op, the site's nine words are
quiet steps to the thunk entry (`externPc` of the `bl`), in the state `A64RtEnter` describes. -/
theorem a64_callRt_enter (quiet : CodeQuietA64 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {mabi : Abi} {ms : State W} {x : A64St} {p osOff : Nat} {S : String}
    (site : A64CallRtSite code relocs costs mabi p osOff S) (hp : x.pc = p)
    (regs : RegsRel ms.m x) (r28 : ms.m.regs 28 = ms.proc.ctxAddr) :
    ∃ u, QuietN (a64LTSR code relocs) abi reds costs 9 x u ∧ u.pc = externPc (p + 32) ∧
      A64RtEnter mabi osOff ms (p + 36) u := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, iHT, iRL, iSS, iPC, iOS, lo, hi, hc, d0, d1, d2, d3,
    d4, d5, d6, d7, oHT, oRL, oSS, oPC, oOS, adrOk, ext, bl31, -, zone, noSite8⟩ := site
  have f : ∀ k (w : BitVec 32), [w0, w1, w2, w3, w4, w5, w6, w7, w8][k]? = some w →
      fetch32 code (p + 4 * k) = some w := fun k w h => codeAt_get hc h
  have n26 : (26 : Reg) ≠ 31 := by decide
  have n27 : (27 : Reg) ≠ 31 := by decide
  have n28 : (28 : Reg) ≠ 31 := by decide
  have n16 : (16 : Reg) ≠ 31 := by decide
  obtain ⟨s1, e1, p1, x1, sp1, m1⟩ := ex_str x 26 28 iHT n26 n28
  obtain ⟨s2, e2, p2, x2, sp2, m2⟩ := ex_str s1 27 28 iRL n27 n28
  obtain ⟨s3, e3, p3, x3, sp3, m3⟩ := ex_movFromSp s2 16 n16
  obtain ⟨s4, e4, p4, x4, sp4, m4⟩ := ex_str s3 16 28 iSS n16 n28
  obtain ⟨s5, e5, p5, x5, sp5, m5⟩ := ex_adr s4 16 lo hi n16
  obtain ⟨s6, e6, p6, x6, sp6, m6⟩ := ex_str s5 16 28 iPC n16 n28
  obtain ⟨s7, e7, p7, x7, sp7, m7, -⟩ := ex_ldr s6 16 28 iOS n16 n28
  obtain ⟨s8, e8, p8, x8, sp8, m8, -⟩ := ex_movToSp s7 16 n16
  have nnL : ∀ (l : Bool) (rt rn : Reg) (o : BitVec 12) t, ¬ A64NanSelf t (.ldStImm l false rt rn o) :=
    by rintro l rt rn o t ⟨_, _, h, _⟩; cases h
  have nnA : ∀ (rd rn : Reg) t, ¬ A64NanSelf t (.addSubImm false false false rd rn 0) := by
    rintro rd rn t ⟨_, _, h, _⟩; cases h
  have nnR : ∀ t, ¬ A64NanSelf t (.adr false 16 lo hi) := by rintro t ⟨_, _, h, _⟩; cases h
  have q0t0 := a64_qstep (reds := reds) (abi := abi) quiet pcOf zone (s := x) (by omega)
    (by omega) (by rw [hp]; simpa using f 0 w0 rfl) d0 (nnL _ _ _ _) e1
  have q1t1 := a64_qstep (reds := reds) (abi := abi) quiet pcOf zone (s := s1) (by omega)
    (by omega) (by rw [p1, hp]; simpa using f 1 w1 rfl) d1 (nnL _ _ _ _) e2
  have q2t2 := a64_qstep (reds := reds) (abi := abi) quiet pcOf zone (s := s2) (by omega)
    (by omega) (by rw [p2, p1, hp]; simpa using f 2 w2 rfl) d2 (nnA _ _) e3
  have q3t3 := a64_qstep (reds := reds) (abi := abi) quiet pcOf zone (s := s3) (by omega)
    (by omega) (by rw [p3, p2, p1, hp]; simpa using f 3 w3 rfl) d3 (nnL _ _ _ _) e4
  have q4t4 := a64_qstep (reds := reds) (abi := abi) quiet pcOf zone (s := s4) (by omega)
    (by omega) (by rw [p4, p3, p2, p1, hp]; simpa using f 4 w4 rfl) d4 nnR e5
  have q5t5 := a64_qstep (reds := reds) (abi := abi) quiet pcOf zone (s := s5) (by omega)
    (by omega) (by rw [p5, p4, p3, p2, p1, hp]; simpa using f 5 w5 rfl) d5 (nnL _ _ _ _) e6
  have q6t6 := a64_qstep (reds := reds) (abi := abi) quiet pcOf zone (s := s6) (by omega)
    (by omega) (by rw [p6, p5, p4, p3, p2, p1, hp]; simpa using f 6 w6 rfl) d6 (nnL _ _ _ _) e7
  have q7t7 := a64_qstep (reds := reds) (abi := abi) quiet pcOf zone (s := s7) (by omega)
    (by omega) (by rw [p7, p6, p5, p4, p3, p2, p1, hp]; simpa using f 7 w7 rfl) d7 (nnA _ _) e8
  have pc8 : s8.pc = p + 32 := by omega
  have hf8 : fetch32 code s8.pc = some w8 := by rw [pc8]; simpa using f 8 w8 rfl
  let u : A64St := { s8 with pc := externPc s8.pc, x := Function.update s8.x 30 (BitVec.ofNat 64 (s8.pc + 4)) }
  have ext8 : A64ExternAt code relocs s8.pc := by rw [pc8]; exact ext
  have t8 : (a64LTSR code relocs).step s8 none u := ⟨rfl, Or.inl ⟨ext8, A64ExternStep.bl hf8 bl31⟩⟩
  have q8 : QuietPoint (a64LTSR code relocs) abi reds costs s8 := by
    have c8 : CodeAt code (p + 4 * 8) [w8] :=
      (codeAt_append (ws1 := [w0, w1, w2, w3, w4, w5, w6, w7]) (ws2 := [w8]) hc).2
    obtain ⟨noBif, noGc, noOther, noExit, noReturn, -⟩ := quiet s8
      (by rw [pc8]; exact c8.lt_length)
    refine ⟨by rw [pcOf, pc8]; exact noSite8, noBif, noGc, noOther, noExit, noReturn, ?_⟩
    rintro e₁ e₂ u₁ u₂ ⟨-, ⟨-, h₁⟩ | ⟨ne, -⟩⟩ ⟨-, ⟨-, h₂⟩ | ⟨ne', -⟩⟩
    · cases h₁ with
      | b hf h => rw [hf8] at hf; cases hf; rw [bl31] at h; cases h
      | bl hf h =>
        cases h₂ with
        | b hf' h' => rw [hf8] at hf'; cases hf'; rw [bl31] at h'; cases h'
        | bl => rfl
    · exact absurd ext8 ne'
    · exact absurd ext8 ne
    · exact absurd ext8 ne
  refine ⟨u, .succ q0t0.1 q0t0.2 (.succ q1t1.1 q1t1.2 (.succ q2t2.1 q2t2.2 (.succ q3t3.1 q3t3.2
    (.succ q4t4.1 q4t4.2 (.succ q5t5.1 q5t5.2 (.succ q6t6.1 q6t6.2 (.succ q7t7.1 q7t7.2
      (.succ q8 t8 (QuietN.zero (I := a64LTSR code relocs) (abi := abi)
      (reds := reds) (costs := costs) u))))))))), by simp [u, pc8], ?_⟩
  have e16 : (16 : Reg).toNat = 16 := rfl
  have e26 : (26 : Reg).toNat = 26 := rfl
  have e27 : (27 : Reg).toNat = 27 := rfl
  have e28 : (28 : Reg).toNat = 28 := rfl
  rw [e16] at x3 x5 x7 sp8
  have hx28 : x.x 28 = ms.proc.ctxAddr := by
    rw [regs.tracked 28 (.inl ⟨by decide, by decide, by decide⟩), r28]
  have keep : ∀ r, r ≠ 16 → s8.x r = x.x r := by
    intro r h
    rw [x8, x7, Function.update_of_ne h, x6, x5, Function.update_of_ne h, x4, x3,
      Function.update_of_ne h, x2, x1]
  have c5 : s5.x 28 = ms.proc.ctxAddr := by
    rw [x5, Function.update_of_ne (by decide), x4, x3, Function.update_of_ne (by decide), x2, x1, hx28]
  have c3 : s3.x 28 = ms.proc.ctxAddr := by
    rw [x3, Function.update_of_ne (by decide), x2, x1, hx28]
  have c1 : s1.x 28 = ms.proc.ctxAddr := by rw [x1, hx28]
  have c6 : s6.x 28 = ms.proc.ctxAddr := by rw [x6, c5]
  have v5 : s5.x 16 = BitVec.ofNat 64 (p + 36) := by
    rw [x5, Function.update_self, p4, p3, p2, p1, hp, ← adrOk]
  have v3 : s3.x 16 = ms.m.regs 31 := by rw [x3, Function.update_self, sp2, sp1]; exact regs.sp
  have v1 : s1.x 27 = ms.m.regs 27 := by
    rw [x1]; exact regs.tracked 27 (.inl ⟨by decide, by decide, by decide⟩)
  have v0 : x.x 26 = ms.m.regs 26 := regs.tracked 26 (.inl ⟨by decide, by decide, by decide⟩)
  have hmem : s8.mem = a64RtSaved mabi ms (p + 36) := by
    rw [m8, m7, m6, m5, m4, m3, m2, m1]
    simp only [e16, e26, e27, e28, c5, c3, c1, hx28, v5, v3, v1, v0, oHT, oRL, oSS, oPC, regs.mem,
      a64RtSaved]
  refine ⟨?_, hmem, ?_, fun r hr h16 h30 => ?_, fun r h1 h2 => ?_⟩
  · simp [u, pc8]
  · show s8.sp = s8.mem.read64 _
    rw [sp8, x7, Function.update_self, m8, m7, e28, c6, oOS]
  · show Function.update s8.x 30 _ r = _
    rw [Function.update_of_ne h30, keep r h16]
    by_cases h17 : r = 17
    · subst h17; exact regs.x17
    · exact regs.tracked r (.inl ⟨hr, h16, h17⟩)
  · show Function.update s8.x 30 _ r = _
    rw [Function.update_of_ne (by omega), keep r (by omega)]
    exact regs.tracked r (.inr ⟨h1, h2⟩)

/-- One forced instruction step in front of a run within `[lo, hi)` (AArch64). -/
theorem a64_within_cons {code : List Std.U8} {lo hi : Nat} {s s1 s' : A64St} {w : BitVec 32}
    {i : Inst} (hlo : lo ≤ s.pc) (hhi : s.pc < hi) (hf : fetch32 code s.pc = some w)
    (hd : decodeA64 w = some i) (nn : ∀ t, ¬ A64NanSelf t i) (he : execA64Step s i = some s1)
    (rest : RunWithin (a64LTS code) A64St.pc lo hi s1 s') :
    RunWithin (a64LTS code) A64St.pc lo hi s s' := by
  have hex := execA64Step_sound he
  refine .step hlo hhi (a64_step hf hd hex) ?_ rest
  rintro e u ⟨-, w', i', hf', hd', hex'⟩
  rw [hf] at hf'; cases hf'
  rw [hd] at hd'; cases hd'
  exact a64_exec_det hex' hex (nn _)

/-- **The reloads after a runtime call's `bl`** at `q` (AArch64): `ldr x16, [x28, #saved_sp]`,
`add sp, x16, #0`, `ldr x26, [x28, #heap_top]`, `ldr x27, [x28, #reds_left]`, in a plain zone. -/
def A64RtReloadAt (code : List Std.U8) (relocs : List Reloc) (costs : Nat → Option Nat)
    (mabi : Abi) (q : Nat) : Prop :=
  ∃ (w9 w10 w11 w12 : BitVec 32) (iSS iHT iRL : BitVec 12),
    CodeAt code q [w9, w10, w11, w12] ∧
    decodeA64 w9 = some (.ldStImm true false 16 28 iSS) ∧
    decodeA64 w10 = some (.addSubImm false false false 31 16 0) ∧
    decodeA64 w11 = some (.ldStImm true false 26 28 iHT) ∧
    decodeA64 w12 = some (.ldStImm true false 27 28 iRL) ∧
    iSS.setWidth 64 * 8 = BitVec.ofNat 64 (mabi.ctxOff .savedSp) ∧
    iHT.setWidth 64 * 8 = BitVec.ofNat 64 (mabi.ctxOff .heapTop) ∧
    iRL.setWidth 64 * 8 = BitVec.ofNat 64 (mabi.ctxOff .redsLeft) ∧
    A64PlainZone code relocs costs q (q + 16)

/-- **The reloads run within their words** to a state related to `m`: from the runtime's return
(`RegsRel` but `x26` / `x27` / `SP`, which `ctx` holds), SP, `x26` and `x27` reloaded. -/
theorem a64_rtReload {code : List Std.U8} {relocs : List Reloc} {costs : Nat → Option Nat}
    {mabi : Abi} {v : A64St} {m : MState} {ctx : BitVec 64}
    (site : A64RtReloadAt code relocs costs mabi v.pc) (hv : RegsRel (a64RtOpen m v) v)
    (h28 : m.regs 28 = ctx)
    (ss : v.mem.read64 (ctx + BitVec.ofNat 64 (mabi.ctxOff .savedSp)) = m.regs 31)
    (ht : v.mem.read64 (ctx + BitVec.ofNat 64 (mabi.ctxOff .heapTop)) = m.regs 26)
    (rl : v.mem.read64 (ctx + BitVec.ofNat 64 (mabi.ctxOff .redsLeft)) = m.regs 27) :
    ∃ y, RunWithin (a64LTS code) A64St.pc v.pc (v.pc + 16) v y ∧ y.pc = v.pc + 16 ∧
      A64PlainZone code relocs costs v.pc (v.pc + 16) ∧ RegsRel m y := by
  obtain ⟨w9, w10, w11, w12, iSS, iHT, iRL, hc, d9, d10, d11, d12, oSS, oHT, oRL, zone⟩ := site
  have f : ∀ k (w : BitVec 32), [w9, w10, w11, w12][k]? = some w →
      fetch32 code (v.pc + 4 * k) = some w := fun k w h => codeAt_get hc h
  have n26 : (26 : Reg) ≠ 31 := by decide
  have n27 : (27 : Reg) ≠ 31 := by decide
  have n28 : (28 : Reg) ≠ 31 := by decide
  have n16 : (16 : Reg) ≠ 31 := by decide
  have e16 : (16 : Reg).toNat = 16 := rfl
  have e26 : (26 : Reg).toNat = 26 := rfl
  have e27 : (27 : Reg).toNat = 27 := rfl
  have e28 : (28 : Reg).toNat = 28 := rfl
  obtain ⟨s1, e1, p1, x1, sp1, m1, z1⟩ := ex_ldr v 16 28 iSS n16 n28
  obtain ⟨s2, e2, p2, x2, sp2, m2, z2⟩ := ex_movToSp s1 16 n16
  obtain ⟨s3, e3, p3, x3, sp3, m3, z3⟩ := ex_ldr s2 26 28 iHT n26 n28
  obtain ⟨s4, e4, p4, x4, sp4, m4, z4⟩ := ex_ldr s3 27 28 iRL n27 n28
  have nnL : ∀ (rt rn : Reg) (o : BitVec 12) t, ¬ A64NanSelf t (.ldStImm true false rt rn o) :=
    by rintro rt rn o t ⟨_, _, h, _⟩; cases h
  have nnA : ∀ t, ¬ A64NanSelf t (.addSubImm false false false 31 16 0) := by
    rintro t ⟨_, _, h, _⟩; cases h
  have run : RunWithin (a64LTS code) A64St.pc v.pc (v.pc + 16) v s4 :=
    a64_within_cons (by omega) (by omega) (by simpa using f 0 w9 rfl) d9 (nnL _ _ _) e1 <|
    a64_within_cons (by omega) (by omega) (by rw [p1]; simpa using f 1 w10 rfl) d10 nnA e2 <|
    a64_within_cons (by omega) (by omega) (by rw [p2, p1]; simpa using f 2 w11 rfl) d11
      (nnL _ _ _) e3 <|
    a64_within_cons (by omega) (by omega) (by rw [p3, p2, p1]; simpa using f 3 w12 rfl) d12
      (nnL _ _ _) e4 (RunWithin.refl (L := a64LTS code) (pcOf := A64St.pc) s4)
  have o28 : v.x 28 = ctx := by
    rw [hv.tracked 28 (.inl ⟨by decide, by decide, by decide⟩), ← h28]
    simp [a64RtOpen, MState.set, Function.update]
  rw [e16, e28] at x1
  rw [e16] at sp2
  rw [e26, e28] at x3
  rw [e27, e28] at x4
  have c1 : s1.x 28 = ctx := by rw [x1, Function.update_of_ne (by decide), o28]
  have c3 : s3.x 28 = ctx := by rw [x3, Function.update_of_ne (by decide), x2, c1]
  have mem3 : s3.mem = v.mem := by rw [m3, m2, m1]
  have hmv : v.mem = m.mem := hv.mem
  refine ⟨s4, run, by omega, zone, ?_⟩
  have nz : s4.nzcv = v.nzcv := by rw [z4, z3, z2, z1]
  refine ⟨fun r hr => ?_, fun a b h => nz ▸ hv.cmp a b h, ?_, ?_, fun ov h => nz ▸ hv.overflow ov h,
    fun src h => nz ▸ hv.xflags src h, ?_, hv.flagless⟩
  · show s4.x r = m.regs r
    rw [x4, x3]
    by_cases r27 : r = 27
    · subst r27
      rw [Function.update_self, m3, m2, m1, Function.update_of_ne (by decide : (28 : Nat) ≠ 26), x2, c1,
        oRL, rl]
    · rw [Function.update_of_ne r27]
      by_cases r26 : r = 26
      · subst r26; rw [Function.update_self, m2, m1, x2, c1, oHT, ht]
      · rw [Function.update_of_ne r26, x2, x1]
        have r16 : r ≠ 16 := by rintro rfl; rcases hr with h | h; exact h.2.1 rfl; exact absurd h.1 (by decide)
        rw [Function.update_of_ne r16, hv.tracked r hr]
        have r31 : r ≠ 31 := by rcases hr with h | h; exact (by have := h.1; omega); exact (by have := h.1; omega)
        simp [a64RtOpen, MState.set, Function.update_of_ne r27, Function.update_of_ne r26,
          Function.update_of_ne r31]
  · show s4.sp = m.regs 31
    rw [sp4, sp3, sp2, x1, Function.update_self, o28, oSS, ss]
  · show s4.mem = m.mem
    rw [m4, mem3, hmv]
  · show s4.x 17 = m.regs 17
    rw [x4, Function.update_of_ne (by decide), x3, Function.update_of_ne (by decide), x2, x1,
      Function.update_of_ne (by decide), hv.x17]
    simp [a64RtOpen, MState.set, Function.update]

theorem A64CallRtSite.reloc {code : List Std.U8} {relocs : List Reloc} {costs : Nat → Option Nat}
    {mabi : Abi} {p osOff : Nat} {S : String} (site : A64CallRtSite code relocs costs mabi p osOff S) :
    RelocAtA64 relocs (p + 32) S := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _, _⟩ := site
  exact h

variable {runtime : Runtime W} {mabi : Abi} {prog : Prog} {tbl : AbiTable W} {ret : Nat}
  {dep : Nat → Nat → Bool} {start : Nat → Nat → Bool}

open BeamcProofs.Opt.FullPassSound (eraseRuntimeEvents) in
/-- **A runtime call site's block** (AArch64): the nine words to the thunk entry are the lane, the
entry the exit; each native edge there is a return `THUNK-RETURN-A64` allows: at the reloads after
the `bl` (a block start ahead of the next op's: `a64_rtReload`) or at a restart op, the `rtCall`
edge to its `RowSat` successor; an end there is `MachEv`'s end at the call op. A restart lands at
an x-entry (`restartBlock`, `restartBlockA64`). -/
theorem rtSite_planA64 {sym : Callee → String} {osOff : Nat}
    (quiet : CodeQuietA64 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    (hthunk : ThunkReturnA64 code relocs abi runtime reds costs mabi prog tbl sym osOff)
    {ms : State W} {c : Callee} {x : A64St}
    (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (rel : A64Rel mabi prog ms x) (top : TopRetA64 mabi dep prog ms)
    (facts : TopFactsA64 dep prog ms) (allStart : ∀ f k, start f k = true)
    (hc : tbl.calleeAt prog ms.func ms.m.pc = some c)
    (csok : CallSiteOk Arch.a64 mabi prog (tbl.row c) c ms)
    (site : A64CallRtSite code relocs costs mabi x.pc osOff (sym c))
    (reload : A64RtReloadAt code relocs costs mabi (x.pc + 36))
    (next : opAddrOf prog ms.func (ms.m.pc + 1) = x.pc + 52)
    (noExit : ∀ w msgs e w', tbl.signals w msgs e w' → e = none)
    (depth : dep ms.func (ms.m.pc + 1) = dep ms.func ms.m.pc) (entry0 : ∀ f, dep f 0 = false)
    (restartBlock : ∀ tr s' (v : EventState A64St W),
      RowSat Arch.a64 mabi prog runtime tbl.signals (tbl.row c) ms tr s' →
      (tbl.row c).resumes = .restart → v.world = s'.proc.world → s'.proc.pendingExit = none →
      Separated Arch.a64 mabi s' → A64RtRestartAt mabi prog s' v.cpu →
      A64Block code relocs costs mabi prog ret dep start v s' []) :
    ∃ n u, Lane (A64Edge code relocs abi runtime reds costs) (EventFinal abi) n
        ⟨x, ms.proc.world⟩ u ∧
      A64Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨u, run, upc, enter⟩ := a64_callRt_enter (reds := reds) (abi := abi) quiet pcOf site rfl
    rel.match_.2 rel.ctx
  refine ⟨9, ⟨u, ms.proc.world⟩, lane_of_quiet (runtime := runtime) run _, ?_⟩
  obtain ⟨returns, noReturn, ends, live⟩ := hthunk c (x.pc + 32) site.reloc u ms upc running hc csok
    (by rw [show x.pc + 32 + 4 = x.pc + 36 by omega]; exact enter)
  refine ⟨fun {out v} stepped => ?_, fun {out final} ended => ?_, .inl live⟩
  · obtain ⟨tr, s', rs, erased, hvw, hret⟩ := returns out v stepped
    have edge : MachEvStep Arch.a64 mabi prog tbl runtime ms tr s' :=
      MachEvStep.rtCall running hc csok rs
    have rs0 := rs
    obtain ⟨hres, hout, htop, hlo, henv, -, -, -, hctxA, hctxR, -, -, -, -, w₁, -, hsig, -, hsep⟩ :=
      rs
    have pending' : s'.proc.pendingExit = none := by
      split at hsig
      · obtain ⟨msgs, e, hs, -, -, hpe⟩ := hsig
        rw [hpe, pending, noExit _ _ _ _ hs]; rfl
      · rw [hsig.2.2, pending]
    have ctx' : s'.m.regs 28 = s'.proc.ctxAddr := by
      have := hctxR; simp only [Arch.a64] at this; rw [this, hctxA]; exact rel.ctx
    have block : A64Block code relocs costs mabi prog ret dep start v s' [] := by
      cases hR : (tbl.row c).resumes with
      | next =>
        rw [hR] at hres hret
        obtain ⟨hpc', hfunc, hframes, hent, hsp⟩ := hres
        obtain ⟨vpc, hv, ss, ht, rl⟩ := hret
        have sp' : s'.m.regs 31 = ms.m.regs 31 := hsp
        obtain ⟨y, runy, ypc, zoneY, regsY⟩ := a64_rtReload (v := v.cpu)
          (by rw [vpc]; exact reload) hv ctx' ss ht rl
        have addr' : opAddrOf prog s'.func s'.m.pc = v.cpu.pc + 16 := by
          rw [hfunc, hpc', next, vpc]
        refine ⟨rfl, Or.inr (Or.inr (Or.inr ⟨hout, pending', ?_, ?_, allStart _ _, hvw,
          v.cpu.pc + 16, y, zoneY, runy,
          ⟨⟨by rw [ypc, addr'], regsY⟩, ctx', ?_, ?_, hsep rel.sep⟩⟩))⟩
        · obtain ⟨b, lo, hi, ch, room, hsp0⟩ := top
          refine ⟨b, by rw [hlo]; exact lo, by rw [htop]; exact hi, by rw [htop, hframes]; exact ch,
            fun h => ?_, ?_⟩
          · rw [hfunc, hpc', depth] at h
            rw [hlo, hfunc, hframes]; exact room h
          · rw [sp', hfunc, hpc', hframes, depth]; exact hsp0
        · obtain ⟨-, hent0, hal⟩ := facts
          refine ⟨henv, fun h => ?_, by show (s'.m.regs 31).toNat % 16 = 0; rw [sp']; exact hal⟩
          rw [hfunc, hpc', depth] at h
          rw [hent]; exact hent0 h
        · show s'.stackLo.toNat ≤ (s'.m.regs 31).toNat
          rw [sp', hlo]; exact rel.stackLo
        · show (s'.m.regs 31).toNat ≤ s'.stackTop.toNat
          rw [sp', htop]; exact rel.stackTop
      | restart =>
        rw [hR] at hret
        exact restartBlock tr s' v rs0 hR hvw pending' (hsep rel.sep) hret
    exact ⟨1, tr ++ [], s', [], by omega, RelSeg.cons edge (.nil _), block, by
      simp only [List.nil_append, List.append_nil]; exact erased⟩
  · obtain ⟨last, hE, same⟩ := ends out final ended
    exact ⟨0, [], ms, last, .nil _, BeamcProofs.Top.EndsUpTo.exact hE, by simpa using same⟩

open BeamcProofs.Sim.MachEv in
/-- **A restart's landing is a block start** (AArch64, as `restartBlockX86`). -/
theorem restartBlockA64
    (entryStub : ∀ a f, prog.funcAt a = some f → XEntryStubA64 code relocs costs mabi prog a.toNat f)
    (restart : ∀ (ms : State W) c tr s', RowSat Arch.a64 mabi prog runtime tbl.signals (tbl.row c) ms tr s' →
      (tbl.row c).resumes = .restart → TopRetA64 mabi dep prog s' ∧ (s'.m.regs 31).toNat % 16 = 0)
    (entry0 : ∀ f, dep f 0 = false) (allStart : ∀ f k, start f k = true)
    (ms : State W) (c : Callee) :
    ∀ tr s' (v : EventState A64St W),
      RowSat Arch.a64 mabi prog runtime tbl.signals (tbl.row c) ms tr s' →
      (tbl.row c).resumes = .restart → v.world = s'.proc.world → s'.proc.pendingExit = none →
      Separated Arch.a64 mabi s' → A64RtRestartAt mabi prog s' v.cpu →
      A64Block code relocs costs mabi prog ret dep start v s' [] := by
  intro tr s' v rs hR hvw pending' sep ⟨a, m₀, hfa, vpc, regs0, ctx0, hs'⟩
  obtain ⟨top', al'⟩ := restart ms c tr s' rs hR
  obtain ⟨hres, hout, -, -, henv, -⟩ := rs
  rw [hR] at hres
  obtain ⟨hpc0, hframes, hent, -, -⟩ := hres
  have hmem : s'.m.mem = m₀.mem := by rw [hs']; rfl
  obtain ⟨y, hi, ypc, yrel, zone, run⟩ := xentry_withinA64 (x₁ := v.cpu)
    (by rw [vpc]; exact entryStub a s'.func hfa) regs0 ctx0
    (xWords := fun i => ctxWord mabi s' (.xReg i)) (fun i _ => by simp only [ctxWord]; rw [hmem])
  rw [← hs'] at yrel
  have hd0 : dep s'.func s'.m.pc = false := by rw [hpc0]; exact entry0 _
  have top'' := top'
  obtain ⟨b, lo, hi', -, -, hsp0⟩ := top'
  rw [hframes, hd0] at hsp0
  simp only [Bool.false_eq_true, ↓reduceIte, actSpA64] at hsp0
  have ctx' : s'.m.regs 28 = s'.proc.ctxAddr := by
    rw [hs', xentryState_keep (by simp [Arch.a64])]; exact ctx0
  refine ⟨rfl, Or.inr (Or.inr (Or.inr ⟨hout, pending', top'',
    ⟨henv, (fun h => by rw [hd0] at h; cases h), al'⟩, allStart _ _, hvw, hi, y, zone, run,
    ⟨⟨by rw [ypc, hpc0], yrel⟩, ctx', ?_, ?_, sep⟩⟩))⟩
  · show s'.stackLo.toNat ≤ (s'.m.regs 31).toNat
    rw [hsp0]; omega
  · show (s'.m.regs 31).toNat ≤ s'.stackTop.toNat
    rw [hsp0]; omega

end BeamcProofs.Top
