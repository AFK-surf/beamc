import BeamcProofs.Top.NativeFrameA64

/-!
# The x-entry stub on AArch64 (MACHEV-XENTRY-ARGS)

`encode_xentry` (`aarch64.rs:1768`) loads the first `nparams f` arguments from `ctx.x_regs` into
`A64_ARGS` (`ldr x_i, [x28, #off]`) and branches to op 0 (`b`); the strict linear check rejects
`ParamsBeyondArgRegs`, so `nparams f ≤ 8` and the stub never touches `x_extra`. The loads run
within the stub to `xentryState` (`a64_xloads`), then the `b` reaches op 0 (`xentry_laneA64`).
-/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std
open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv

theorem a64_cArgs_nodup : Arch.a64.cArgs.Nodup := by decide

theorem a64_cArgs_lt8 (i : Nat) (hi : i < 8) : Arch.a64.cArgs.getD i 0 = i := by
  simp only [Arch.a64]
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp <;> omega

/-- The registers after loading `cArgs[n]` from `x_regs[n]` (AArch64). -/
theorem xentryRegs_succA64 (xWords : Nat → BitVec 64) (m : MState) {n : Nat} (hn : n < 8) :
    Function.update (xentryState Arch.a64 xWords n m).regs (Arch.a64.cArgs.getD n 0) (xWords n) =
      (xentryState Arch.a64 xWords (n + 1) m).regs := by
  have nd : Arch.a64.cArgs.Nodup := a64_cArgs_nodup
  have hlen : n < Arch.a64.cArgs.length := by simp [Arch.a64]; omega
  have htake : Arch.a64.cArgs.take (n + 1) = Arch.a64.cArgs.take n ++ [Arch.a64.cArgs.getD n 0] := by
    rw [List.take_succ, List.getElem?_eq_getElem hlen]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  have notIn : Arch.a64.cArgs.getD n 0 ∉ Arch.a64.cArgs.take n := by
    have h := nd.sublist (List.take_sublist (n + 1) _)
    rw [htake, List.nodup_append] at h
    intro hm; exact h.2.2 _ hm _ (List.mem_singleton_self _) rfl
  funext r
  simp only [xentryState]
  by_cases hr : r = Arch.a64.cArgs.getD n 0
  · subst hr
    rw [Function.update_self, if_pos (by rw [htake]; simp), htake,
      List.idxOf_append_of_notMem notIn]
    simp [Nat.min_eq_left hlen.le]
  · rw [Function.update_of_ne hr, htake]
    by_cases hm : r ∈ Arch.a64.cArgs.take n
    · rw [if_pos hm, if_pos (List.mem_append_left _ hm), List.idxOf_append_of_mem hm]
    · rw [if_neg hm, if_neg (by rw [List.mem_append, List.mem_singleton]; rintro (h | h); exact hm h; exact hr h)]

theorem xentryState_x28 (xWords : Nat → BitVec 64) (m : MState) (n : Nat) :
    (xentryState Arch.a64 xWords n m).regs 28 = m.regs 28 := by
  simp only [xentryState]
  rw [if_neg]
  intro h
  have := List.mem_of_mem_take h
  simp [Arch.a64] at this

/-- The x-entry load words: word `i` is `ldr cArgs[i], [x28, #8·imm i]`, `8·imm i` the `ctx`
offset of `x_regs[i]`. -/
def XLoadWords (mabi : Abi) (n : Nat) (wOf : Nat → BitVec 32) : Prop :=
  ∃ imm : Nat → BitVec 12, ∀ i < n,
    decodeA64 (wOf i) = some (.ldStImm true false (BitVec.ofNat 5 (Arch.a64.cArgs.getD i 0)) 28 (imm i)) ∧
    (imm i).setWidth 64 * 8 = BitVec.ofNat 64 (mabi.ctxOff (.xReg i))

/-- **The x-entry loads run within their words** to `xentryState`. -/
theorem a64_xloads {code : List Std.U8} {mabi : Abi} {a n : Nat} {wOf : Nat → BitVec 32}
    (hw : XLoadWords mabi n wOf) (hn : n ≤ 8)
    (hc : CodeAt code a ((List.range n).map wOf)) {m₁ : MState} {ctx : BitVec 64}
    {xWords : Nat → BitVec 64} (r28 : m₁.regs 28 = ctx)
    (xw : ∀ i < n, m₁.mem.read64 (ctx + BitVec.ofNat 64 (mabi.ctxOff (.xReg i))) = xWords i) :
    ∀ d k (s : A64St), n - k = d → k ≤ n → s.pc = a + 4 * k →
      RegsRel (xentryState Arch.a64 xWords k m₁) s →
      ∃ s', RunWithin (a64LTS code) A64St.pc a (a + 4 * n) s s' ∧ s'.pc = a + 4 * n ∧
        RegsRel (xentryState Arch.a64 xWords n m₁) s' := by
  obtain ⟨imm, hdec⟩ := hw
  intro d
  induction d with
  | zero =>
    intro k s hd hk hpc hr
    obtain rfl : k = n := by omega
    exact ⟨s, RunWithin.refl (L := a64LTS code) (pcOf := A64St.pc) s, hpc, hr⟩
  | succ d ih =>
    intro k s hd hk hpc hr
    have hlt : k < n := by omega
    obtain ⟨hdk, himm⟩ := hdec k hlt
    have hget : ((List.range n).map wOf)[k]? = some (wOf k) := by simp [hlt]
    have hf : fetch32 code s.pc = some (wOf k) := by rw [hpc]; exact codeAt_get hc hget
    have hc8 := a64_cArgs_lt8 k (by omega)
    let v := xWords k
    let s1 : A64St := { s with x := Function.update s.x k v, pc := s.pc + 4 }
    have h5 : BitVec.ofNat 5 (Arch.a64.cArgs.getD k 0) ≠ 31 := by
      rw [hc8]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have h5n : (BitVec.ofNat 5 (Arch.a64.cArgs.getD k 0)).toNat = k := by
      rw [hc8]; simp; omega
    have h28 : s.rsp 28 = ctx := by
      simp only [A64St.rsp, show (28 : Reg) ≠ 31 by decide, ite_false]
      rw [show (28 : Reg).toNat = 28 from rfl, hr.tracked 28 (.inl ⟨by decide, by decide, by decide⟩),
        xentryState_x28, r28]
    have hmem : s.mem = m₁.mem := hr.mem
    have hex : ExecA64 s (.ldStImm true false (BitVec.ofNat 5 (Arch.a64.cArgs.getD k 0)) 28 (imm k)) s1 := by
      have e := ExecA64.ldStImm (s := s) (load := true) (rt := BitVec.ofNat 5 (Arch.a64.cArgs.getD k 0))
        (rn := 28) (off := imm k)
      convert e using 1
      simp only [A64St.transfer64, A64St.wz, A64St.adv, h5, ite_true, ite_false, h5n, h28, himm,
        hmem, xw k hlt, s1, v]
    have step : (a64LTS code).step s none s1 := a64_step hf hdk hex
    have rel1 : RegsRel (xentryState Arch.a64 xWords (k + 1) m₁) s1 := by
      have h := rel_write_keep hr (d := k) (.inl ⟨by omega, by omega, by omega⟩) v
      have e : (xentryState Arch.a64 xWords k m₁).set k v = xentryState Arch.a64 xWords (k + 1) m₁ := by
        have := xentryRegs_succA64 xWords m₁ (n := k) (by omega)
        rw [hc8] at this
        simp only [MState.set, v]
        rw [this]; rfl
      rw [← e]; exact h
    obtain ⟨s', run, pc', rel'⟩ := ih (k + 1) s1 (by omega) (by omega) (by simp [s1, hpc]; ring) rel1
    refine ⟨s', .step (by rw [hpc]; omega) (by rw [hpc]; omega) step ?_ run, pc', rel'⟩
    rintro e u ⟨-, w', i', hf', hd', hex'⟩
    rw [hf] at hf'; cases hf'
    rw [hdk] at hd'; cases hd'
    exact a64_exec_det hex' hex (by rintro ⟨_, _, h, _⟩; cases h)

/-- **The x-entry stub of `f` at `a`** (AArch64): `nparams f ≤ 8` (and `≤ mabi.xRegs`), its load
words, then `b` to op 0 of `f`, in a plain zone. -/
def XEntryStubA64 (code : List Std.U8) (relocs : List Reloc) (costs : Nat → Option Nat)
    (mabi : Abi) (prog : Prog) (a f : Nat) : Prop :=
  prog.nparams f ≤ 8 ∧ prog.nparams f ≤ mabi.xRegs ∧
  ∃ (wOf : Nat → BitVec 32) (wb : BitVec 32) (d : BitVec 26),
    XLoadWords mabi (prog.nparams f) wOf ∧
    CodeAt code a ((List.range (prog.nparams f)).map wOf ++ [wb]) ∧
    decodeA64 wb = some (.branch false d) ∧
    brTarget (a + 4 * prog.nparams f) d.toInt = some (opAddrOf prog f 0) ∧
    A64PlainZone code relocs costs a (a + 4 * prog.nparams f + 4)

variable {W : Type} {code : List Std.U8} {relocs : List Reloc} {abi : EventABI A64St W}
  {reds : RedsBackend A64St} {costs : Nat → Option Nat} {mabi : Abi} {prog : Prog}

/-- **Through the x-entry stub** (AArch64): from `x₁` at the stub of `f`, related to `m₁` (`x28`
the `ctx` base, whose x-register words are `xWords`), the stub runs within its words to op 0 of
`f`, related to `xentryState`; the run is quiet, or empty. -/
theorem xentry_laneA64 (quiet : CodeQuietA64 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {x₁ : A64St} {m₁ : MState} {f : Nat} {ctx : BitVec 64} {xWords : Nat → BitVec 64}
    (stub : XEntryStubA64 code relocs costs mabi prog x₁.pc f) (regs : RegsRel m₁ x₁)
    (r28 : m₁.regs 28 = ctx)
    (xw : ∀ i < prog.nparams f, m₁.mem.read64 (ctx + BitVec.ofNat 64 (mabi.ctxOff (.xReg i))) =
      xWords i) :
    ∃ y, y.pc = opAddrOf prog f 0 ∧
      RegsRel (xentryState Arch.a64 xWords (prog.nparams f) m₁) y ∧
      (x₁ = y ∨ ∃ k u, QuietN (a64LTSR code relocs) abi reds costs k x₁ u ∧
        QuietPoint (a64LTSR code relocs) abi reds costs u ∧ (a64LTSR code relocs).step u none y) := by
  obtain ⟨hn8, -, wOf, wb, d, hw, hc, hdb, tgt, zone⟩ := stub
  obtain ⟨hcL, hcB⟩ := codeAt_append hc
  simp only [List.length_map, List.length_range] at hcB
  have r0 : RegsRel (xentryState Arch.a64 xWords 0 m₁) x₁ := by
    have : xentryState Arch.a64 xWords 0 m₁ = m₁ := by
      simp only [xentryState, List.take_zero, List.not_mem_nil, if_false]
    rw [this]; exact regs
  obtain ⟨s, run1, pc1, rel1⟩ := a64_xloads hw hn8 hcL r28 xw _ 0 x₁ rfl (by omega) (by simp) r0
  let y : A64St := { s with pc := opAddrOf prog f 0 }
  have hfb : fetch32 code s.pc = some wb := by rw [pc1]; exact codeAt_head hcB
  have hexb : ExecA64 s (.branch false d) y := ExecA64.branch (by rw [pc1]; exact tgt)
  have stepb : (a64LTS code).step s none y := a64_step hfb hdb hexb
  have run2 : RunWithin (a64LTS code) A64St.pc x₁.pc (x₁.pc + 4 * prog.nparams f + 4) s y := by
    refine .step (by rw [pc1]; omega) (by rw [pc1]; omega) stepb ?_
      (RunWithin.refl (L := a64LTS code) (pcOf := A64St.pc) y)
    rintro e u ⟨-, w', i', hf', hd', hex'⟩
    rw [hfb] at hf'; cases hf'
    rw [hdb] at hd'; cases hd'
    exact a64_exec_det hex' hexb (by rintro ⟨_, _, h, _⟩; cases h)
  have run := (run1.mono (Nat.le_refl _) (by omega)).trans run2
  exact ⟨y, rfl, rel1, quiet_of_runWithinA64 quiet pcOf zone run⟩

end BeamcProofs.Top
