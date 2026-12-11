/- Reduction accounting for a decoded AArch64 instruction stream. The check boundary
event is the taken branch into the yield slow path. -/
import BeamcProofs.Sim.MachToIsa.A64Run
import BeamcProofs.Sim.MachToIsa.RedsBackend

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs.A64 BeamcProofs.Spec.Mach

def a64WrittenReg : Inst → Option Reg
  | .movWide _ d _ _ | .addSubImm _ _ _ d _ _ | .addSubReg _ _ _ d _ _ _
  | .addExt d _ _ | .logicReg _ _ d _ _ _ | .logicImm _ d _ _
  | .mulAdd _ d _ _ _ | .bitfield _ d _ _ _ | .smulh d _ _ | .sdiv d _ _ | .csinc d _ _ _
  | .rev _ d _ | .extr d _ _ _ | .adr _ d _ _ => some d
  | .ldStImm true false d _ _ | .ldStUnscaled true false d _ _ | .ldStReg true false d _ _
  | .ldrRegNarrow _ d _ _ => some d
  | .fmovXD d _ | .fcvtzs d _ => some d
  -- `LDP` writes both transfer registers (its writeback form only `SP`): report `x27` if either
  -- transfer register is `x27`.
  | .pair true _ t1 t2 _ _ => if t2 = 27 then some 27 else some t1
  -- `BLR` writes the link register.
  | .blr _ => some 30
  | _ => none

private theorem wz_keep_reds (s : A64St) (d : Reg) (v : BitVec 64) (hd : d ≠ 27) :
    (s.wz d v).x 27 = s.x 27 := by
  have hn : 27 ≠ d.toNat := fun h => hd (BitVec.eq_of_toNat_eq h.symm)
  unfold A64St.wz
  split <;> simp [Function.update, hn]

private theorem wsp_keep_reds (s : A64St) (d : Reg) (v : BitVec 64) (hd : d ≠ 27) :
    (s.wsp d v).x 27 = s.x 27 := by
  have hn : 27 ≠ d.toNat := fun h => hd (BitVec.eq_of_toNat_eq h.symm)
  unfold A64St.wsp
  split <;> simp [Function.update, hn]

private theorem transfer_keep_reds (s : A64St) (load : Bool) (rt : Reg) (p : BitVec 64)
    (h : load = true → rt ≠ 27) : (s.transfer64 load rt p).x 27 = s.x 27 := by
  cases load
  · rfl
  · exact wz_keep_reds _ _ _ (h rfl)

private theorem wd_keep_reds (s : A64St) (d : Reg) (v : BitVec 64) :
    (s.wd d v).x 27 = s.x 27 := by
  simp [A64St.wd, Function.update, show 27 ≠ 32 + d.toNat by omega]

private theorem transferD_keep_reds (s : A64St) (load : Bool) (rt : Reg) (p : BitVec 64) :
    (s.transferD load rt p).x 27 = s.x 27 := by
  cases load
  · rfl
  · exact wd_keep_reds _ _ _

private theorem exec_keep_reds {s i s'} (he : ExecA64 s i s') (hi : a64WrittenReg i ≠ some 27) :
    s'.x 27 = s.x 27 := by
  cases he
  case ldStImmD | ldStUnscaledD | ldStRegD =>
    exact transferD_keep_reds _ _ _ _
  case fmovDD | fmovDX | scvtf | fpBin | fsqrt | fsubNonfiniteSelf | fneg =>
    exact wd_keep_reds _ _ _
  case branchLink => simp [A64St.wz, Function.update]
  case blr => simp [A64St.wz, Function.update]
  case fmovXD | fcvtzs =>
    exact wz_keep_reds _ _ _ (fun h => hi (congrArg some h))
  case pair load mode rt1 rt2 rn imm7 _ _ hwb =>
    have hwb' : ∀ (t : A64St) (v : BitVec 64), mode ≠ 2 → (t.wsp rn v).x 27 = t.x 27 := by
      intro t v hm; rw [hwb hm]; rfl
    unfold A64St.pairExec
    simp only [A64St.adv]
    cases load
    · simp only [Bool.false_eq_true, ite_false]
      split
      · rfl
      · next hm => exact hwb' _ _ hm
    · have h2 : rt2 ≠ 27 := by
        intro h; subst h; simp [a64WrittenReg] at hi
      have h1 : rt1 ≠ 27 := by
        intro h; subst h; simp [a64WrittenReg] at hi
      simp only [ite_true]
      split
      · rw [wz_keep_reds _ _ _ h2, wz_keep_reds _ _ _ h1]
      · next hm => rw [hwb' _ _ hm, wz_keep_reds _ _ _ h2, wz_keep_reds _ _ _ h1]
  all_goals
    first
    | rfl
    | (simp only [a64WrittenReg, ne_eq, Option.some.injEq] at hi
       simp only [A64St.adv, A64St.setF]
       first
       | exact wz_keep_reds _ _ _ hi
       | exact wsp_keep_reds _ _ _ hi
       | (apply transfer_keep_reds
          intro h; subst_vars
          simpa [a64WrittenReg] using hi)
       | (split <;> first | exact wz_keep_reds _ _ _ hi | exact wsp_keep_reds _ _ _ hi))

private def a64Debit (s : A64St) (imm : BitVec 12) : A64St :=
  let a := s.x 27
  let b := imm.setWidth 64
  { s with pc := s.pc + 4, x := Function.update s.x 27 (a - b), nzcv := subFlags a b }

def A64Ordinary (code : List Std.U8) (s s' : A64St) : Prop :=
  ∃ w i, fetch32 code s.pc = some w ∧ decodeA64 w = some i ∧
    a64WrittenReg i ≠ some 27 ∧ ExecA64 s i s'

def A64Reduction (code : List Std.U8) (s : A64St) (c : Nat) (taken : Bool)
    (s' : A64St) : Prop :=
  ∃ (imm : BitVec 12) (disp : BitVec 19) (w1 w2 : BitVec 32),
    c = imm.toNat ∧ fetch32 code s.pc = some w1 ∧
    decodeA64 w1 = some (.addSubImm true true false 27 27 imm) ∧
    fetch32 code (s.pc + 4) = some w2 ∧ decodeA64 w2 = some (.bcond 13 disp) ∧
    taken = condHolds (a64Debit s imm).nzcv 13 ∧ ExecA64 (a64Debit s imm) (.bcond 13 disp) s'

/-- **A decoded `subs x27, x27, #c; b.le` is a reduction check from every state at its
address**, whichever way the branch goes (the slow-path target in range). The form of a reduction
site in the AArch64 F0 image; `Top/F0/RedsSitesWitness.lean` instantiates it on every site. -/
theorem a64Reduction_of {code : List Std.U8} {s : A64St} {imm : BitVec 12} {disp : BitVec 19}
    {w1 w2 : BitVec 32} (hf1 : fetch32 code s.pc = some w1)
    (hd1 : decodeA64 w1 = some (.addSubImm true true false 27 27 imm))
    (hf2 : fetch32 code (s.pc + 4) = some w2) (hd2 : decodeA64 w2 = some (.bcond 13 disp))
    (target : ∃ t, brTarget (s.pc + 4) disp.toInt = some t) :
    ∃ taken t, A64Reduction code s imm.toNat taken t := by
  cases taken : condHolds (a64Debit s imm).nzcv 13 with
  | false => exact ⟨false, _, imm, disp, w1, w2, rfl, hf1, hd1, hf2, hd2, taken.symm,
      ExecA64.bcondNot taken⟩
  | true =>
    obtain ⟨t, ht⟩ := target
    exact ⟨true, _, imm, disp, w1, w2, rfl, hf1, hd1, hf2, hd2, taken.symm,
      ExecA64.bcondTaken taken ht⟩

/-- The reduction check consists of exactly two executable ISA steps. -/
theorem a64_reduction_steps {code s c taken s'} (h : A64Reduction code s c taken s') :
    ∃ mid, (a64LTS code).step s none mid ∧ (a64LTS code).step mid none s' := by
  obtain ⟨imm, disp, w1, w2, _, hf1, hd1, hf2, hd2, _, hb⟩ := h
  refine ⟨a64Debit s imm, a64_step hf1 hd1 ?_, a64_step hf2 hd2 hb⟩
  have he := ExecA64.addSubImm (s := s) (sub := true) (flags := true) (lsl := false)
    (rd := 27) (rn := 27) (imm12 := imm)
  simpa [a64Debit, A64St.adv, A64St.setF, A64St.wz, A64St.rsp] using he

private theorem a64_check_debits (code : List Std.U8) (s : A64St) (c : Nat) (s' : A64St)
    (h : A64Reduction code s c false s') :
    redsNat (s'.x 27) + c = redsNat (s.x 27) := by
  obtain ⟨imm, disp, w1, w2, rfl, _, _, _, _, hn, hbranch⟩ := h
  let a := s.x 27
  let b := imm.setWidth 64
  have hb : b.toInt = imm.toNat := by
    rw [BitVec.toInt_setWidth]
    have hx := imm.isLt
    apply Int.bmod_eq_of_le <;> norm_num at *; omega
  have hc := condHolds_sub .Le a b (a.sle b) rfl
  change false = condHolds (subFlags a b) 13 at hn
  have hlt : b.toInt < a.toInt := by
    change condHolds (subFlags a b) 13 = decide (a.toInt ≤ b.toInt) at hc
    rw [← hn] at hc
    exact lt_of_not_ge (of_decide_eq_false hc.symm)
  rw [exec_keep_reds hbranch (by simp [a64WrittenReg])]
  change redsNat (Function.update s.x 27 (a - b) 27) + imm.toNat = redsNat a
  simpa only [Function.update_self] using reds_sub a b imm.toNat hb hlt

def a64RedsBackend (code : List Std.U8) : RedsBackend A64St where
  pc := A64St.pc
  counter s := s.x 27
  ordinary := A64Ordinary code
  check := A64Reduction code
  ordinary_preserves := by rintro _ _ ⟨_, _, _, _, hi, he⟩; exact exec_keep_reds he hi
  check_debits := a64_check_debits code

theorem a64_reds_contract (code : List Std.U8) (costs : Nat → Option Nat)
    (hc : ∀ p c, costs p = some c → 1 ≤ c) :
    RedsContractCost ((a64RedsBackend code).machine costs) (fun p => (costs p).getD 0) :=
  (a64RedsBackend code).contract costs hc

end BeamcProofs.Sim
