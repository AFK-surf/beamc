/-
Executable small-step semantics for the modeled AArch64 fragment, proved sound
against the exact `(a64LTS code).step` relation used by the backend refinement
theorems (`BeamcProofs.Sim.MachToIsa.A64Isa`).
-/
import BeamcProofs.Sim.MachToIsa.A64Isa
import BeamcProofs.Sim.MachToIsa.A64BranchIsland
import BeamcProofs.DiffFuzz.X86Step

open Aeneas Aeneas.Std

namespace BeamcProofs.DiffFuzz

open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Sim

/-- Compute `len = HighestSetBit(N : NOT(imms))` for an A64 13-bit logical bitmask. -/
private def armBitMaskLen (bm : Nat) : Option Nat :=
  let v := bm / 4096 % 2 * 64 + (63 - bm % 64)
  if 64 ≤ v then some 6
  else if 32 ≤ v then some 5
  else if 16 ≤ v then some 4
  else if 8 ≤ v then some 3
  else if 4 ≤ v then some 2
  else if 2 ≤ v then some 1
  else none

/-- Computable Arm `DecodeBitMasks(N, imms, immr)` for 64-bit logical immediates. -/
def decodeArmBitMask (bm : BitVec 13) : Option (BitVec 64) :=
  let n := bm.toNat
  match armBitMaskLen n with
  | none => none
  | some len =>
    let e := 2 ^ len
    let s := n % 64 % e
    let r := n / 64 % 64 % e
    if s = e - 1 then none
    else some (BitVec.ofFn fun j : Fin 64 => decide ((j.val % e + r) % e ≤ s))

theorem decodeArmBitMask_sound {bm : BitVec 13} {imm : BitVec 64}
    (h : decodeArmBitMask bm = some imm) : ArmBitMask bm.toNat imm := by
  unfold decodeArmBitMask at h
  have hlt : bm.toNat / 4096 % 2 * 64 + (63 - bm.toNat % 64) < 128 := by
    have : bm.toNat / 4096 % 2 < 2 := Nat.mod_lt _ (by decide)
    omega
  cases hlen : armBitMaskLen bm.toNat with
  | none => simp [hlen] at h
  | some len =>
    simp only [hlen] at h
    split at h
    · cases h
    · next hne =>
      cases h
      have hbounds : 1 ≤ len ∧ len ≤ 6 ∧
          2 ^ len ≤ bm.toNat / 4096 % 2 * 64 + (63 - bm.toNat % 64) ∧
          bm.toNat / 4096 % 2 * 64 + (63 - bm.toNat % 64) < 2 ^ (len + 1) := by
        unfold armBitMaskLen at hlen
        dsimp only at hlen
        split_ifs at hlen <;> cases hlen <;> omega
      refine ⟨len, hbounds.1, hbounds.2.1, hbounds.2.2.1, hbounds.2.2.2, hne, ?_⟩
      intro j hj
      rw [BitVec.getLsbD_eq_getElem hj, BitVec.getElem_ofFn]

private def decA64BinEnabled (op : mach.FloatBin) (a b : BitVec 64) : Bool :=
  decide (F64.finite a) && decide (F64.finite b) &&
    match op with
    | .Div => decide (F64.decoded b ≠ 0)
    | _ => true

private theorem decA64BinEnabled_sound {op : mach.FloatBin} {a b : BitVec 64}
    (h : decA64BinEnabled op a b = true) : F64.binEnabled op a b := by
  unfold decA64BinEnabled at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1, h.1.2, ?_⟩
  cases op <;> simp_all

private def decA64SqrtEnabled (a : BitVec 64) : Bool :=
  decide (F64.finite a) && decide (0 ≤ F64.decoded a)

private theorem decA64SqrtEnabled_sound {a : BitVec 64}
    (h : decA64SqrtEnabled a = true) : F64.sqrtEnabled a := by
  unfold decA64SqrtEnabled at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

private def decA64TruncInRange (a : BitVec 64) : Bool :=
  decide (F64.finite a) &&
    decide (-(2 ^ 63 : Int) ≤ F64.trunc a) &&
    decide (F64.trunc a < (2 ^ 63 : Int))

private theorem decA64TruncInRange_sound {a : BitVec 64}
    (h : decA64TruncInRange a = true) : F64.truncInRange a := by
  unfold decA64TruncInRange at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private def decodeFpBinOp : BitVec 4 → Option mach.FloatBin
  | 0#4 => some .Mul
  | 1#4 => some .Div
  | 2#4 => some .Add
  | 3#4 => some .Sub
  | _ => none

private theorem decodeFpBinOp_sound {opc : BitVec 4} {op : mach.FloatBin}
    (h : decodeFpBinOp opc = some op) : fpOpcode op = opc := by
  unfold decodeFpBinOp at h
  split at h <;> cases h <;> rfl

/-- Executable single-step interpreter for decoded AArch64 instructions. -/
def execA64Step (s : A64St) (i : A64.Inst) : Option A64St :=
  match i with
  | .movWide opc rd imm hw =>
    if opc = 2#2 then
      some (s.wz rd (imm.setWidth 64 <<< (16 * hw.toNat))).adv
    else if opc = 0#2 then
      some (s.wz rd (~~~(imm.setWidth 64 <<< (16 * hw.toNat)))).adv
    else if opc = 3#2 then
      let x := s.rz rd
      let y := (x &&& ~~~(0xFFFF#64 <<< (16 * hw.toNat))) ||| (imm.setWidth 64 <<< (16 * hw.toNat))
      some (s.wz rd y).adv
    else none
  | .addSubImm sub flags lsl rd rn imm12 =>
    let b := imm12.setWidth 64 <<< (if lsl then 12 else 0)
    let a := s.rsp rn
    let y := if sub then a - b else a + b
    some (if flags then ((s.wz rd y).setF (if sub then subFlags a b else addFlags a b)).adv
          else (s.wsp rd y).adv)
  | .addSubReg sub flags sh rd rn rm amt =>
    if sh.toNat < 3 then
      let b := shiftReg sh (s.rz rm) amt
      let a := s.rz rn
      let y := if sub then a - b else a + b
      some (if flags then ((s.wz rd y).setF (if sub then subFlags a b else addFlags a b)).adv
            else (s.wz rd y).adv)
    else none
  | .addExt rd rn rm =>
    some (s.wsp rd (s.rsp rn + s.rz rm)).adv
  | .logicReg opc sh rd rn rm amt =>
    let y := logicOp opc (s.rz rn) (shiftReg sh (s.rz rm) amt)
    some (if opc = 3#2 then ((s.wz rd y).setF (logicFlags y)).adv else (s.wz rd y).adv)
  | .logicImm opc rd rn bm =>
    match decodeArmBitMask bm with
    | none => none
    | some imm =>
      let y := logicOp opc (s.rz rn) imm
      some (if opc = 3#2 then ((s.wz rd y).setF (logicFlags y)).adv else (s.wsp rd y).adv)
  | .mulAdd sub rd rn rm ra =>
    some (s.wz rd (if sub then s.rz ra - s.rz rn * s.rz rm else s.rz ra + s.rz rn * s.rz rm)).adv
  | .smulh rd rn rm =>
    some (s.wz rd (signedHigh64 (s.rz rn) (s.rz rm))).adv
  | .csinc rd rn rm c =>
    some (s.wz rd (if condHolds s.nzcv c then s.rz rn else s.rz rm + 1)).adv
  | .ldStImm load false rt rn off =>
    some (s.transfer64 load rt (s.rsp rn + off.setWidth 64 * 8)).adv
  | .ldStUnscaled load false rt rn off =>
    some (s.transfer64 load rt (s.rsp rn + off.signExtend 64)).adv
  | .ldStReg load false rt rn rm =>
    some (s.transfer64 load rt (s.rsp rn + s.rz rm)).adv
  | .ldStImm load true rt rn off =>
    some (s.transferD load rt (s.rsp rn + off.setWidth 64 * 8)).adv
  | .ldStUnscaled load true rt rn off =>
    some (s.transferD load rt (s.rsp rn + off.signExtend 64)).adv
  | .ldStReg load true rt rn rm =>
    some (s.transferD load rt (s.rsp rn + s.rz rm)).adv
  | .fcmp a b =>
    some (s.setF (a64FloatFlags (F64.compareWords (s.d a) (s.d b)))).adv
  | .fpBin opc rd rn rm =>
    if opc = 3#4 && rn == rm && !decide (F64.finite (s.d rn)) then
      some (s.wd rd canonicalQNaN).adv
    else
      match decodeFpBinOp opc with
      | some fop =>
        if decA64BinEnabled fop (s.d rn) (s.d rm) then
          some (s.wd rd (F64.binWord fop (s.d rn) (s.d rm))).adv
        else none
      | none => none
  | .fsqrt rd rn =>
    if decA64SqrtEnabled (s.d rn) then
      some (s.wd rd (F64.sqrtWord (s.d rn))).adv
    else none
  | .scvtf rd rn =>
    some (s.wd rd (F64.ofSigned (s.rz rn))).adv
  | .fcvtzs rd rn =>
    if decA64TruncInRange (s.d rn) then
      some (s.wz rd (F64.truncWord (s.d rn))).adv
    else none
  | .fmovDD rd rn => some (s.wd rd (s.d rn)).adv
  | .fmovDX rd rn => some (s.wd rd (s.rz rn)).adv
  | .fmovXD rd rn => some (s.wz rd (s.d rn)).adv
  | .bitfield signed rd rn immr imms =>
    if imms = 63#6 then
      some (s.wz rd (if signed then (s.rz rn).sshiftRight immr.toNat else s.rz rn >>> immr.toNat)).adv
    else if !signed && immr = 0#6 - (63#6 - imms) then
      let n := 63#6 - imms
      some (s.wz rd (s.rz rn <<< n.toNat)).adv
    else none
  | .branch false imm26 =>
    match brTarget s.pc imm26.toInt with
    | some t => some { s with pc := t }
    | none => none
  | .branch true imm26 =>
    match brTarget s.pc imm26.toInt with
    | some t => some { s.wz 30 (BitVec.ofNat 64 (s.pc + 4)) with pc := t }
    | none => none
  | .ret => some { s with pc := (s.x 30).toNat }
  | .bcond cond imm19 =>
    if condHolds s.nzcv cond then
      match brTarget s.pc imm19.toInt with
      | some t => some { s with pc := t }
      | none => none
    else some s.adv
  | .cbz nz rt imm19 =>
    if cbTaken nz (s.rz rt) then
      match brTarget s.pc imm19.toInt with
      | some t => some { s with pc := t }
      | none => none
    else some s.adv
  | .tbz nz rt bit imm14 =>
    if tbTaken nz (s.rz rt) bit then
      match brTarget s.pc imm14.toInt with
      | some t => some { s with pc := t }
      | none => none
    else some s.adv
  | .nop => some s.adv
  | .ldrRegNarrow size rt rn rm =>
    if size.toNat < 3 then
      some (s.wz rt (s.mem.readSized (s.rsp rn + s.rz rm) (2 ^ size.toNat))).adv
    else none
  | .fneg rd rn => some (s.wd rd (s.d rn ^^^ signMask)).adv
  | .rev wide rd rn => some (s.wz rd (bswapVal wide (s.rz rn))).adv
  | .extr rd rn rm lsb =>
    if rn = rm then some (s.wz rd ((s.rz rn).rotateRight lsb.toNat)).adv else none
  | .sdiv rd rn rm =>
    some (s.wz rd (BitVec.ofInt 64 ((s.rz rn).toInt.tdiv (s.rz rm).toInt))).adv
  | .adr page rd lo hi =>
    some (s.wz rd (if page then (BitVec.ofNat 64 s.pc &&& ~~~0xFFF#64) + ((hi ++ lo).signExtend 64 <<< 12)
      else BitVec.ofNat 64 s.pc + (hi ++ lo).signExtend 64)).adv
  | .br rn => some { s with pc := (s.rz rn).toNat }
  | .blr rn => some { s.wz 30 (BitVec.ofNat 64 (s.pc + 4)) with pc := (s.rz rn).toNat }
  | .pair load mode rt1 rt2 rn imm7 =>
    if mode ≠ 0 ∧ (load = true → rt1 ≠ rt2) ∧ (mode ≠ 2 → rn = 31) then
      some (s.pairExec load mode rt1 rt2 rn imm7)
    else none
  | _ => none

set_option maxHeartbeats 1200000 in
/-- Soundness of `execA64Step`: every accepted transition satisfies `ExecA64`. -/
theorem execA64Step_sound {s s' : A64St} {i : A64.Inst}
    (h : execA64Step s i = some s') : ExecA64 s i s' := by
  cases i with
  | movWide opc rd imm hw =>
    dsimp only [execA64Step] at h
    split at h
    · next h2 => cases h; exact ExecA64.movWide (Or.inl ⟨h2, rfl⟩)
    · split at h
      · next h0 => cases h; exact ExecA64.movWide (Or.inr (Or.inl ⟨h0, rfl⟩))
      · split at h
        · next h3 => cases h; exact ExecA64.movWide (Or.inr (Or.inr ⟨h3, rfl⟩))
        · cases h
  | addSubImm sub flags lsl rd rn imm12 =>
    dsimp only [execA64Step] at h; cases h; exact ExecA64.addSubImm
  | addSubReg sub flags sh rd rn rm amt =>
    dsimp only [execA64Step] at h
    split at h
    · next hsh => cases h; exact ExecA64.addSubReg hsh
    · cases h
  | addExt rd rn rm =>
    dsimp only [execA64Step] at h; cases h; exact ExecA64.addExt
  | logicReg opc sh rd rn rm amt =>
    dsimp only [execA64Step] at h; cases h; exact ExecA64.logicReg
  | logicImm opc rd rn bm =>
    dsimp only [execA64Step] at h
    cases hbm : decodeArmBitMask bm with
    | none => rw [hbm] at h; cases h
    | some imm =>
      rw [hbm] at h; dsimp only at h; cases h
      exact ExecA64.logicImm (decodeArmBitMask_sound hbm)
  | mulAdd sub rd rn rm ra =>
    dsimp only [execA64Step] at h; cases h; exact ExecA64.mulAdd
  | smulh rd rn rm =>
    dsimp only [execA64Step] at h; cases h; exact ExecA64.smulh
  | csinc rd rn rm c =>
    dsimp only [execA64Step] at h; cases h; exact ExecA64.csinc
  | ldStImm load fp rt rn off =>
    cases fp <;> dsimp only [execA64Step] at h <;> cases h
    · exact ExecA64.ldStImm
    · exact ExecA64.ldStImmD
  | ldStUnscaled load fp rt rn off =>
    cases fp <;> dsimp only [execA64Step] at h <;> cases h
    · exact ExecA64.ldStUnscaled
    · exact ExecA64.ldStUnscaledD
  | ldStReg load fp rt rn rm =>
    cases fp <;> dsimp only [execA64Step] at h <;> cases h
    · exact ExecA64.ldStReg
    · exact ExecA64.ldStRegD
  | fcmp a b =>
    dsimp only [execA64Step] at h; cases h; exact ExecA64.fcmp
  | fpBin opc rd rn rm =>
    dsimp only [execA64Step] at h
    split at h
    · next hsub =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not] at hsub
      obtain ⟨⟨h3, heq⟩, hnf⟩ := hsub
      subst h3 heq; cases h
      exact ExecA64.fsubNonfiniteSelf hnf canonicalQNaN_isNaN
    · cases hf : decodeFpBinOp opc with
      | none => rw [hf] at h; cases h
      | some fop =>
        rw [hf] at h; dsimp only at h
        split at h
        · next hen =>
          cases h
          rw [← decodeFpBinOp_sound hf]
          exact ExecA64.fpBin (decA64BinEnabled_sound hen)
        · cases h
  | fsqrt rd rn =>
    dsimp only [execA64Step] at h
    split at h
    · next hen => cases h; exact ExecA64.fsqrt (decA64SqrtEnabled_sound hen)
    · cases h
  | scvtf rd rn =>
    dsimp only [execA64Step] at h; cases h; exact ExecA64.scvtf
  | fcvtzs rd rn =>
    dsimp only [execA64Step] at h
    split at h
    · next htr => cases h; exact ExecA64.fcvtzs (decA64TruncInRange_sound htr)
    · cases h
  | fmovDD rd rn => dsimp only [execA64Step] at h; cases h; exact ExecA64.fmovDD
  | fmovDX rd rn => dsimp only [execA64Step] at h; cases h; exact ExecA64.fmovDX
  | fmovXD rd rn => dsimp only [execA64Step] at h; cases h; exact ExecA64.fmovXD
  | bitfield signed rd rn immr imms =>
    dsimp only [execA64Step] at h
    split at h
    · next h63 => subst h63; cases h; exact ExecA64.bitfieldRight
    · split at h
      · next hcond =>
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
        obtain ⟨hns, himmr⟩ := hcond
        subst hns
        cases h
        generalize hn : 63#6 - imms = n at himmr ⊢
        have himms : imms = 63#6 - n := by
          rw [← hn]
          apply BitVec.eq_of_toNat_eq
          simp
        rw [himmr, himms]
        exact ExecA64.bitfieldLsl
      · cases h
  | branch link imm26 =>
    cases link <;> dsimp only [execA64Step] at h
    · cases ht : brTarget s.pc imm26.toInt with
      | none => rw [ht] at h; cases h
      | some t => rw [ht] at h; dsimp only at h; cases h; exact ExecA64.branch ht
    · cases ht : brTarget s.pc imm26.toInt with
      | none => rw [ht] at h; cases h
      | some t => rw [ht] at h; dsimp only at h; cases h; exact ExecA64.branchLink ht
  | ret => dsimp only [execA64Step] at h; cases h; exact ExecA64.ret
  | bcond cond imm19 =>
    dsimp only [execA64Step] at h
    cases hc : condHolds s.nzcv cond with
    | false =>
      simp only [hc, Bool.false_eq_true, ite_false] at h; cases h
      exact ExecA64.bcondNot hc
    | true =>
      simp only [hc, ite_true] at h
      cases ht : brTarget s.pc imm19.toInt with
      | none => rw [ht] at h; cases h
      | some t => rw [ht] at h; dsimp only at h; cases h; exact ExecA64.bcondTaken hc ht
  | cbz nz rt imm19 =>
    dsimp only [execA64Step] at h
    cases hc : cbTaken nz (s.rz rt) with
    | false =>
      simp only [hc, Bool.false_eq_true, ite_false] at h; cases h
      exact ExecA64.cbzNot hc
    | true =>
      simp only [hc, ite_true] at h
      cases ht : brTarget s.pc imm19.toInt with
      | none => rw [ht] at h; cases h
      | some t => rw [ht] at h; dsimp only at h; cases h; exact ExecA64.cbzTaken hc ht
  | tbz nz rt bit imm14 =>
    dsimp only [execA64Step] at h
    cases hc : tbTaken nz (s.rz rt) bit with
    | false =>
      simp only [hc, Bool.false_eq_true, ite_false] at h; cases h
      exact ExecA64.tbzNot hc
    | true =>
      simp only [hc, ite_true] at h
      cases ht : brTarget s.pc imm14.toInt with
      | none => rw [ht] at h; cases h
      | some t => rw [ht] at h; dsimp only at h; cases h; exact ExecA64.tbzTaken hc ht
  | nop => dsimp only [execA64Step] at h; cases h; exact ExecA64.nop
  | ldrRegNarrow size rt rn rm =>
    dsimp only [execA64Step] at h
    split at h
    · next hsz => cases h; exact ExecA64.ldrRegNarrow hsz
    · cases h
  | fneg rd rn => dsimp only [execA64Step] at h; cases h; exact ExecA64.fneg
  | rev wide rd rn => dsimp only [execA64Step] at h; cases h; exact ExecA64.rev
  | extr rd rn rm lsb =>
    dsimp only [execA64Step] at h
    split at h
    · next heq => subst heq; cases h; exact ExecA64.extrRor
    · cases h
  | sdiv rd rn rm => dsimp only [execA64Step] at h; cases h; exact ExecA64.sdiv
  | adr page rd lo hi => dsimp only [execA64Step] at h; cases h; exact ExecA64.adr
  | br rn => dsimp only [execA64Step] at h; cases h; exact ExecA64.br
  | blr rn => dsimp only [execA64Step] at h; cases h; exact ExecA64.blr
  | pair load mode rt1 rt2 rn imm7 =>
    dsimp only [execA64Step] at h
    split at h
    · next hc => cases h; exact ExecA64.pair hc.1 hc.2.1 hc.2.2
    · cases h
  | _ => dsimp only [execA64Step] at h; cases h

/-- The one nondeterministic `ExecA64` case: `FSUB Dd, Dn, Dn` on a nonfinite `Dn`
(`ExecA64.fsubNonfiniteSelf`), whose result is an arbitrary NaN. -/
def _root_.BeamcProofs.Sim.A64NanSelf (s : A64St) (i : A64.Inst) : Prop :=
  ∃ d a, i = .fpBin (fpOpcode .Sub) d a a ∧ ¬ F64.finite (s.d a)

private theorem pow_window_unique {a b X : Nat} (ha : 2 ^ a ≤ X) (ha' : X < 2 ^ (a + 1))
    (hb : 2 ^ b ≤ X) (hb' : X < 2 ^ (b + 1)) : a = b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show a + 1 ≤ b by omega); omega
  · exact h
  · have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show b + 1 ≤ a by omega); omega

/-- Completeness of `decodeArmBitMask`: it decodes every Arm logical immediate. -/
theorem decodeArmBitMask_complete {bm : BitVec 13} {imm : BitVec 64}
    (h : ArmBitMask bm.toNat imm) : decodeArmBitMask bm = some imm := by
  cases hd : decodeArmBitMask bm with
  | some v => rw [armBitMask_unique (decodeArmBitMask_sound hd) h]
  | none =>
    exfalso
    obtain ⟨len, h1, h6, hlo, hhi, hne, -⟩ := h
    have h2 : 2 ≤ 2 ^ len := by
      have := Nat.pow_le_pow_right (show 0 < 2 by omega) h1; simpa using this
    unfold decodeArmBitMask at hd
    cases hlen : armBitMaskLen bm.toNat with
    | none =>
      unfold armBitMaskLen at hlen
      dsimp only at hlen
      split_ifs at hlen
      omega
    | some len' =>
      simp only [hlen] at hd
      split at hd
      · next hs =>
        have hbounds : 2 ^ len' ≤ bm.toNat / 4096 % 2 * 64 + (63 - bm.toNat % 64) ∧
            bm.toNat / 4096 % 2 * 64 + (63 - bm.toNat % 64) < 2 ^ (len' + 1) := by
          have : bm.toNat / 4096 % 2 < 2 := Nat.mod_lt _ (by decide)
          unfold armBitMaskLen at hlen
          dsimp only at hlen
          split_ifs at hlen <;> cases hlen <;> omega
        have := pow_window_unique hlo hhi hbounds.1 hbounds.2
        subst this
        exact hne hs
      · cases hd

private theorem decA64BinEnabled_complete {op : mach.FloatBin} {a b : BitVec 64}
    (h : F64.binEnabled op a b) : decA64BinEnabled op a b = true := by
  obtain ⟨ha, hb, hc⟩ := h
  unfold decA64BinEnabled
  cases op <;> simp_all

private theorem decA64SqrtEnabled_complete {a : BitVec 64}
    (h : F64.sqrtEnabled a) : decA64SqrtEnabled a = true := by
  unfold decA64SqrtEnabled
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact h

private theorem decA64TruncInRange_complete {a : BitVec 64}
    (h : F64.truncInRange a) : decA64TruncInRange a = true := by
  unfold decA64TruncInRange
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

/-- Completeness of `execA64Step`: outside the arbitrary-NaN `FSUB` case it computes every
`ExecA64` transition. -/
theorem execA64Step_complete {s s' : A64St} {i : A64.Inst}
    (h : ExecA64 s i s') (hn : ¬ A64NanSelf s i) : execA64Step s i = some s' := by
  cases h
  case movWide opc rd imm hw y hmov =>
    simp only [MovStep] at hmov
    rcases hmov with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  case addSubReg sub flags sh rd rn rm amt hsh => simp only [execA64Step.eq_def, hsh, ↓reduceIte]
  case logicImm opc rd rn bm imm hbm => simp only [execA64Step.eq_def, decodeArmBitMask_complete hbm]; rfl
  case ldrRegNarrow size rt rn rm hsz => simp only [execA64Step.eq_def, hsz, ↓reduceIte]
  case fsubNonfiniteSelf d a nan hnf hnan => exact absurd ⟨d, a, rfl, hnf⟩ hn
  case fpBin op rd rn rm hen =>
    have hf := hen.1
    cases op <;>
      simp [execA64Step.eq_def, fpOpcode, decodeFpBinOp, hf, decA64BinEnabled_complete hen]
  case fsqrt rd rn hen => simp [execA64Step.eq_def, decA64SqrtEnabled_complete hen]
  case fcvtzs rd rn htr => simp [execA64Step.eq_def, decA64TruncInRange_complete htr]
  case bitfieldLsl rd rn n =>
    by_cases hn0 : n = 0
    · subst hn0
      simp [execA64Step.eq_def]
    · have hne : 63#6 - n ≠ 63#6 := by
        intro h
        apply hn0
        bv_omega
      simp [execA64Step.eq_def, hne]
  case extrRor rd rn lsb => simp [execA64Step.eq_def]
  case branch imm t ht => simp [execA64Step.eq_def, ht]
  case branchLink imm t ht => simp [execA64Step.eq_def, ht]
  case bcondTaken cond imm t hc ht => simp [execA64Step.eq_def, hc, ht]
  case bcondNot cond imm hc => simp [execA64Step.eq_def, hc]
  case cbzTaken nz rt imm t hc ht => simp [execA64Step.eq_def, hc, ht]
  case cbzNot nz rt imm hc => simp [execA64Step.eq_def, hc]
  case tbzTaken nz rt bit imm t hc ht => simp [execA64Step.eq_def, hc, ht]
  case tbzNot nz rt bit imm hc => simp [execA64Step.eq_def, hc]
  case pair load mode rt1 rt2 rn imm7 h0 h1 h2 =>
    simp only [execA64Step.eq_def]
    rw [ite_eq_left ⟨h0, h1, h2⟩]
  all_goals rfl

/-- Single step of the executable AArch64 semantics over a code buffer. -/
def a64StepExec (code : List Std.U8) (s : A64St) : Option A64St :=
  match fetch32 code s.pc with
  | none => none
  | some w =>
    match decodeA64 w with
    | none => none
    | some i => execA64Step s i

/-- **Soundness theorem**: every step of `a64StepExec` is a valid transition of `(a64LTS code).step`. -/
theorem a64StepExec_sound {code : List Std.U8} {s s' : A64St}
    (h : a64StepExec code s = some s') : (a64LTS code).step s none s' := by
  unfold a64StepExec at h
  cases hf : fetch32 code s.pc with
  | none => rw [hf] at h; cases h
  | some w =>
    rw [hf] at h; dsimp only at h
    cases hd : decodeA64 w with
    | none => rw [hd] at h; cases h
    | some i =>
      rw [hd] at h; dsimp only at h
      exact ⟨rfl, w, i, hf, hd, execA64Step_sound h⟩

/-- Multi-step execution until `s.pc = code.length` (snippet exit) or fuel exhaustion / stuck. -/
def a64RunExec (code : List Std.U8) : Nat → A64St → Option A64St
  | 0, s => if s.pc = code.length then some s else none
  | fuel + 1, s =>
    if s.pc = code.length then some s
    else
      match a64StepExec code s with
      | some s' => a64RunExec code fuel s'
      | none => none

/-- Reflexive-transitive closure of quiet `(a64LTS code).step` transitions. -/
inductive A64Star (code : List Std.U8) : A64St → A64St → Prop where
  | refl (s : A64St) : A64Star code s s
  | step {s s' s'' : A64St} : (a64LTS code).step s none s' → A64Star code s' s'' →
      A64Star code s s''

/-- **Multi-step soundness**: every completed `a64RunExec` run is a valid `(a64LTS code)` execution
ending at `s'.pc = code.length`. -/
theorem a64RunExec_sound {code : List Std.U8} {fuel : Nat} {s s' : A64St}
    (h : a64RunExec code fuel s = some s') :
    A64Star code s s' ∧ s'.pc = code.length := by
  induction fuel generalizing s with
  | zero =>
    unfold a64RunExec at h
    split at h
    · next heq => cases h; exact ⟨A64Star.refl _, heq⟩
    · cases h
  | succ fuel ih =>
    unfold a64RunExec at h
    split at h
    · next heq => cases h; exact ⟨A64Star.refl _, heq⟩
    · cases hstep : a64StepExec code s with
      | none => simp [hstep] at h
      | some mid =>
        rw [hstep] at h
        obtain ⟨hstar, hend⟩ := ih h
        exact ⟨A64Star.step (a64StepExec_sound hstep) hstar, hend⟩

/-- Executable single step for `a64NativeLTS` (adds branch-island veneer instructions
`adr`, `ldrsw x17, [x16, #16]`, `br x16` on top of `ExecA64`). -/
def a64NativeStepExec (fetch : Nat → Option (BitVec 32)) (s : A64St) : Option A64St :=
  match fetch s.pc with
  | none => none
  | some w =>
    if w = 0xB9801211#32 then
      match fetch ((s.x 16 + 16).toNat) with
      | some lit => some (s.wz 17 (lit.signExtend 64)).adv
      | none => none
    else if w = 0xD61F0200#32 then
      if (s.x 16).toNat % 4 = 0 then some { s with pc := (s.x 16).toNat } else none
    else
      match decodeA64 w with
      | none => none
      | some (.adr false rd lo hi) =>
        some (s.wz rd (BitVec.ofNat 64 s.pc + (hi ++ lo).signExtend 64)).adv
      | some i => execA64Step s i

/-- **Soundness of `a64NativeStepExec`**: every step satisfies `(a64NativeLTS fetch).step`. -/
theorem a64NativeStepExec_sound {fetch : Nat → Option (BitVec 32)} {s s' : A64St}
    (h : a64NativeStepExec fetch s = some s') : (a64NativeLTS fetch).step s none s' := by
  unfold a64NativeStepExec at h
  cases hw : fetch s.pc with
  | none => simp [hw] at h
  | some w =>
    simp only [hw] at h
    split at h
    · next hldr =>
      subst hldr
      cases hl : fetch ((s.x 16 + 16).toNat) with
      | none => rw [hl] at h; cases h
      | some lit =>
        rw [hl] at h; cases h
        exact ⟨rfl, A64NativeStep.islandLoad hw hl⟩
    · split at h
      · next hbr =>
        subst hbr
        split at h
        · next hal => cases h; exact ⟨rfl, A64NativeStep.islandBranch hw hal⟩
        · cases h
      · cases hd : decodeA64 w with
        | none => simp [hd] at h
        | some i =>
          simp only [hd] at h
          cases i with
          | adr page rd lo hi =>
            cases page
            · simp only at h; cases h
              exact ⟨rfl, A64NativeStep.adr hw hd⟩
            · exact ⟨rfl, A64NativeStep.isa hw hd (execA64Step_sound h)⟩
          | _ =>
            exact ⟨rfl, A64NativeStep.isa hw hd (execA64Step_sound h)⟩

/-- Multi-step execution for `a64NativeLTS` starting at `codeBase` until `pc = codeBase + code.length`. -/
def a64NativeRunExec (code : List Std.U8) (codeBase : Nat) : Nat → A64St → Option A64St
  | 0, s => if s.pc = codeBase + code.length then some s else none
  | fuel + 1, s =>
    if s.pc = codeBase + code.length then some s
    else
      let fetch := fun addr => if codeBase ≤ addr then fetch32 code (addr - codeBase) else none
      match a64NativeStepExec fetch s with
      | some s' => a64NativeRunExec code codeBase fuel s'
      | none => none

end BeamcProofs.DiffFuzz
