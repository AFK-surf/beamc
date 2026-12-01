/-
Executable small-step semantics for the modeled x86-64 fragment, proved sound
against the exact `(x86LTS code).step` relation used by the backend refinement
theorems (`BeamcProofs.Sim.MachToIsa.X86Isa`).
-/
import BeamcProofs.Sim.MachToIsa.X86Isa

open Aeneas Aeneas.Std

namespace BeamcProofs.DiffFuzz

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Sim

/-- Canonical quiet NaN returned when `ExecX86.subSDNonfiniteSelf` fires. -/
def canonicalQNaN : BitVec 64 := 0x7FF8000000000000#64

theorem canonicalQNaN_isNaN : F64.isNaN canonicalQNaN := by
  decide

private def findX86InstAux (code : List Std.U8) (pc : Nat) :
    Nat → Nat → Option (List Std.U8 × Inst)
  | _, 0 => none
  | len, fuel + 1 =>
    if pc + len ≤ code.length then
      let bs := (code.drop pc).take len
      match decodeX86 (bs.map (·.bv)) with
      | some i => some (bs, i)
      | none => findX86InstAux code pc (len + 1) fuel
    else none

/-- Fetch the shortest valid x86-64 instruction (1..15 bytes) starting at `pc`. -/
def findX86Inst (code : List Std.U8) (pc : Nat) : Option (List Std.U8 × Inst) :=
  findX86InstAux code pc 1 15

private theorem findX86InstAux_sound (code : List Std.U8) (pc len fuel : Nat)
    {bs : List Std.U8} {i : Inst}
    (h : findX86InstAux code pc len fuel = some (bs, i)) :
    X86BytesAt code pc bs ∧ decodeX86 (bs.map (·.bv)) = some i := by
  induction fuel generalizing len with
  | zero => simp [findX86InstAux] at h
  | succ fuel ih =>
    unfold findX86InstAux at h
    split at h
    · next hle =>
      dsimp only at h
      cases hdec : decodeX86 (((code.drop pc).take len).map (·.bv)) with
      | none =>
        rw [hdec] at h
        exact ih (len + 1) h
      | some inst =>
        rw [hdec] at h
        cases h
        refine ⟨?_, hdec⟩
        refine ⟨code.take pc, code.drop (pc + len), ?_, ?_⟩
        · rw [List.append_assoc]
          have hdrop : (code.drop pc).take len ++ code.drop (pc + len) = code.drop pc := by
            rw [← List.drop_drop, List.take_append_drop]
          rw [hdrop, List.take_append_drop]
        · rw [List.length_take]
          omega
    · simp at h

theorem findX86Inst_sound {code : List Std.U8} {pc : Nat} {bs : List Std.U8} {i : Inst}
    (h : findX86Inst code pc = some (bs, i)) :
    X86BytesAt code pc bs ∧ decodeX86 (bs.map (·.bv)) = some i :=
  findX86InstAux_sound code pc 1 15 h

private def decBinEnabled (op : mach.FloatBin) (a b : BitVec 64) : Bool :=
  decide (F64.finite a) && decide (F64.finite b) &&
    match op with
    | .Div => decide (F64.decoded b ≠ 0)
    | _ => true

private theorem decBinEnabled_sound {op : mach.FloatBin} {a b : BitVec 64}
    (h : decBinEnabled op a b = true) : F64.binEnabled op a b := by
  unfold decBinEnabled at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1, h.1.2, ?_⟩
  cases op <;> simp_all

private def decSqrtEnabled (a : BitVec 64) : Bool :=
  decide (F64.finite a) && decide (0 ≤ F64.decoded a)

private theorem decSqrtEnabled_sound {a : BitVec 64}
    (h : decSqrtEnabled a = true) : F64.sqrtEnabled a := by
  unfold decSqrtEnabled at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

private def decTruncInRange (a : BitVec 64) : Bool :=
  decide (F64.finite a) &&
    decide (-(2 ^ 63 : Int) ≤ F64.trunc a) &&
    decide (F64.trunc a < (2 ^ 63 : Int))

private theorem decTruncInRange_sound {a : BitVec 64}
    (h : decTruncInRange a = true) : F64.truncInRange a := by
  unfold decTruncInRange at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private def decodeFloatBinOp : BitVec 8 → Option mach.FloatBin
  | 0x58#8 => some .Add
  | 0x5C#8 => some .Sub
  | 0x59#8 => some .Mul
  | 0x5E#8 => some .Div
  | _ => none

private theorem decodeFloatBinOp_sound {b : BitVec 8} {op : mach.FloatBin}
    (h : decodeFloatBinOp b = some op) : sdOpcode op = b := by
  unfold decodeFloatBinOp at h
  split at h <;> cases h <;> rfl

private def decodeAluDigit : BitVec 4 → Option mach.AluOp
  | 0#4 => some .Add
  | 1#4 => some .Or
  | 4#4 => some .And
  | 5#4 => some .Sub
  | 6#4 => some .Xor
  | _ => none

private theorem decodeAluDigit_sound {reg : BitVec 4} {op : mach.AluOp}
    (h : decodeAluDigit reg = some op) :
    op ≠ .Mul ∧ (aluDigit op).bv.setWidth 4 = reg := by
  unfold decodeAluDigit at h
  split at h <;> cases h <;> exact ⟨(by intro hc; cases hc), by decide⟩

private def decodeShiftDigit : BitVec 4 → Option mach.ShiftOp
  | 4#4 => some .Shl
  | 5#4 => some .Shr
  | 7#4 => some .Sar
  | _ => none

private theorem decodeShiftDigit_sound {reg : BitVec 4} {op : mach.ShiftOp}
    (h : decodeShiftDigit reg = some op) :
    (shiftDigit op).bv.setWidth 4 = reg := by
  unfold decodeShiftDigit at h
  split at h <;> cases h <;> decide

private def decodeAluRROp : List (BitVec 8) → Option mach.AluOp
  | [0x01#8] => some .Add
  | [0x29#8] => some .Sub
  | [0x21#8] => some .And
  | [0x09#8] => some .Or
  | [0x31#8] => some .Xor
  | [0x0F#8, 0xAF#8] => some .Mul
  | _ => none

private theorem decodeAluRROp_sound {ops : List (BitVec 8)} {op : mach.AluOp}
    (h : decodeAluRROp ops = some op) : aluOpcode op = ops := by
  unfold decodeAluRROp at h
  split at h <;> cases h <;> rfl

/-- Executable single-step interpreter for decoded x86-64 instructions, dispatched by prefix. -/
private def execX86Pfx66 (n : Nat) (s : X86St) (w : Bool) (op : List (BitVec 8))
    (reg : BitVec 4) (rm : Option RM) (imm : List (BitVec 8)) : Option X86St :=
  match w, op, rm, imm with
  | false, [0x0F#8, 0x2E#8], some (.reg b), [] =>
    some ({ s with flags := x86FloatFlags (F64.compareWords (s.xmm reg) (s.xmm b)) }.adv n)
  | true, [0x0F#8, 0x6E#8], some (.reg r), [] =>
    some ((s.writeXmm reg (s.r r.toNat)).adv n)
  | true, [0x0F#8, 0x7E#8], some (.reg d), [] =>
    some ((s.write d (s.xmm reg)).adv n)
  | _, _, _, _ => none

private def execX86PfxF2 (n : Nat) (s : X86St) (w : Bool) (op : List (BitVec 8))
    (reg : BitVec 4) (rm : Option RM) (imm : List (BitVec 8)) : Option X86St :=
  match w, op, rm, imm with
  | false, [0x0F#8, 0x10#8], some (.mem b off), [] =>
    some ((s.writeXmm reg (s.mem.read64 (s.addr b off))).adv n)
  | false, [0x0F#8, 0x11#8], some (.mem b off), [] =>
    some ({ s with mem := s.mem.write64 (s.addr b off) (s.xmm reg) }.adv n)
  | false, [0x0F#8, 0x51#8], some (.reg r), [] =>
    if decSqrtEnabled (s.xmm r) then
      some ((s.writeXmm reg (F64.sqrtWord (s.xmm r))).adv n)
    else none
  | false, [0x0F#8, op2], some (.reg r), [] =>
    if op2 = 0x5C#8 && s.xmm reg == s.xmm r && !decide (F64.finite (s.xmm reg)) then
      some ((s.writeXmm reg canonicalQNaN).adv n)
    else
      match decodeFloatBinOp op2 with
      | some fop =>
        if decBinEnabled fop (s.xmm reg) (s.xmm r) then
          some ((s.writeXmm reg (F64.binWord fop (s.xmm reg) (s.xmm r))).adv n)
        else none
      | none => none
  | true, [0x0F#8, 0x2A#8], some (.reg r), [] =>
    some ((s.writeXmm reg (F64.ofSigned (s.r r.toNat))).adv n)
  | true, [0x0F#8, 0x2C#8], some (.reg r), [] =>
    if decTruncInRange (s.xmm r) then
      some ((s.write reg (F64.truncWord (s.xmm r))).adv n)
    else none
  | _, _, _, _ => none

private def execX86Pfx0W0 (n : Nat) (s : X86St) (op : List (BitVec 8))
    (reg : BitVec 4) (rm : Option RM) (imm : List (BitVec 8)) : Option X86St :=
  match op with
  | [0x0F#8, op2] =>
    if op2 = 0x57#8 then
      match rm, imm with
      | some (.reg r), [] => if reg = r then some ((s.writeXmm reg 0).adv n) else none
      | _, _ => none
    else if op2 = 0x28#8 then
      match rm, imm with
      | some (.reg r), [] => some ((s.writeXmm reg (s.xmm r)).adv n)
      | _, _ => none
    else if op2 &&& 0xF0#8 = 0x80#8 then
      match reg, rm, imm with
      | 0#4, none, [a, b, c, d] =>
        let cc := op2 &&& 0x0F#8
        match x86CondHolds s.flags cc with
        | some true =>
          match x86Target s.pc n (le32val a b c d) with
          | some t => some { s with pc := t }
          | none => none
        | some false => some (s.adv n)
        | none => none
      | _, _, _ => none
    else if op2 &&& 0xF0#8 = 0x90#8 then
      match reg, rm, imm with
      | 0#4, some (.reg d), [] =>
        let cc := op2 - 0x90#8
        if d.toNat < 4 ∨ 8 ≤ d.toNat ∨ n = 4 then
          match x86CondHolds s.flags cc with
          | some r => some ((s.writeLow8 d (if r then 1 else 0)).adv n)
          | none => none
        else none
      | _, _, _ => none
    else none
  | [0xE8#8] =>
    match reg, rm, imm with
    | 0#4, none, [a, b, c, d] =>
      match x86Target s.pc n (le32val a b c d) with
      | some t => some (s.call n t)
      | none => none
    | _, _, _ => none
  | [0xC3#8] =>
    match reg, rm, imm with
    | 0#4, none, [] => if n = 1 then some s.ret else none
    | _, _, _ => none
  | [0xE9#8] =>
    match reg, rm, imm with
    | 0#4, none, [a, b, c, d] =>
      match x86Target s.pc n (le32val a b c d) with
      | some t => some { s with pc := t }
      | none => none
    | _, _, _ => none
  | _ => none

private def execX86Pfx0W1 (n : Nat) (s : X86St) (op : List (BitVec 8))
    (reg : BitVec 4) (rm : Option RM) (imm : List (BitVec 8)) : Option X86St :=
  match op with
  | [0x0F#8, 0xB6#8] =>
    match rm, imm with
    | some (.reg r), [] => some ((s.write reg (((s.r r.toNat).setWidth 8).setWidth 64)).adv n)
    | _, _ => none
  | [0x0F#8, 0xAF#8] =>
    match rm, imm with
    | some (.reg r), [] => some ((s.alu .Mul reg (s.r r.toNat)).adv n)
    | _, _ => none
  | [opcode] =>
    if opcode = 0x89#8 then
      match rm, imm with
      | some (.reg d), [] => some ((s.write d (s.r reg.toNat)).adv n)
      | some (.mem b off), [] =>
        some ({ s with mem := s.mem.write64 (s.addr b off) (s.r reg.toNat) }.adv n)
      | _, _ => none
    else if opcode = 0x8B#8 then
      match rm, imm with
      | some (.mem b off), [] => some ((s.write reg (s.mem.read64 (s.addr b off))).adv n)
      | _, _ => none
    else if opcode = 0x8D#8 then
      match rm, imm with
      | some (.mem b off), [] => some ((s.write reg (s.addr b off)).adv n)
      | _, _ => none
    else if opcode = 0x39#8 then
      match rm, imm with
      | some (.reg a), [] => some ({ s with flags := x86SubFlags (s.r a.toNat) (s.r reg.toNat) }.adv n)
      | _, _ => none
    else if opcode = 0x69#8 then
      match rm with
      | some (.reg r) =>
        match x86ImulImm imm with
        | some v => some ({ s.write reg (s.r r.toNat * v) with flags := x86AluFlags .Mul (s.r r.toNat) v }.adv n)
        | none => none
      | _ => none
    else if opcode = 0xC1#8 then
      match rm, imm with
      | some (.reg d), [amt] =>
        match decodeShiftDigit reg with
        | some sop => some ((s.shift sop d amt).adv n)
        | none => none
      | _, _ => none
    else if opcode = 0x81#8 ∨ opcode = 0x83#8 then
      match rm with
      | some (.reg d) =>
        match x86Imm opcode imm with
        | some v =>
          if reg = 7#4 then
            some ({ s with flags := x86SubFlags (s.r d.toNat) v }.adv n)
          else
            match decodeAluDigit reg with
            | some aop => some ((s.alu aop d v).adv n)
            | none => none
        | none => none
      | _ => none
    else
      match rm, imm with
      | some (.reg d), [] =>
        match decodeAluRROp [opcode] with
        | some .Mul => none
        | some aop => some ((s.alu aop d (s.r reg.toNat)).adv n)
        | none => none
      | _, _ => none
  | _ => none

def execX86Step (n : Nat) (s : X86St) (i : Inst) : Option X86St :=
  if i.pfx = 0x66#8 then execX86Pfx66 n s i.w i.op i.reg i.rm i.imm
  else if i.pfx = 0xF2#8 then execX86PfxF2 n s i.w i.op i.reg i.rm i.imm
  else if i.pfx = 0#8 then
    match movImm i with
    | some (d, v) => some ((s.write d v).adv n)
    | none =>
      if i.w then execX86Pfx0W1 n s i.op i.reg i.rm i.imm
      else execX86Pfx0W0 n s i.op i.reg i.rm i.imm
  else none

private theorem cc_of_jcc_byte (op2 : BitVec 8) (h : op2 &&& 0xF0#8 = 0x80#8) :
    (op2 &&& 0x0F#8).toNat < 16 ∧ (0x80#8 ||| (op2 &&& 0x0F#8)) = op2 := by
  constructor
  · have : (op2 &&& 0x0F#8).toNat = op2.toNat &&& 15 := by rw [BitVec.toNat_and]; rfl
    rw [this]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hj' := congrArg (·.getLsbD j) h
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and] at hj' ⊢
    interval_cases j <;> simp_all

private theorem cc_of_setcc_byte (op2 : BitVec 8) (h : op2 &&& 0xF0#8 = 0x90#8) :
    (op2 - 0x90#8).toNat < 16 ∧ 0x90#8 + (op2 - 0x90#8) = op2 := by
  constructor
  · have hlo : (op2 &&& 0x0F#8).toNat < 16 := by
      rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    have hor : op2 = 0x90#8 ||| (op2 &&& 0x0F#8) := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      have hj' := congrArg (·.getLsbD j) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and] at hj' ⊢
      interval_cases j <;> simp_all
    have hsum : op2.toNat = 144 + (op2 &&& 0x0F#8).toNat := by
      conv_lhs => rw [hor]
      rw [BitVec.toNat_or]
      show (2 ^ 4 * 9) ||| (op2 &&& 0x0F#8).toNat = 2 ^ 4 * 9 + (op2 &&& 0x0F#8).toNat
      exact (Nat.two_pow_add_eq_or_of_lt (i := 4) hlo 9).symm
    have hsub : (op2 - 0x90#8).toNat = op2.toNat - 144 := by
      rw [BitVec.toNat_sub]
      change (256 - 144 + op2.toNat) % 256 = op2.toNat - 144
      omega
    omega
  · simp

private theorem execX86Pfx66_sound {n : Nat} {s s' : X86St} {w : Bool} {op : List (BitVec 8)}
    {reg : BitVec 4} {rm : Option RM} {imm : List (BitVec 8)}
    (h : execX86Pfx66 n s w op reg rm imm = some s') :
    ExecX86 n s ⟨0x66#8, w, op, reg, rm, imm⟩ s' := by
  unfold execX86Pfx66 at h
  split at h
  · cases h; exact ExecX86.ucomisd
  · cases h; exact ExecX86.movqFG
  · cases h; exact ExecX86.movqGF
  · cases h

private theorem execX86PfxF2_sound {n : Nat} {s s' : X86St} {w : Bool} {op : List (BitVec 8)}
    {reg : BitVec 4} {rm : Option RM} {imm : List (BitVec 8)}
    (h : execX86PfxF2 n s w op reg rm imm = some s') :
    ExecX86 n s ⟨0xF2#8, w, op, reg, rm, imm⟩ s' := by
  unfold execX86PfxF2 at h
  split at h
  · cases h; exact ExecX86.loadSD
  · cases h; exact ExecX86.storeSD
  · next r =>
    split at h
    · next hen => cases h; exact ExecX86.sqrtSD (decSqrtEnabled_sound hen)
    · cases h
  · next op2 r _ =>
    split at h
    · next hsub =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not] at hsub
      obtain ⟨⟨h5c, heq⟩, hnf⟩ := hsub
      subst h5c; cases h
      exact ExecX86.subSDNonfiniteSelf heq hnf canonicalQNaN_isNaN
    · cases hf : decodeFloatBinOp op2 with
      | none => simp [hf] at h
      | some fop =>
        simp only [hf] at h
        split at h
        · next hen =>
          cases h
          rw [← decodeFloatBinOp_sound hf]
          exact ExecX86.floatSD (decBinEnabled_sound hen)
        · cases h
  · cases h; exact ExecX86.cvtsi2sd
  · next r =>
    split at h
    · next htr => cases h; exact ExecX86.cvttsd2si (decTruncInRange_sound htr)
    · cases h
  · cases h

private theorem execX86Pfx0W0_sound {n : Nat} {s s' : X86St} {op : List (BitVec 8)}
    {reg : BitVec 4} {rm : Option RM} {imm : List (BitVec 8)}
    (h : execX86Pfx0W0 n s op reg rm imm = some s') :
    ExecX86 n s ⟨0#8, false, op, reg, rm, imm⟩ s' := by
  unfold execX86Pfx0W0 at h
  split at h
  · next op2 =>
    split at h
    · next h57 =>
      subst h57
      split at h
      · next r =>
        split at h
        · next heq => subst heq; cases h; exact ExecX86.xorpsSelf
        · cases h
      · cases h
    · split at h
      · next h28 =>
        subst h28
        split at h
        · cases h; exact ExecX86.movaps
        · cases h
      · split at h
        · next hop2 =>
          split at h
          · next a b c d =>
            obtain ⟨hcc, hre⟩ := cc_of_jcc_byte op2 hop2
            cases hc : x86CondHolds s.flags (op2 &&& 0x0F#8) with
            | none => simp [hc] at h
            | some bval =>
              cases bval
              · simp only [hc] at h; cases h
                rw [← hre]
                exact ExecX86.jccNot hcc hc
              · simp only [hc] at h
                cases ht : x86Target s.pc n (le32val a b c d) with
                | none => simp [ht] at h
                | some t =>
                  simp only [ht] at h; cases h
                  rw [← hre]
                  exact ExecX86.jccTaken hcc hc ht
          · cases h
        · split at h
          · next hop2 =>
            split at h
            · next d =>
              obtain ⟨hcc, hre⟩ := cc_of_setcc_byte op2 hop2
              split at h
              · next hreg =>
                cases hc : x86CondHolds s.flags (op2 - 0x90#8) with
                | none => simp [hc] at h
                | some r =>
                  simp only [hc] at h; cases h
                  rw [← hre]
                  exact ExecX86.setCC hcc hreg hc
              · cases h
            · cases h
          · cases h
  · split at h
    · next a b c d =>
      cases ht : x86Target s.pc n (le32val a b c d) with
      | none => simp [ht] at h
      | some t => simp only [ht] at h; cases h; exact ExecX86.call ht
    · cases h
  · split at h
    · split at h
      · next hn => subst hn; cases h; exact ExecX86.ret
      · cases h
    · cases h
  · split at h
    · next a b c d =>
      cases ht : x86Target s.pc n (le32val a b c d) with
      | none => simp [ht] at h
      | some t => simp only [ht] at h; cases h; exact ExecX86.jmp ht
    · cases h
  · cases h

private theorem execX86Pfx0W1_sound {n : Nat} {s s' : X86St} {op : List (BitVec 8)}
    {reg : BitVec 4} {rm : Option RM} {imm : List (BitVec 8)}
    (h : execX86Pfx0W1 n s op reg rm imm = some s') :
    ExecX86 n s ⟨0#8, true, op, reg, rm, imm⟩ s' := by
  unfold execX86Pfx0W1 at h
  split at h
  · split at h
    · cases h; exact ExecX86.movzx8
    · cases h
  · split at h
    · next r =>
      cases h
      simpa [x86RegAlu, aluOpcode] using (@ExecX86.aluRR n s .Mul reg r)
    · cases h
  · next opcode =>
    split at h
    · next h89 =>
      subst h89
      split at h
      · cases h; exact ExecX86.movRR
      · cases h; exact ExecX86.store64
      · cases h
    · split at h
      · next h8b =>
        subst h8b
        split at h
        · cases h; exact ExecX86.load64
        · cases h
      · split at h
        · next h8d =>
          subst h8d
          split at h
          · cases h; exact ExecX86.lea64
          · cases h
        · split at h
          · next h39 =>
            subst h39
            split at h
            · cases h; exact ExecX86.cmpRR
            · cases h
          · split at h
            · next h69 =>
              subst h69
              split at h
              · next r =>
                cases himm : x86ImulImm imm with
                | none => simp [himm] at h
                | some v => simp only [himm] at h; cases h; exact ExecX86.imulRI himm
              · cases h
            · split at h
              · next hc1 =>
                subst hc1
                split at h
                · next d amt =>
                  cases hs : decodeShiftDigit reg with
                  | none => simp [hs] at h
                  | some sop =>
                    simp only [hs] at h; cases h
                    rw [← decodeShiftDigit_sound hs]
                    exact ExecX86.shift
                · cases h
              · split at h
                · split at h
                  · next d =>
                    cases himm : x86Imm opcode imm with
                    | none => simp [himm] at h
                    | some v =>
                      simp only [himm] at h
                      split at h
                      · next hr7 => subst hr7; cases h; exact ExecX86.cmpRI himm
                      · cases hd : decodeAluDigit reg with
                        | none => simp [hd] at h
                        | some aop =>
                          simp only [hd] at h; cases h
                          obtain ⟨hne, hdig⟩ := decodeAluDigit_sound hd
                          rw [← hdig]
                          exact ExecX86.aluRI hne himm
                  · cases h
                · split at h
                  · next d =>
                    cases ha : decodeAluRROp [opcode] with
                    | none => simp [ha] at h
                    | some aop =>
                      have hcode := decodeAluRROp_sound ha
                      cases aop <;> simp only [ha] at h <;> cases h
                      · simpa [x86RegAlu, aluOpcode, ← hcode] using (@ExecX86.aluRR n s .Add d reg)
                      · simpa [x86RegAlu, aluOpcode, ← hcode] using (@ExecX86.aluRR n s .Sub d reg)
                      · simpa [x86RegAlu, aluOpcode, ← hcode] using (@ExecX86.aluRR n s .And d reg)
                      · simpa [x86RegAlu, aluOpcode, ← hcode] using (@ExecX86.aluRR n s .Or d reg)
                      · simpa [x86RegAlu, aluOpcode, ← hcode] using (@ExecX86.aluRR n s .Xor d reg)
                  · cases h
  · cases h

/-- Soundness of `execX86Step`: every accepted transition satisfies `ExecX86`. -/
theorem execX86Step_sound {n : Nat} {s s' : X86St} {i : Inst}
    (h : execX86Step n s i = some s') : ExecX86 n s i s' := by
  rcases i with ⟨pfx, w, op, reg, rm, imm⟩
  unfold execX86Step at h
  dsimp only at h
  split at h
  · next hp => subst hp; exact execX86Pfx66_sound h
  · split at h
    · next hp => subst hp; exact execX86PfxF2_sound h
    · split at h
      · next hp =>
        subst hp
        cases hmov : movImm ⟨0#8, w, op, reg, rm, imm⟩ with
        | some dv =>
          rcases dv with ⟨d, v⟩
          simp only [hmov] at h; cases h
          exact ExecX86.movRI rfl hmov
        | none =>
          simp only [hmov] at h
          cases w
          · simp only [Bool.false_eq_true, ite_false] at h
            exact execX86Pfx0W0_sound h
          · simp only [ite_true] at h
            exact execX86Pfx0W1_sound h
      · cases h

/-- Single step of the executable x86-64 semantics over a code buffer. -/
def x86StepExec (code : List Std.U8) (s : X86St) : Option X86St := do
  let (bs, i) ← findX86Inst code s.pc
  execX86Step bs.length s i

/-- **Soundness theorem**: every step of `x86StepExec` is a valid transition of `(x86LTS code).step`. -/
theorem x86StepExec_sound {code : List Std.U8} {s s' : X86St}
    (h : x86StepExec code s = some s') : (x86LTS code).step s none s' := by
  unfold x86StepExec at h
  cases hf : findX86Inst code s.pc with
  | none => simp [hf] at h
  | some p =>
    rcases p with ⟨bs, i⟩
    simp only [hf] at h
    obtain ⟨hat, hdec⟩ := findX86Inst_sound hf
    exact ⟨rfl, bs, i, hat, hdec, execX86Step_sound h⟩

/-- Multi-step execution until `s.pc = code.length` (snippet exit) or fuel exhaustion / stuck. -/
def x86RunExec (code : List Std.U8) : Nat → X86St → Option X86St
  | 0, s => if s.pc = code.length then some s else none
  | fuel + 1, s =>
    if s.pc = code.length then some s
    else
      match x86StepExec code s with
      | some s' => x86RunExec code fuel s'
      | none => none

/-- Reflexive-transitive closure of quiet `(x86LTS code).step` transitions. -/
inductive X86Star (code : List Std.U8) : X86St → X86St → Prop where
  | refl (s : X86St) : X86Star code s s
  | step {s s' s'' : X86St} : (x86LTS code).step s none s' → X86Star code s' s'' →
      X86Star code s s''

/-- **Multi-step soundness**: every completed `x86RunExec` run is a valid `(x86LTS code)` execution
ending at `s'.pc = code.length`. -/
theorem x86RunExec_sound {code : List Std.U8} {fuel : Nat} {s s' : X86St}
    (h : x86RunExec code fuel s = some s') :
    X86Star code s s' ∧ s'.pc = code.length := by
  induction fuel generalizing s with
  | zero =>
    unfold x86RunExec at h
    split at h
    · next heq => cases h; exact ⟨X86Star.refl _, heq⟩
    · cases h
  | succ fuel ih =>
    unfold x86RunExec at h
    split at h
    · next heq => cases h; exact ⟨X86Star.refl _, heq⟩
    · cases hstep : x86StepExec code s with
      | none => simp [hstep] at h
      | some mid =>
        rw [hstep] at h
        obtain ⟨hstar, hend⟩ := ih h
        exact ⟨X86Star.step (x86StepExec_sound hstep) hstar, hend⟩

end BeamcProofs.DiffFuzz
