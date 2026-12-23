/- Reduction accounting for the decoded x86-64 counter debit and JLE. -/
import BeamcProofs.Sim.MachToIsa.X86Block
import BeamcProofs.Sim.MachToIsa.RedsBackend

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs.X86 BeamcProofs.Spec.Mach

/-- Destination operands of the instructions that can write a general-purpose register. -/
inductive X86Writes : Inst → BitVec 4 → Prop where
  | movqGF {d s} : X86Writes ⟨0x66, true, [0x0F, 0x7E], s, some (.reg d), []⟩ d
  | cvttsd2si {d s} : X86Writes ⟨0xF2, true, [0x0F, 0x2C], d, some (.reg s), []⟩ d
  | movRR {d s} : X86Writes ⟨0, true, [0x89], s, some (.reg d), []⟩ d
  | movRI {i d v} : movImm i = some (d, v) → X86Writes i d
  | aluRR {op d s} : X86Writes (x86RegAlu op d s) d
  | aluRI {op d opcode bytes} :
      X86Writes ⟨0, true, [opcode], (aluDigit op).bv.setWidth 4, some (.reg d), bytes⟩ d
  | imulRI {d s bytes} : X86Writes ⟨0, true, [0x69], d, some (.reg s), bytes⟩ d

  | setCC {cc d} : X86Writes ⟨0, false, [0x0F, 0x90#8 + cc], 0, some (.reg d), []⟩ d
  | movzx8 {d r} : X86Writes ⟨0, true, [0x0F, 0xB6], d, some (.reg r), []⟩ d
  | load64 {d b off} : X86Writes ⟨0, true, [0x8B], d, some (.mem b off), []⟩ d
  | lea64 {d b off} : X86Writes ⟨0, true, [0x8D], d, some (.mem b off), []⟩ d
  | shift {op d amt} :
      X86Writes ⟨0, true, [0xC1], (shiftDigit op).bv.setWidth 4, some (.reg d), [amt]⟩ d
  | ror {d amt} : X86Writes ⟨0, true, [0xC1], 1, some (.reg d), [amt]⟩ d
  | bswap {w d} : X86Writes ⟨0, w, [0x0F, 0xC8], d, none, []⟩ d
  | pop {d} : X86Writes ⟨0, false, [0x58], d, none, []⟩ d
  | leaRip {d disp} : X86Writes ⟨0, true, [0x8D], d, some (.rip disp), []⟩ d
  | loadIdx64 {d b i off} : X86Writes ⟨0, true, [0x8B], d, some (.memIdx b i off), []⟩ d
  | loadIdx32 {d b i off} : X86Writes ⟨0, false, [0x8B], d, some (.memIdx b i off), []⟩ d
  | movzxIdx8 {d b i off} : X86Writes ⟨0, false, [0x0F, 0xB6], d, some (.memIdx b i off), []⟩ d
  | movzxIdx16 {d b i off} : X86Writes ⟨0, false, [0x0F, 0xB7], d, some (.memIdx b i off), []⟩ d
  | movsxdIdx4 {d b i off} : X86Writes ⟨0, true, [0x63], d, some (.memIdx4 b i off), []⟩ d

private theorem write_keep_reds (s : X86St) (d : BitVec 4) (v : BitVec 64) (hd : d ≠ 14) :
    (s.write d v).r 14 = s.r 14 := by
  have hn : 14 ≠ d.toNat := fun h => hd (BitVec.eq_of_toNat_eq h.symm)
  simp [X86St.write, Function.update, hn]

private theorem exec_keep_reds {n s i s'} (he : ExecX86 n s i s') (hi : ¬ X86Writes i 14) :
    s'.r 14 = s.r 14 := by
  cases he with
  | movRR =>
    apply write_keep_reds
    rintro rfl
    exact hi .movRR
  | movRI _ himm =>
    apply write_keep_reds
    rintro rfl
    exact hi (.movRI himm)
  | aluRR =>
    apply write_keep_reds
    rintro rfl
    exact hi .aluRR
  | aluRI =>
    apply write_keep_reds
    rintro rfl
    exact hi .aluRI
  | imulRI =>
    apply write_keep_reds
    rintro rfl
    exact hi .imulRI
  | setCC =>
    apply write_keep_reds
    rintro rfl
    exact hi .setCC
  | movzx8 =>
    apply write_keep_reds
    rintro rfl
    exact hi .movzx8
  | load64 =>
    apply write_keep_reds
    rintro rfl
    exact hi .load64
  | lea64 =>
    apply write_keep_reds
    rintro rfl
    exact hi .lea64
  | shift =>
    simp only [X86St.shift, X86St.adv]
    split
    · rfl
    · apply write_keep_reds
      rintro rfl
      exact hi .shift
  | ror =>
    simp only [X86St.ror, X86St.adv]
    split
    · rfl
    · apply write_keep_reds
      rintro rfl
      exact hi .ror
  | bswap =>
    apply write_keep_reds
    rintro rfl
    exact hi .bswap
  | pop =>
    simp only [X86St.pop, X86St.adv]
    rw [write_keep_reds _ _ _ (by rintro rfl; exact hi .pop)]
    simp [X86St.write, Function.update]
  | leaRip =>
    apply write_keep_reds
    rintro rfl
    exact hi .leaRip
  | loadIdx64 =>
    apply write_keep_reds
    rintro rfl
    exact hi .loadIdx64
  | loadIdx32 =>
    apply write_keep_reds
    rintro rfl
    exact hi .loadIdx32
  | movzxIdx8 =>
    apply write_keep_reds
    rintro rfl
    exact hi .movzxIdx8
  | movzxIdx16 =>
    apply write_keep_reds
    rintro rfl
    exact hi .movzxIdx16
  | movsxdIdx4 =>
    apply write_keep_reds
    rintro rfl
    exact hi .movsxdIdx4
  | push => simp [X86St.push, X86St.adv, X86St.write, Function.update]
  | cqo => simp [X86St.adv, X86St.write, Function.update]
  | idiv => simp [X86St.adv, X86St.write, Function.update]
  | movqGF =>
    apply write_keep_reds
    rintro rfl
    exact hi .movqGF
  | cvttsd2si =>
    apply write_keep_reds
    rintro rfl
    exact hi .cvttsd2si
  | movaps | movqFG | loadSD | xorpsSelf | cvtsi2sd | floatSD | sqrtSD | subSDNonfiniteSelf
  | pcmpeqd | psllq | xorpd =>
    simp only [X86St.adv, X86St.writeXmm]
    rw [Function.update_of_ne (by omega : 14 ≠ 32 + _)]
  | call => simp [X86St.call, X86St.write, Function.update]
  | callReg => simp [X86St.call, X86St.write, Function.update]
  | ret => simp [X86St.ret, X86St.write, Function.update]
  | _ => rfl

def X86Ordinary (code : List Std.U8) (s s' : X86St) : Prop :=
  ∃ bs i, X86BytesAt code s.pc bs ∧ decodeX86 (bs.map (·.bv)) = some i ∧
    ¬ X86Writes i 14 ∧ ExecX86 bs.length s i s'

private def x86Debit (s : X86St) (c n : Nat) : X86St :=
  (s.alu .Sub 14 (BitVec.ofNat 64 c)).adv n

/-- A reduction check whose branch is the `rel32` form `JLE rel32` (`0F 8E cd`, `emit_op`). -/
def X86Reduction32 (code : List Std.U8) (s : X86St) (c : Nat) (taken : Bool) (s' : X86St) :
    Prop :=
  ∃ (first second : List Std.U8) (opcode : BitVec 8) (imm : List (BitVec 8))
      (d0 d1 d2 d3 : BitVec 8),
    c < 2 ^ 31 ∧ x86Imm opcode imm = some (BitVec.ofNat 64 c) ∧
    X86BytesAt code s.pc first ∧ decodeX86 (first.map (·.bv)) =
      some ⟨0, true, [opcode], 5, some (.reg 14), imm⟩ ∧
    X86BytesAt code (s.pc + first.length) second ∧ decodeX86 (second.map (·.bv)) =
      some ⟨0, false, [0x0F, 0x8E], 0, none, [d0, d1, d2, d3]⟩ ∧
    x86CondHolds (x86Debit s c first.length).flags 14 = some taken ∧
    ExecX86 second.length (x86Debit s c first.length)
      ⟨0, false, [0x0F, 0x8E], 0, none, [d0, d1, d2, d3]⟩ s'

/-- A reduction check whose branch is the `rel8` form `JLE rel8` (`7E cb`), the form `x86_relax`
shrinks it to when the slow path is within reach (as in the certified F0 image). -/
def X86Reduction8 (code : List Std.U8) (s : X86St) (c : Nat) (taken : Bool) (s' : X86St) :
    Prop :=
  ∃ (first second : List Std.U8) (opcode : BitVec 8) (imm : List (BitVec 8)) (d0 : BitVec 8),
    c < 2 ^ 31 ∧ x86Imm opcode imm = some (BitVec.ofNat 64 c) ∧
    X86BytesAt code s.pc first ∧ decodeX86 (first.map (·.bv)) =
      some ⟨0, true, [opcode], 5, some (.reg 14), imm⟩ ∧
    X86BytesAt code (s.pc + first.length) second ∧ decodeX86 (second.map (·.bv)) =
      some ⟨0, false, [0x70 ||| 14], 0, none, [d0]⟩ ∧
    x86CondHolds (x86Debit s c first.length).flags 14 = some taken ∧
    ExecX86 second.length (x86Debit s c first.length) ⟨0, false, [0x70 ||| 14], 0, none, [d0]⟩ s'

/-- **What counts as a reduction event on x86-64** (the native model's `check`): the decoded
counter debit `sub r14, c` followed by `jle` to the slow path, in either branch form the encoder
emits (`rel32`, or `rel8` after `x86_relax`). -/
def X86Reduction (code : List Std.U8) (s : X86St) (c : Nat) (taken : Bool) (s' : X86St) : Prop :=
  X86Reduction32 code s c taken s' ∨ X86Reduction8 code s c taken s'

/-- The `rel8` branch target: the next instruction's address plus the sign-extended byte. -/
theorem x86Target_rel8 (pc n : Nat) (d : BitVec 8) :
    x86Target pc n (d.signExtend 32) =
      if 0 ≤ (pc : Int) + n + d.toInt then some ((pc : Int) + n + d.toInt).toNat else none := by
  unfold x86Target
  rw [BitVec.toInt_signExtend_of_le (by decide)]

theorem x86_reduction_steps {code s c taken s'} (h : X86Reduction code s c taken s') :
    ∃ mid, (x86LTS code).step s none mid ∧ (x86LTS code).step mid none s' := by
  rcases h with ⟨first, second, opc, imm, d0, d1, d2, d3, _, hval, hf, hd, hf', hd', _, he⟩ |
    ⟨first, second, opc, imm, d0, _, hval, hf, hd, hf', hd', _, he⟩
  · exact ⟨x86Debit s c first.length,
      x86_step hf hd (ExecX86.aluRI (by (intro h; cases h) : mach.AluOp.Sub ≠ .Mul) hval),
      x86_step hf' hd' he⟩
  · exact ⟨x86Debit s c first.length,
      x86_step hf hd (ExecX86.aluRI (by (intro h; cases h) : mach.AluOp.Sub ≠ .Mul) hval),
      x86_step hf' hd' he⟩

/-- Where the check's `jle rel32` goes: the next instruction or the branch target. -/
private theorem jle32_pc {n s s' d0 d1 d2 d3}
    (he : ExecX86 n s ⟨0, false, [0x0F, 0x8E], 0, none, [d0, d1, d2, d3]⟩ s') :
    s'.pc = s.pc + n ∨ x86Target s.pc n (le32val d0 d1 d2 d3) = some s'.pc := by
  generalize hi : (⟨0, false, [0x0F, 0x8E], 0, none, [d0, d1, d2, d3]⟩ : Inst) = i at he
  cases he with
  | jccTaken _ _ ht =>
    injection hi with _ _ _ _ _ himm
    simp only [List.cons.injEq] at himm
    obtain ⟨rfl, rfl, rfl, rfl, -⟩ := himm
    exact Or.inr ht
  | jccNot => exact Or.inl rfl
  | _ => first | exact Or.inl rfl | simp at hi

/-- Where the check's `jle rel8` goes: the next instruction or the branch target. -/
private theorem jle8_pc {n s s' d0}
    (he : ExecX86 n s ⟨0, false, [0x70 ||| 14], 0, none, [d0]⟩ s') :
    s'.pc = s.pc + n ∨ x86Target s.pc n (d0.signExtend 32) = some s'.pc := by
  generalize hi : (⟨0, false, [0x70 ||| 14], 0, none, [d0]⟩ : Inst) = i at he
  cases he with
  | jcc8Taken _ _ ht =>
    injection hi with _ _ _ _ _ himm
    simp only [List.cons.injEq] at himm
    obtain ⟨rfl, -⟩ := himm
    exact Or.inr ht
  | jcc8Not => exact Or.inl rfl
  | _ => first | exact Or.inl rfl | simp at hi

/-- **The shape of a reduction check**: the debit is one decoded instruction at `s.pc` that ends
at `mid.pc`, the branch one at `mid.pc`, and the check ends at the next instruction or at the
branch's target. -/
theorem x86_reduction_pcs {code s c taken s'} (h : X86Reduction code s c taken s') :
    ∃ mid first second, X86BytesAt code s.pc first ∧
      (∃ i, decodeX86 (first.map (·.bv)) = some i) ∧ mid.pc = s.pc + first.length ∧
      X86BytesAt code mid.pc second ∧ (∃ i, decodeX86 (second.map (·.bv)) = some i) ∧
      (x86LTS code).step s none mid ∧ (x86LTS code).step mid none s' ∧
      (s'.pc = mid.pc + second.length ∨
        (∃ d0 d1 d2 d3, decodeX86 (second.map (·.bv)) =
            some ⟨0, false, [0x0F, 0x8E], 0, none, [d0, d1, d2, d3]⟩ ∧
          x86Target mid.pc second.length (le32val d0 d1 d2 d3) = some s'.pc) ∨
        (∃ d0, decodeX86 (second.map (·.bv)) = some ⟨0, false, [0x70 ||| 14], 0, none, [d0]⟩ ∧
          x86Target mid.pc second.length (d0.signExtend 32) = some s'.pc)) := by
  rcases h with ⟨first, second, opc, imm, d0, d1, d2, d3, _, hval, hf, hd, hf', hd', _, he⟩ |
    ⟨first, second, opc, imm, d0, _, hval, hf, hd, hf', hd', _, he⟩
  · refine ⟨x86Debit s c first.length, first, second, hf, ⟨_, hd⟩, rfl, hf', ⟨_, hd'⟩,
      x86_step hf hd (ExecX86.aluRI (by (intro h; cases h) : mach.AluOp.Sub ≠ .Mul) hval),
      x86_step hf' hd' he, ?_⟩
    rcases jle32_pc he with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨d0, d1, d2, d3, hd', h⟩)
  · refine ⟨x86Debit s c first.length, first, second, hf, ⟨_, hd⟩, rfl, hf', ⟨_, hd'⟩,
      x86_step hf hd (ExecX86.aluRI (by (intro h; cases h) : mach.AluOp.Sub ≠ .Mul) hval),
      x86_step hf' hd' he, ?_⟩
    rcases jle8_pc he with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨d0, hd', h⟩)

private theorem branch_keep_reds {n s s' d0 d1 d2 d3}
    (he : ExecX86 n s ⟨0, false, [0x0F, 0x8E], 0, none, [d0, d1, d2, d3]⟩ s') :
    s'.r 14 = s.r 14 := by
  apply exec_keep_reds he
  intro h
  generalize hi : (⟨0, false, [0x0F, 0x8E], 0, none, [d0, d1, d2, d3]⟩ : Inst) = i at h
  cases h with
  | movRI hm => rw [← hi] at hm; simp [movImm] at hm
  | @aluRR op r => cases op <;> cases (congrArg Inst.w hi)
  | setCC => cases (congrArg Inst.rm hi)
  | bswap => cases (congrArg Inst.imm hi)
  | pop => cases (congrArg Inst.imm hi)
  | loadIdx32 | movzxIdx8 | movzxIdx16 => cases (congrArg Inst.imm hi)
  | _ => cases (congrArg Inst.w hi)

private theorem branch8_keep_reds {n s s' d0}
    (he : ExecX86 n s ⟨0, false, [0x70 ||| 14], 0, none, [d0]⟩ s') :
    s'.r 14 = s.r 14 := by
  apply exec_keep_reds he
  intro h
  generalize hi : (⟨0, false, [0x70 ||| 14], 0, none, [d0]⟩ : Inst) = i at h
  cases h with
  | movRI hm => rw [← hi] at hm; simp [movImm] at hm
  | @aluRR op r => cases op <;> cases (congrArg Inst.w hi)
  | setCC => cases (congrArg Inst.rm hi)
  | bswap => cases (congrArg Inst.imm hi)
  | pop => cases (congrArg Inst.imm hi)
  | loadIdx32 | movzxIdx8 | movzxIdx16 => cases (congrArg Inst.imm hi)
  | _ => cases (congrArg Inst.w hi)

private theorem debit_reds {s s' : X86St} {c n : Nat} (hsmall : c < 2 ^ 31)
    (hn : x86CondHolds (x86Debit s c n).flags 14 = some false)
    (keep : s'.r 14 = (x86Debit s c n).r 14) : redsNat (s'.r 14) + c = redsNat (s.r 14) := by
  let a := s.r 14
  let b := BitVec.ofNat 64 c
  have hb : b.toInt = c := by
    rw [BitVec.toInt_ofNat']
    apply Int.bmod_eq_of_le <;> norm_num at *; omega
  have hcmp := x86_cond_sub .Le a b (a.sle b) rfl
  change x86CondHolds (x86SubFlags a b) 14 = some false at hn
  change x86CondHolds (x86SubFlags a b) 14 = some (decide (a.toInt ≤ b.toInt)) at hcmp
  rw [hn] at hcmp
  have hlt := lt_of_not_ge (of_decide_eq_false (Option.some.inj hcmp).symm)
  rw [keep]
  change redsNat (Function.update s.r 14 (a - b) 14) + c = redsNat a
  simpa only [Function.update_self] using reds_sub a b c hb hlt

private theorem x86_check_debits (code : List Std.U8) (s : X86St) (c : Nat) (s' : X86St)
    (h : X86Reduction code s c false s') : redsNat (s'.r 14) + c = redsNat (s.r 14) := by
  rcases h with ⟨first, second, opc, imm, d0, d1, d2, d3, hsmall, _, _, _, _, _, hn, hex⟩ |
    ⟨first, second, opc, imm, d0, hsmall, _, _, _, _, _, hn, hex⟩
  · exact debit_reds hsmall hn (branch_keep_reds hex)
  · exact debit_reds hsmall hn (branch8_keep_reds hex)

/-- **A decoded `sub r14, c; jle rel8` is a reduction check from every state at its address**,
whichever way the branch goes (the slow-path target in range). The form of a reduction site in the
certified image; `Top/F0/RedsSitesWitness.lean` instantiates it on every F0 site. -/
theorem x86Reduction8_of {code : List Std.U8} {s : X86St} {c : Nat} {first second : List Std.U8}
    {opcode : BitVec 8} {imm : List (BitVec 8)} {d0 : BitVec 8} (hsmall : c < 2 ^ 31)
    (hval : x86Imm opcode imm = some (BitVec.ofNat 64 c))
    (hf : X86BytesAt code s.pc first)
    (hd : decodeX86 (first.map (·.bv)) = some ⟨0, true, [opcode], 5, some (.reg 14), imm⟩)
    (hf' : X86BytesAt code (s.pc + first.length) second)
    (hd' : decodeX86 (second.map (·.bv)) = some ⟨0, false, [0x70 ||| 14], 0, none, [d0]⟩)
    (target : ∃ t, x86Target (s.pc + first.length) second.length (d0.signExtend 32) = some t) :
    ∃ taken t, X86Reduction code s c taken t := by
  have hcond := x86_cond_sub .Le (s.r 14) (BitVec.ofNat 64 c) ((s.r 14).sle (BitVec.ofNat 64 c)) rfl
  change x86CondHolds (x86Debit s c first.length).flags 14 = some _ at hcond
  cases taken : (s.r 14).sle (BitVec.ofNat 64 c) with
  | false =>
    rw [taken] at hcond
    exact ⟨false, _, Or.inr ⟨first, second, opcode, imm, d0, hsmall, hval, hf, hd, hf', hd', hcond,
      ExecX86.jcc8Not (cc := 14) (by decide) hcond⟩⟩
  | true =>
    rw [taken] at hcond
    obtain ⟨t, ht⟩ := target
    exact ⟨true, _, Or.inr ⟨first, second, opcode, imm, d0, hsmall, hval, hf, hd, hf', hd', hcond,
      ExecX86.jcc8Taken (cc := 14) (by decide) hcond ht⟩⟩

def x86RedsBackend (code : List Std.U8) : RedsBackend X86St where
  pc := X86St.pc
  counter s := s.r 14
  ordinary := X86Ordinary code
  check := X86Reduction code
  ordinary_preserves := by rintro _ _ ⟨_, _, _, _, hi, he⟩; exact exec_keep_reds he hi
  check_debits := x86_check_debits code

theorem x86_reds_contract (code : List Std.U8) (costs : Nat → Option Nat)
    (hc : ∀ p c, costs p = some c → 1 ≤ c) :
    RedsContractCost ((x86RedsBackend code).machine costs) (fun p => (costs p).getD 0) :=
  (x86RedsBackend code).contract costs hc

end BeamcProofs.Sim
