/- Register and local-branch semantics for the x86-64 integer fragment. -/
import BeamcProofs.EncodeX86.MovImm
import BeamcProofs.EncodeX86.Shift
import BeamcProofs.EncodeX86.Emitter
import BeamcProofs.Sim.MachToIsa
import BeamcProofs.Sim.MachToIsa.FloatCompare

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach

/-- The integer flags read by the modeled branches. CF records a borrow after subtraction.
Flags left undefined by an instruction (such as `OF` after multi-bit shifts, `SF`/`ZF` after
`imul`, `PF` outside `UCOMISD`, and all six after `IDIV`) are represented as `none`; a
condition that reads one has no truth value (`x86CondHolds = none`), so the model takes no step
there. This keeps `ExecX86` deterministic; the native progress obligation (`BackendSim.progress`)
is what rules out generated code reading an undefined flag. -/
structure X86Flags where
  sf : Option Bool
  zf : Option Bool
  cf : Option Bool
  overflow : Option Bool
  parity : Option Bool
  deriving DecidableEq

def x86SubFlags (a b : BitVec 64) : X86Flags :=
  let f := subFlags a b
  ⟨some f.n, some f.z, some !f.c, some f.v, none⟩

def x86AluFlags (op : mach.AluOp) (a b : BitVec 64) : X86Flags :=
  let r := aluVal op a b
  match op with
  | .Add => let f := addFlags a b; ⟨some f.n, some f.z, some f.c, some f.v, none⟩
  | .Sub => x86SubFlags a b
  | .Mul => let ov := mulOverflow64 a b; ⟨none, none, some ov, some ov, none⟩
  | _ => ⟨some r.msb, some (decide (r = 0)), some false, some false, none⟩

/-- UCOMISD writes ZF/PF/CF and clears OF/SF. -/
def x86FloatFlags : F64.Comparison → X86Flags
  | .less => ⟨some false, some false, some true, some false, some false⟩
  | .equal => ⟨some false, some true, some false, some false, some false⟩
  | .greater => ⟨some false, some false, some false, some false, some false⟩
  | .unordered => ⟨some false, some true, some true, some false, some true⟩

/-- Evaluate an x86-64 condition code; returns `none` whenever a required flag is undefined. -/
def x86CondHolds (f : X86Flags) (cc : BitVec 8) : Option Bool :=
  match cc.toNat with
  | 0 => f.overflow
  | 1 => f.overflow.map (! ·)
  | 2 => f.cf
  | 3 => f.cf.map (! ·)
  | 4 => f.zf
  | 5 => f.zf.map (! ·)
  | 6 => do let cf ← f.cf; let zf ← f.zf; some (cf || zf)
  | 7 => do let cf ← f.cf; let zf ← f.zf; some (!cf && !zf)
  | 10 => f.parity
  | 11 => f.parity.map (! ·)
  | 12 => do let sf ← f.sf; let ov ← f.overflow; some (!(sf == ov))
  | 13 => do let sf ← f.sf; let ov ← f.overflow; some (sf == ov)
  | 14 => do let zf ← f.zf; let sf ← f.sf; let ov ← f.overflow; some (zf || !(sf == ov))
  | 15 => do let zf ← f.zf; let sf ← f.sf; let ov ← f.overflow; some (!zf && sf == ov)
  | _ => none

theorem x86_cond_sub (c : mach.Cond) (a b : BitVec 64) (r : Bool)
    (h : cmpCond c a b = some r) : x86CondHolds (x86SubFlags a b) (condX86 c) = some r := by
  have hc := condHolds_sub c a b r h
  cases c <;> simp only [cmpCond, reduceCtorEq] at h <;>
    simpa [x86CondHolds, condX86, x86SubFlags, condHolds, a64Cond, Bool.and_comm,
      Bool.or_comm] using congrArg some hc

/-- Architectural registers use Mach numbering: GPRs 0–15, XMM low lanes 32–47. -/
structure X86St where
  pc : Nat
  r : Nat → BitVec 64
  flags : X86Flags
  mem : Memory := fun _ => 0

def X86St.adv (s : X86St) (n : Nat) : X86St := { s with pc := s.pc + n }

def X86St.write (s : X86St) (r : BitVec 4) (v : BitVec 64) : X86St :=
  { s with r := Function.update s.r r.toNat v }

def X86St.xmm (s : X86St) (r : BitVec 4) : BitVec 64 := s.r (32 + r.toNat)

def X86St.writeXmm (s : X86St) (r : BitVec 4) (v : BitVec 64) : X86St :=
  { s with r := Function.update s.r (32 + r.toNat) v }

/-- `[base + index + disp]`. -/
def X86St.addrIdx (s : X86St) (base index : BitVec 4) (disp : BitVec 32) : BitVec 64 :=
  s.r base.toNat + s.r index.toNat + disp.signExtend 64

/-- `[base + 4*index + disp]`, the scaled index computed modulo `2^64` (SDM vol. 1, §3.7.5). -/
def X86St.addrIdx4 (s : X86St) (base index : BitVec 4) (disp : BitVec 32) : BitVec 64 :=
  s.r base.toNat + 4#64 * s.r index.toNat + disp.signExtend 64

/-- Low lane of `PCMPEQD`: each doubleword all ones when equal, zero otherwise. -/
def pcmpeqdLow (a b : BitVec 64) : BitVec 64 :=
  (if a.extractLsb' 32 32 = b.extractLsb' 32 32 then BitVec.allOnes 32 else 0) ++
    (if a.extractLsb' 0 32 = b.extractLsb' 0 32 then BitVec.allOnes 32 else 0)

def X86St.writeLow8 (s : X86St) (d : BitVec 4) (v : BitVec 8) : X86St :=
  s.write d ((s.r d.toNat &&& ~~~(255#64)) ||| v.setWidth 64)

def X86St.addr (s : X86St) (base : BitVec 4) (off : BitVec 32) : BitVec 64 :=
  s.r base.toNat + off.signExtend 64

/-- Near calls push the following RIP on the hardware stack. -/
def X86St.call (s : X86St) (size target : Nat) : X86St :=
  let rsp := s.r 4 - 8
  { s.write 4 rsp with pc := target, mem := s.mem.write64 rsp (BitVec.ofNat 64 (s.pc + size)) }

/-- `PUSH r64`: `RSP -= 8`, then the operand value read before the decrement is stored at the
new `RSP`. -/
def X86St.push (s : X86St) (v : BitVec 64) : X86St :=
  let rsp := s.r 4 - 8
  { s.write 4 rsp with mem := s.mem.write64 rsp v }

/-- `POP r64`: the word at `RSP` is loaded, `RSP += 8`, and then the destination is written
(so `pop rsp` keeps the loaded word). -/
def X86St.pop (s : X86St) (d : BitVec 4) : X86St :=
  (s.write 4 (s.r 4 + 8)).write d (s.mem.read64 (s.r 4))

/-- The signed 128-bit dividend `RDX:RAX` of `IDIV r/m64`. -/
def X86St.dividend (s : X86St) : Int := (s.r 2).toInt * 2 ^ 64 + (s.r 0).toNat

/-- Near returns pop the saved RIP and restore RSP. -/
def X86St.ret (s : X86St) : X86St :=
  { s.write 4 (s.r 4 + 8) with pc := (s.mem.read64 (s.r 4)).toNat }

def X86St.shift (s : X86St) (op : mach.ShiftOp) (d : BitVec 4) (amt : BitVec 8) : X86St :=
  let n := amt.toNat % 64
  let a := s.r d.toNat
  let r := shiftVal op a n
  if n = 0 then s else
    let cf := match op with
      | .Shl => a.getLsbD (64 - n)
      | _ => a.getLsbD (n - 1)
    let ov : Option Bool :=
      if n = 1 then some (match op with
        | .Shl => r.msb != cf
        | .Shr => a.msb
        | .Sar => false)
      else none
    { s.write d r with flags := ⟨some r.msb, some (decide (r = 0)), some cf, ov, none⟩ }

/-- `ROR r/m64, imm8`: the count is masked to six bits; a zero count changes nothing.
Otherwise CF is the result's MSB, OF is defined only for a count of one (MSB xor bit 62),
and SF/ZF/PF are left unchanged (Intel SDM vol. 2B, RCL/RCR/ROL/ROR). -/
def X86St.ror (s : X86St) (d : BitVec 4) (amt : BitVec 8) : X86St :=
  let n := amt.toNat % 64
  let r := (s.r d.toNat).rotateRight n
  if n = 0 then s else
    { s.write d r with flags := { s.flags with
        cf := some r.msb, overflow := if n = 1 then some (r.msb != r.getLsbD 62) else none } }

def X86St.alu (s : X86St) (op : mach.AluOp) (d : BitVec 4) (b : BitVec 64) : X86St :=
  let a := s.r d.toNat
  { s.write d (aluVal op a b) with flags := x86AluFlags op a b }

/-- The signed branch displacement is relative to the address of the next instruction. -/
def x86Target (pc size : Nat) (off : BitVec 32) : Option Nat :=
  let target := (pc : Int) + (size : Int) + off.toInt
  if 0 ≤ target then some target.toNat else none

def x86Imm (opcode : BitVec 8) (bytes : List (BitVec 8)) : Option (BitVec 64) :=
  match bytes with
  | [a] => if opcode = 0x83 then some (a.signExtend 64) else none
  | [a, b, c, d] => if opcode = 0x81 then
      some ((le32val a b c d).signExtend 64) else none
  | _ => none

def x86ImulImm (bytes : List (BitVec 8)) : Option (BitVec 64) :=
  match bytes with
  | [a, b, c, d] => some ((le32val a b c d).signExtend 64)
  | _ => none

def x86RegAlu (op : mach.AluOp) (d s : BitVec 4) : Inst :=
  ⟨0, true, aluOpcode op, (match op with | .Mul => d | _ => s),
    some (.reg (match op with | .Mul => s | _ => d)), []⟩

/-- The instructions in the fragment, decoded from bytes. For imul the undefined SF and ZF
are irrelevant to every related source state because its Mach comparison is forgotten. -/
inductive ExecX86 : Nat → X86St → Inst → X86St → Prop where
  | movRR {n s d r} : ExecX86 n s ⟨0, true, [0x89], r, some (.reg d), []⟩
      ((s.write d (s.r r.toNat)).adv n)
  | ucomisd {n s a b} : ExecX86 n s ⟨0x66, false, [0x0F, 0x2E], a, some (.reg b), []⟩
      (({ s with flags := x86FloatFlags (F64.compareWords (s.xmm a) (s.xmm b)) }).adv n)
  | subSDNonfiniteSelf {n s d r nan} : s.xmm d = s.xmm r →
      ¬ F64.finite (s.xmm d) → F64.isNaN nan →
      ExecX86 n s ⟨0xF2, false, [0x0F, 0x5C], d, some (.reg r), []⟩ ((s.writeXmm d nan).adv n)
  | floatSD {n s op d r} : F64.binEnabled op (s.xmm d) (s.xmm r) →
      ExecX86 n s ⟨0xF2, false, [0x0F, sdOpcode op], d, some (.reg r), []⟩
        ((s.writeXmm d (F64.binWord op (s.xmm d) (s.xmm r))).adv n)
  | sqrtSD {n s d r} : F64.sqrtEnabled (s.xmm r) →
      ExecX86 n s ⟨0xF2, false, [0x0F, 0x51], d, some (.reg r), []⟩
        ((s.writeXmm d (F64.sqrtWord (s.xmm r))).adv n)
  /-- `PCMPEQD xmm, xmm` (`66 0F 76 /r`, SDM vol. 2B, PCMPEQB/PCMPEQW/PCMPEQD): per-doubleword
  equality masks (modelled on the low 64-bit lane, which is all the model keeps); flags are
  unchanged. -/
  | pcmpeqd {n s d r} : ExecX86 n s ⟨0x66, false, [0x0F, 0x76], d, some (.reg r), []⟩
      ((s.writeXmm d (pcmpeqdLow (s.xmm d) (s.xmm r))).adv n)
  /-- `PSLLQ xmm, imm8` (`66 0F 73 /6 ib`, SDM vol. 2B, PSLLW/PSLLD/PSLLQ): each quadword
  shifted left; a count above 63 clears it; flags are unchanged. -/
  | psllq {n s r amt} : ExecX86 n s ⟨0x66, false, [0x0F, 0x73], 6, some (.reg r), [amt]⟩
      ((s.writeXmm r (if amt.toNat < 64 then s.xmm r <<< amt.toNat else 0)).adv n)
  /-- `XORPD xmm, xmm` (`66 0F 57 /r`, SDM vol. 2B, XORPD): bitwise xor; flags are unchanged. -/
  | xorpd {n s d r} : ExecX86 n s ⟨0x66, false, [0x0F, 0x57], d, some (.reg r), []⟩
      ((s.writeXmm d (s.xmm d ^^^ s.xmm r)).adv n)
  | xorpsSelf {n s d} : ExecX86 n s ⟨0, false, [0x0F, 0x57], d, some (.reg d), []⟩
      ((s.writeXmm d 0).adv n)
  | cvtsi2sd {n s d r} : ExecX86 n s ⟨0xF2, true, [0x0F, 0x2A], d, some (.reg r), []⟩
      ((s.writeXmm d (F64.ofSigned (s.r r.toNat))).adv n)
  | cvttsd2si {n s d r} : F64.truncInRange (s.xmm r) →
      ExecX86 n s ⟨0xF2, true, [0x0F, 0x2C], d, some (.reg r), []⟩
        ((s.write d (F64.truncWord (s.xmm r))).adv n)
  | movaps {n s d r} : ExecX86 n s ⟨0, false, [0x0F, 0x28], d, some (.reg r), []⟩
      ((s.writeXmm d (s.xmm r)).adv n)
  | movqFG {n s d r} : ExecX86 n s ⟨0x66, true, [0x0F, 0x6E], d, some (.reg r), []⟩
      ((s.writeXmm d (s.r r.toNat)).adv n)
  | movqGF {n s d r} : ExecX86 n s ⟨0x66, true, [0x0F, 0x7E], r, some (.reg d), []⟩
      ((s.write d (s.xmm r)).adv n)
  | movRI {n s i d v} : i.pfx = 0 → movImm i = some (d, v) →
      ExecX86 n s i ((s.write d v).adv n)
  | aluRR {n s op d r} :
      ExecX86 n s (x86RegAlu op d r) ((s.alu op d (s.r r.toNat)).adv n)
  | aluRI {n s op d v opcode bytes} : op ≠ .Mul → x86Imm opcode bytes = some v →
      ExecX86 n s ⟨0, true, [opcode], (aluDigit op).bv.setWidth 4, some (.reg d), bytes⟩
        ((s.alu op d v).adv n)
  | imulRI {n s d r v bytes} : x86ImulImm bytes = some v →
      ExecX86 n s ⟨0, true, [0x69], d, some (.reg r), bytes⟩
        (({ s.write d (s.r r.toNat * v) with flags := x86AluFlags .Mul (s.r r.toNat) v }).adv n)
  | cmpRR {n s a b} : ExecX86 n s ⟨0, true, [0x39], b, some (.reg a), []⟩
      (({ s with flags := x86SubFlags (s.r a.toNat) (s.r b.toNat) }).adv n)
  /-- `TEST r/m64, r64` (`REX.W 85 /r`; SDM vol. 2B, TEST): the flags of `a AND b` (SF, ZF from
  the result, CF = OF = 0; PF left unknown, as the model leaves it for every flag write); no
  register is written. Only the 64-bit register form has a rule: the decoder also accepts `85 /r`
  without `REX.W` and the memory forms, which have none and so are stuck. The encoder's setup
  sites emit `test r, r` for `CmpRI r, 0`. -/
  | testRR {n s a b} : ExecX86 n s ⟨0, true, [0x85], b, some (.reg a), []⟩
      (({ s with flags := x86AluFlags .And (s.r a.toNat) (s.r b.toNat) }).adv n)
  | cmpRI {n s a v opcode bytes} : x86Imm opcode bytes = some v →
      ExecX86 n s ⟨0, true, [opcode], 7, some (.reg a), bytes⟩
        (({ s with flags := x86SubFlags (s.r a.toNat) v }).adv n)
  | setCC {n s cc d r} : cc.toNat < 16 → (d.toNat < 4 ∨ 8 ≤ d.toNat ∨ n = 4) →
      x86CondHolds s.flags cc = some r →
      ExecX86 n s ⟨0, false, [0x0F, 0x90#8 + cc], 0, some (.reg d), []⟩
        ((s.writeLow8 d (if r then 1 else 0)).adv n)
  | movzx8 {n s d r} : ExecX86 n s ⟨0, true, [0x0F, 0xB6], d, some (.reg r), []⟩
      ((s.write d (((s.r r.toNat).setWidth 8).setWidth 64)).adv n)
  /-- `MOV r64, [base + index + disp]` (`REX.W 8B /r`, SDM vol. 2A, MOV). -/
  | loadIdx64 {n s d b i off} :
      ExecX86 n s ⟨0, true, [0x8B], d, some (.memIdx b i off), []⟩
        ((s.write d (s.mem.read64 (s.addrIdx b i off))).adv n)
  /-- `MOV r32, [base + index + disp]` (`8B /r` without `REX.W`): a 32-bit destination is
  zero-extended to 64 bits (SDM vol. 1, §3.4.1.1). -/
  | loadIdx32 {n s d b i off} :
      ExecX86 n s ⟨0, false, [0x8B], d, some (.memIdx b i off), []⟩
        ((s.write d (s.mem.read32 (s.addrIdx b i off))).adv n)
  /-- `MOVZX r32, byte [base + index + disp]` (`0F B6 /r`, SDM vol. 2B, MOVZX), zero-extended
  to 64 bits. -/
  | movzxIdx8 {n s d b i off} :
      ExecX86 n s ⟨0, false, [0x0F, 0xB6], d, some (.memIdx b i off), []⟩
        ((s.write d (s.mem.read8 (s.addrIdx b i off))).adv n)
  /-- `MOVZX r32, word [base + index + disp]` (`0F B7 /r`). -/
  | movzxIdx16 {n s d b i off} :
      ExecX86 n s ⟨0, false, [0x0F, 0xB7], d, some (.memIdx b i off), []⟩
        ((s.write d (s.mem.read16 (s.addrIdx b i off))).adv n)
  /-- `MOVSXD r64, dword [base + 4*index + disp]` (`REX.W 63 /r`, SDM vol. 2B, MOVSX/MOVSXD):
  the doubleword sign-extended to 64 bits; flags are unchanged. Only this SIB scale-4 form, the one
  `emit_jump_table` emits, has a rule. -/
  | movsxdIdx4 {n s d b i off} :
      ExecX86 n s ⟨0, true, [0x63], d, some (.memIdx4 b i off), []⟩
        ((s.write d (((s.mem.read32 (s.addrIdx4 b i off)).setWidth 32).signExtend 64)).adv n)
  | load64 {n s d b off} :
      ExecX86 n s ⟨0, true, [0x8B], d, some (.mem b off), []⟩
        ((s.write d (s.mem.read64 (s.addr b off))).adv n)
  | store64 {n s r b off} :
      ExecX86 n s ⟨0, true, [0x89], r, some (.mem b off), []⟩
        (({ s with mem := s.mem.write64 (s.addr b off) (s.r r.toNat) }).adv n)
  | loadSD {n s d b off} :
      ExecX86 n s ⟨0xF2, false, [0x0F, 0x10], d, some (.mem b off), []⟩
        ((s.writeXmm d (s.mem.read64 (s.addr b off))).adv n)
  | storeSD {n s r b off} :
      ExecX86 n s ⟨0xF2, false, [0x0F, 0x11], r, some (.mem b off), []⟩
        (({ s with mem := s.mem.write64 (s.addr b off) (s.xmm r) }).adv n)
  | lea64 {n s d b off} :
      ExecX86 n s ⟨0, true, [0x8D], d, some (.mem b off), []⟩
        ((s.write d (s.addr b off)).adv n)
  | shift {n s op d amt} :
      ExecX86 n s ⟨0, true, [0xC1], (shiftDigit op).bv.setWidth 4, some (.reg d), [amt]⟩
        ((s.shift op d amt).adv n)
  | ror {n s d amt} :
      ExecX86 n s ⟨0, true, [0xC1], 1, some (.reg d), [amt]⟩ ((s.ror d amt).adv n)
  /-- `BSWAP r64` / `BSWAP r32` (the 32-bit form zero-extends); flags are unchanged. -/
  | bswap {n s w d} :
      ExecX86 n s ⟨0, w, [0x0F, 0xC8], d, none, []⟩ ((s.write d (bswapVal w (s.r d.toNat))).adv n)
  /-- `PUSH r64` (`50+rd`, Intel SDM vol. 2B, PUSH); flags are unchanged. -/
  | push {n s r} : ExecX86 n s ⟨0, false, [0x50], r, none, []⟩ ((s.push (s.r r.toNat)).adv n)
  /-- `POP r64` (`58+rd`, SDM vol. 2B, POP); flags are unchanged. -/
  | pop {n s r} : ExecX86 n s ⟨0, false, [0x58], r, none, []⟩ ((s.pop r).adv n)
  /-- `CQO` (`REX.W 99`, SDM vol. 2A, CWD/CDQ/CQO): `RDX` := the sign of `RAX`; flags are
  unchanged. -/
  | cqo {n s} : ExecX86 n s ⟨0, true, [0x99], 0, none, []⟩
      ((s.write 2 (if (s.r 0).msb then -1 else 0)).adv n)
  /-- `IDIV r/m64` (`REX.W F7 /7`, SDM vol. 2A, IDIV): `RDX:RAX` divided by the signed operand,
  truncated toward zero; `RAX` := quotient, `RDX` := remainder (with the dividend's sign). A zero
  divisor or a quotient outside the signed 64-bit range raises `#DE`, which has no step here.
  CF, OF, SF, ZF, AF and PF are undefined (`none`). -/
  | idiv {n s r} : (s.r r.toNat).toInt ≠ 0 →
      -2 ^ 63 ≤ s.dividend.tdiv (s.r r.toNat).toInt → s.dividend.tdiv (s.r r.toNat).toInt < 2 ^ 63 →
      ExecX86 n s ⟨0, true, [0xF7], 7, some (.reg r), []⟩
        ((({ s with flags := ⟨none, none, none, none, none⟩ }.write 0
          (BitVec.ofInt 64 (s.dividend.tdiv (s.r r.toNat).toInt))).write 2
          (BitVec.ofInt 64 (s.dividend.tmod (s.r r.toNat).toInt))).adv n)
  /-- `LEA r64, [rip + disp32]` (`REX.W 8D /r` with `mod = 00`, `r/m = 101`; SDM vol. 2A, LEA,
  and vol. 2A §2.2.1.6, RIP-relative addressing): the address of the next instruction plus the
  sign-extended displacement, modulo `2^64`; flags are unchanged. -/
  | leaRip {n s d disp} : ExecX86 n s ⟨0, true, [0x8D], d, some (.rip disp), []⟩
      ((s.write d (BitVec.ofNat 64 (s.pc + n) + disp.signExtend 64)).adv n)
  /-- `JMP r/m64` (`FF /4`, SDM vol. 2A, JMP, near absolute indirect): `RIP` := the register;
  flags are unchanged. -/
  | jmpReg {n s r} : ExecX86 n s ⟨0, false, [0xFF], 4, some (.reg r), []⟩
      { s with pc := (s.r r.toNat).toNat }
  /-- `CALL r/m64` (`FF /2`, register form; SDM vol. 2A, CALL, near absolute indirect): the
  target is read from the register before RSP changes (so `call rsp` jumps to the old RSP value);
  then `RSP -= 8`, the address of the next instruction (`RIP + n`) is stored at the new RSP, and
  `RIP` := the target; flags are unchanged. -/
  | callReg {n s r} : ExecX86 n s ⟨0, false, [0xFF], 2, some (.reg r), []⟩
      (s.call n (s.r r.toNat).toNat)
  | call {n s a b c d t} : x86Target s.pc n (le32val a b c d) = some t →
      ExecX86 n s ⟨0, false, [0xE8], 0, none, [a, b, c, d]⟩ (s.call n t)
  | ret {s} : ExecX86 1 s ⟨0, false, [0xC3], 0, none, []⟩ s.ret
  | jmp {n s a b c d t} : x86Target s.pc n (le32val a b c d) = some t →
      ExecX86 n s ⟨0, false, [0xE9], 0, none, [a, b, c, d]⟩ { s with pc := t }
  /-- `JMP rel8` (`EB cb`, emitted by `x86_relax`). -/
  | jmp8 {n s a t} : x86Target s.pc n (a.signExtend 32) = some t →
      ExecX86 n s ⟨0, false, [0xEB], 0, none, [a]⟩ { s with pc := t }
  /-- `Jcc rel8` (`70+cc cb`, emitted by `x86_relax`). -/
  | jcc8Taken {n s cc a t} : cc.toNat < 16 → x86CondHolds s.flags cc = some true →
      x86Target s.pc n (a.signExtend 32) = some t →
      ExecX86 n s ⟨0, false, [0x70 ||| cc], 0, none, [a]⟩ { s with pc := t }
  | jcc8Not {n s cc a} : cc.toNat < 16 → x86CondHolds s.flags cc = some false →
      ExecX86 n s ⟨0, false, [0x70 ||| cc], 0, none, [a]⟩ (s.adv n)
  | jccTaken {n s cc a b c d t} : cc.toNat < 16 → x86CondHolds s.flags cc = some true →
      x86Target s.pc n (le32val a b c d) = some t →
      ExecX86 n s ⟨0, false, [0x0F, 0x80 ||| cc], 0, none, [a, b, c, d]⟩ { s with pc := t }
  | jccNot {n s cc a b c d} : cc.toNat < 16 → x86CondHolds s.flags cc = some false →
      ExecX86 n s ⟨0, false, [0x0F, 0x80 ||| cc], 0, none, [a, b, c, d]⟩ (s.adv n)

/-- A contiguous sequence starting at a byte address. -/
def X86BytesAt (code : List Std.U8) (pc : Nat) (bs : List Std.U8) : Prop :=
  ∃ pre post, code = pre ++ bs ++ post ∧ pre.length = pc

/-- Fetch a byte prefix at RIP and decode exactly that prefix, then execute it. -/
def x86LTS (code : List Std.U8) : LTS where
  St := X86St
  step s e s' := e = none ∧ ∃ bs i, X86BytesAt code s.pc bs ∧
    decodeX86 (bs.map (·.bv)) = some i ∧ ExecX86 bs.length s i s'
  final _ _ := False

end BeamcProofs.Sim
