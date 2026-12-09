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
`imul`, and `PF` outside `UCOMISD`) are represented as `none`. -/
structure X86Flags where
  sf : Option Bool
  zf : Option Bool
  cf : Bool
  overflow : Option Bool
  parity : Option Bool
  deriving DecidableEq

def x86SubFlags (a b : BitVec 64) : X86Flags :=
  let f := subFlags a b
  ⟨some f.n, some f.z, !f.c, some f.v, none⟩

def x86AluFlags (op : mach.AluOp) (a b : BitVec 64) : X86Flags :=
  let r := aluVal op a b
  match op with
  | .Add => let f := addFlags a b; ⟨some f.n, some f.z, f.c, some f.v, none⟩
  | .Sub => x86SubFlags a b
  | .Mul => let ov := mulOverflow64 a b; ⟨none, none, ov, some ov, none⟩
  | _ => ⟨some r.msb, some (decide (r = 0)), false, some false, none⟩

/-- UCOMISD writes ZF/PF/CF and clears OF/SF. -/
def x86FloatFlags : F64.Comparison → X86Flags
  | .less => ⟨some false, some false, true, some false, some false⟩
  | .equal => ⟨some false, some true, false, some false, some false⟩
  | .greater => ⟨some false, some false, false, some false, some false⟩
  | .unordered => ⟨some false, some true, true, some false, some true⟩

/-- Evaluate an x86-64 condition code; returns `none` whenever a required flag is undefined. -/
def x86CondHolds (f : X86Flags) (cc : BitVec 8) : Option Bool :=
  match cc.toNat with
  | 0 => f.overflow
  | 1 => f.overflow.map (! ·)
  | 2 => some f.cf
  | 3 => some (!f.cf)
  | 4 => f.zf
  | 5 => f.zf.map (! ·)
  | 6 => f.zf.map (f.cf || ·)
  | 7 => f.zf.map (!f.cf && ! ·)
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

def X86St.writeLow8 (s : X86St) (d : BitVec 4) (v : BitVec 8) : X86St :=
  s.write d ((s.r d.toNat &&& ~~~(255#64)) ||| v.setWidth 64)

def X86St.addr (s : X86St) (base : BitVec 4) (off : BitVec 32) : BitVec 64 :=
  s.r base.toNat + off.signExtend 64

/-- Near calls push the following RIP on the hardware stack. -/
def X86St.call (s : X86St) (size target : Nat) : X86St :=
  let rsp := s.r 4 - 8
  { s.write 4 rsp with pc := target, mem := s.mem.write64 rsp (BitVec.ofNat 64 (s.pc + size)) }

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
    { s.write d r with flags := ⟨some r.msb, some (decide (r = 0)), cf, ov, none⟩ }

/-- `ROR r/m64, imm8`: the count is masked to six bits; a zero count changes nothing.
Otherwise CF is the result's MSB, OF is defined only for a count of one (MSB xor bit 62),
and SF/ZF/PF are left unchanged (Intel SDM vol. 2B, RCL/RCR/ROL/ROR). -/
def X86St.ror (s : X86St) (d : BitVec 4) (amt : BitVec 8) : X86St :=
  let n := amt.toNat % 64
  let r := (s.r d.toNat).rotateRight n
  if n = 0 then s else
    { s.write d r with flags := { s.flags with
        cf := r.msb, overflow := if n = 1 then some (r.msb != r.getLsbD 62) else none } }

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
  | cmpRI {n s a v opcode bytes} : x86Imm opcode bytes = some v →
      ExecX86 n s ⟨0, true, [opcode], 7, some (.reg a), bytes⟩
        (({ s with flags := x86SubFlags (s.r a.toNat) v }).adv n)
  | setCC {n s cc d r} : cc.toNat < 16 → (d.toNat < 4 ∨ 8 ≤ d.toNat ∨ n = 4) →
      x86CondHolds s.flags cc = some r →
      ExecX86 n s ⟨0, false, [0x0F, 0x90#8 + cc], 0, some (.reg d), []⟩
        ((s.writeLow8 d (if r then 1 else 0)).adv n)
  | movzx8 {n s d r} : ExecX86 n s ⟨0, true, [0x0F, 0xB6], d, some (.reg r), []⟩
      ((s.write d (((s.r r.toNat).setWidth 8).setWidth 64)).adv n)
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
  | call {n s a b c d t} : x86Target s.pc n (le32val a b c d) = some t →
      ExecX86 n s ⟨0, false, [0xE8], 0, none, [a, b, c, d]⟩ (s.call n t)
  | ret {s} : ExecX86 1 s ⟨0, false, [0xC3], 0, none, []⟩ s.ret
  | jmp {n s a b c d t} : x86Target s.pc n (le32val a b c d) = some t →
      ExecX86 n s ⟨0, false, [0xE9], 0, none, [a, b, c, d]⟩ { s with pc := t }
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
