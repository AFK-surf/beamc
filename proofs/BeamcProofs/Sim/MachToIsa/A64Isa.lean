/-
A small-step AArch64 model over an encoded code buffer: fetch the 4 little-endian bytes at `pc`,
decode them with `decodeA64` (`BeamcProofs.EncodeAArch64`), and execute the Arm semantics of
the decoded instruction. Only the integer data-processing and branch forms the integer
`MachOp` fragment compiles to are given a semantics (`ExecA64`); every other instruction is
stuck.
-/
import BeamcProofs.EncodeAArch64.LeaAlu
import BeamcProofs.Sim.MachToIsa
import BeamcProofs.Sim.MachToIsa.FloatCompare

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec.Mach

/-- Architectural state: byte PC, GPRs 0–30, D lanes 32–63, SP and NZCV. -/
structure A64St where
  pc : Nat
  x : Nat → BitVec 64
  sp : BitVec 64
  nzcv : NZCV
  mem : Memory := fun _ => 0

namespace A64St

/-- Register read where `31` is `xzr`. -/
def rz (s : A64St) (r : Reg) : BitVec 64 := if r = 31 then 0 else s.x r.toNat
/-- Register read where `31` is `sp`. -/
def rsp (s : A64St) (r : Reg) : BitVec 64 := if r = 31 then s.sp else s.x r.toNat
/-- Register write where `31` is `xzr` (discarded). -/
def wz (s : A64St) (r : Reg) (v : BitVec 64) : A64St :=
  if r = 31 then s else { s with x := Function.update s.x r.toNat v }
/-- Register write where `31` is `sp`. -/
def wsp (s : A64St) (r : Reg) (v : BitVec 64) : A64St :=
  if r = 31 then { s with sp := v } else { s with x := Function.update s.x r.toNat v }
def adv (s : A64St) : A64St := { s with pc := s.pc + 4 }
def setF (s : A64St) (f : NZCV) : A64St := { s with nzcv := f }

def d (s : A64St) (r : Reg) : BitVec 64 := s.x (32 + r.toNat)

def wd (s : A64St) (r : Reg) (v : BitVec 64) : A64St :=
  { s with x := Function.update s.x (32 + r.toNat) v }

def transferD (s : A64St) (load : Bool) (rt : Reg) (p : BitVec 64) : A64St :=
  if load then s.wd rt (s.mem.read64 p)
  else { s with mem := s.mem.write64 p (s.d rt) }

def transfer64 (s : A64St) (load : Bool) (rt : Reg) (p : BitVec 64) : A64St :=
  if load then s.wz rt (s.mem.read64 p)
  else { s with mem := s.mem.write64 p (s.rz rt) }

/-- `STP`/`LDP Xt1, Xt2, [Xn|SP{, #imm}]{!}` / `[Xn|SP], #imm` (64-bit, Arm ARM C6.2, STP and
LDP): the address is `Xn|SP` (post-index, `mode` 1) or `Xn|SP + SignExtend(imm7) * 8` (signed
offset `mode` 2, pre-index `mode` 3); `Xt1` is transferred at the address and `Xt2` at the
address plus 8 (`31` names `XZR` for both); the pre/post-index forms write
`Xn|SP + SignExtend(imm7) * 8` back to the base. NZCV is unchanged. -/
def pairExec (s : A64St) (load : Bool) (mode : BitVec 2) (rt1 rt2 rn : Reg) (imm7 : BitVec 7) :
    A64St :=
  let base := s.rsp rn
  let off := imm7.signExtend 64 <<< 3
  let a := if mode = 1 then base else base + off
  let s1 := if load then (s.wz rt1 (s.mem.read64 a)).wz rt2 (s.mem.read64 (a + 8))
    else { s with mem := (s.mem.write64 a (s.rz rt1)).write64 (a + 8) (s.rz rt2) }
  (if mode = 2 then s1 else s1.wsp rn (base + off)).adv

end A64St

/-- Shifted register operand (`LSL`/`LSR`/`ASR`/`ROR`). -/
def shiftReg (sh : BitVec 2) (v : BitVec 64) (amt : BitVec 6) : BitVec 64 :=
  match sh.toNat with
  | 0 => v <<< amt.toNat
  | 1 => v >>> amt.toNat
  | 2 => v.sshiftRight amt.toNat
  | _ => v.rotateRight amt.toNat

/-- Flags of a logical `ands`. -/
def logicFlags (y : BitVec 64) : NZCV := { n := y.msb, z := decide (y = 0), c := false, v := false }

def logicOp (opc : BitVec 2) (a b : BitVec 64) : BitVec 64 :=
  match opc.toNat with
  | 0 => a &&& b
  | 1 => a ||| b
  | 2 => a ^^^ b
  | _ => a &&& b

/-- FCMP's NZCV values for each IEEE result. -/
def a64FloatFlags : F64.Comparison → NZCV
  | .less => ⟨true, false, false, false⟩
  | .equal => ⟨false, true, true, false⟩
  | .greater => ⟨false, false, true, false⟩
  | .unordered => ⟨false, false, true, true⟩

/-- `CBZ` (`nz = false`) branches when `Xt = 0`, `CBNZ` when `Xt ≠ 0` (Arm ARM C6.2, CBZ/CBNZ). -/
def cbTaken (nz : Bool) (v : BitVec 64) : Bool := (v != 0) == nz

/-- `TBZ` (`nz = false`) branches when bit `bit` of `Rt` is 0, `TBNZ` when it is 1 (Arm ARM C6.2,
TBZ/TBNZ; with `b5 = 0` the `Wt` form tests the same low bit). -/
def tbTaken (nz : Bool) (v : BitVec 64) (bit : BitVec 6) : Bool := v.getLsbD bit.toNat == nz

/-- Branch target `pc + 4·sext(imm)` (stuck if negative). -/
def brTarget (pc : Nat) (off : Int) : Option Nat :=
  if 0 ≤ (pc : Int) + 4 * off then some ((pc : Int) + 4 * off).toNat else none

/-- Arm semantics of the decoded instruction `i` in state `s`. -/
inductive ExecA64 : A64St → Inst → A64St → Prop where
  | movWide {s opc rd imm hw y} : MovStep (s.rz rd) (.movWide opc rd imm hw) y →
      ExecA64 s (.movWide opc rd imm hw) (s.wz rd y).adv
  | addSubImm {s sub flags lsl rd rn imm12} :
      ExecA64 s (.addSubImm sub flags lsl rd rn imm12)
        (let b := imm12.setWidth 64 <<< (if lsl then 12 else 0)
         let a := s.rsp rn
         let y := if sub then a - b else a + b
         if flags then ((s.wz rd y).setF (if sub then subFlags a b else addFlags a b)).adv
         else (s.wsp rd y).adv)
  | addSubReg {s sub flags sh rd rn rm amt} : sh.toNat < 3 →
      ExecA64 s (.addSubReg sub flags sh rd rn rm amt)
        (let b := shiftReg sh (s.rz rm) amt
         let a := s.rz rn
         let y := if sub then a - b else a + b
         if flags then ((s.wz rd y).setF (if sub then subFlags a b else addFlags a b)).adv
         else (s.wz rd y).adv)
  | addExt {s rd rn rm} : ExecA64 s (.addExt rd rn rm) (s.wsp rd (s.rsp rn + s.rz rm)).adv
  | logicReg {s opc sh rd rn rm amt} :
      ExecA64 s (.logicReg opc sh rd rn rm amt)
        (let y := logicOp opc (s.rz rn) (shiftReg sh (s.rz rm) amt)
         if opc = 3 then ((s.wz rd y).setF (logicFlags y)).adv else (s.wz rd y).adv)
  | logicImm {s opc rd rn bm imm} : ArmBitMask bm.toNat imm →
      ExecA64 s (.logicImm opc rd rn bm)
        (let y := logicOp opc (s.rz rn) imm
         if opc = 3 then ((s.wz rd y).setF (logicFlags y)).adv else (s.wsp rd y).adv)
  | mulAdd {s sub rd rn rm ra} :
      ExecA64 s (.mulAdd sub rd rn rm ra)
        (s.wz rd (if sub then s.rz ra - s.rz rn * s.rz rm else s.rz ra + s.rz rn * s.rz rm)).adv
  | smulh {s rd rn rm} : ExecA64 s (.smulh rd rn rm)
      (s.wz rd (signedHigh64 (s.rz rn) (s.rz rm))).adv
  | csinc {s rd rn rm c} : ExecA64 s (.csinc rd rn rm c)
      (s.wz rd (if condHolds s.nzcv c then s.rz rn else s.rz rm + 1)).adv
  | ldStImm {s load rt rn off} :
      ExecA64 s (.ldStImm load false rt rn off) (s.transfer64 load rt (s.rsp rn + off.setWidth 64 * 8)).adv
  | ldStUnscaled {s load rt rn off} :
      ExecA64 s (.ldStUnscaled load false rt rn off)
        (s.transfer64 load rt (s.rsp rn + off.signExtend 64)).adv
  | ldStReg {s load rt rn rm} :
      ExecA64 s (.ldStReg load false rt rn rm) (s.transfer64 load rt (s.rsp rn + s.rz rm)).adv
  /-- `LDRB`/`LDRH`/`LDR Wt, [Xn|SP, Xm]` (Arm ARM C6.2, LDRB/LDRH/LDR (register)): the
  `2^size`-byte load zero-extended into `Xt`. -/
  | ldrRegNarrow {s size rt rn rm} : size.toNat < 3 →
      ExecA64 s (.ldrRegNarrow size rt rn rm)
        (s.wz rt (s.mem.readSized (s.rsp rn + s.rz rm) (2 ^ size.toNat))).adv
  | ldStImmD {s load rt rn off} :
      ExecA64 s (.ldStImm load true rt rn off) (s.transferD load rt (s.rsp rn + off.setWidth 64 * 8)).adv
  | ldStUnscaledD {s load rt rn off} :
      ExecA64 s (.ldStUnscaled load true rt rn off)
        (s.transferD load rt (s.rsp rn + off.signExtend 64)).adv
  | ldStRegD {s load rt rn rm} :
      ExecA64 s (.ldStReg load true rt rn rm) (s.transferD load rt (s.rsp rn + s.rz rm)).adv
  | fcmp {s a b} : ExecA64 s (.fcmp a b)
      ((s.setF (a64FloatFlags (F64.compareWords (s.d a) (s.d b)))).adv)
  | fsubNonfiniteSelf {s d a nan} : ¬ F64.finite (s.d a) → F64.isNaN nan →
      ExecA64 s (.fpBin (fpOpcode .Sub) d a a) (s.wd d nan).adv
  | fpBin {s op rd rn rm} : F64.binEnabled op (s.d rn) (s.d rm) →
      ExecA64 s (.fpBin (fpOpcode op) rd rn rm)
        (s.wd rd (F64.binWord op (s.d rn) (s.d rm))).adv
  /-- `FNEG Dd, Dn` (Arm ARM C7.2, FNEG (scalar)): the sign bit inverted, NaNs included. -/
  | fneg {s rd rn} : ExecA64 s (.fneg rd rn) (s.wd rd (s.d rn ^^^ signMask)).adv
  | fsqrt {s rd rn} : F64.sqrtEnabled (s.d rn) →
      ExecA64 s (.fsqrt rd rn) (s.wd rd (F64.sqrtWord (s.d rn))).adv
  | scvtf {s rd rn} : ExecA64 s (.scvtf rd rn) (s.wd rd (F64.ofSigned (s.rz rn))).adv
  | fcvtzs {s rd rn} : F64.truncInRange (s.d rn) →
      ExecA64 s (.fcvtzs rd rn) (s.wz rd (F64.truncWord (s.d rn))).adv
  | fmovDD {s rd rn} : ExecA64 s (.fmovDD rd rn) (s.wd rd (s.d rn)).adv
  | fmovDX {s rd rn} : ExecA64 s (.fmovDX rd rn) (s.wd rd (s.rz rn)).adv
  | fmovXD {s rd rn} : ExecA64 s (.fmovXD rd rn) (s.wz rd (s.d rn)).adv
  | bitfieldLsl {s rd rn n} :
      ExecA64 s (.bitfield false rd rn (0#6 - n) (63#6 - n)) (s.wz rd (s.rz rn <<< n.toNat)).adv
  | bitfieldRight {s signed rd rn n} :
      ExecA64 s (.bitfield signed rd rn n 63)
        (s.wz rd (if signed then (s.rz rn).sshiftRight n.toNat else s.rz rn >>> n.toNat)).adv
  /-- `REV Xd, Xn` / `REV Wd, Wn` (the 32-bit form zero-extends); NZCV is unchanged. -/
  | rev {s wide rd rn} : ExecA64 s (.rev wide rd rn) (s.wz rd (bswapVal wide (s.rz rn))).adv
  /-- `EXTR Xd, Xn, Xn, #lsb`, the `ROR Xd, Xn, #lsb` alias; NZCV is unchanged. -/
  | extrRor {s rd rn lsb} :
      ExecA64 s (.extr rd rn rn lsb) (s.wz rd ((s.rz rn).rotateRight lsb.toNat)).adv
  /-- `SDIV Xd, Xn, Xm` (Arm ARM C6.2, SDIV): the signed quotient rounded toward zero, written
  modulo `2^64`. A zero divisor gives `0` and `MIN / -1` gives `MIN`; there is no trap and NZCV is
  unchanged. -/
  | sdiv {s rd rn rm} : ExecA64 s (.sdiv rd rn rm)
      (s.wz rd (BitVec.ofInt 64 ((s.rz rn).toInt.tdiv (s.rz rm).toInt))).adv
  /-- `ADR` / `ADRP Xd, label` (Arm ARM C6.2, ADR and ADRP): with `imm = SignExtend(immhi:immlo)`,
  `ADR` writes `PC + imm`, `ADRP` writes the 4 KiB page of `PC` plus `imm << 12`; NZCV is
  unchanged. -/
  | adr {s page rd lo hi} : ExecA64 s (.adr page rd lo hi)
      (s.wz rd (if page then (BitVec.ofNat 64 s.pc &&& ~~~0xFFF#64) + ((hi ++ lo).signExtend 64 <<< 12)
        else BitVec.ofNat 64 s.pc + (hi ++ lo).signExtend 64)).adv
  /-- `BR Xn` (Arm ARM C6.2, BR): branch to the address in `Xn` (`31` reads `XZR`). -/
  | br {s rn} : ExecA64 s (.br rn) { s with pc := (s.rz rn).toNat }
  /-- `BLR Xn` (Arm ARM C6.2, BLR): branch with link to the address in `Xn` (`31` reads `XZR`).
  The target is read before the link write (`X30 := PC + 4`), so `BLR X30` jumps to the old
  `X30`. -/
  | blr {s rn} : ExecA64 s (.blr rn) { s.wz 30 (BitVec.ofNat 64 (s.pc + 4)) with pc := (s.rz rn).toNat }
  | branch {s imm26 t} : brTarget s.pc imm26.toInt = some t →
      ExecA64 s (.branch false imm26) { s with pc := t }
  | branchLink {s imm26 t} : brTarget s.pc imm26.toInt = some t →
      ExecA64 s (.branch true imm26) { s.wz 30 (BitVec.ofNat 64 (s.pc + 4)) with pc := t }
  | ret {s} : ExecA64 s .ret { s with pc := (s.x 30).toNat }
  | bcondTaken {s cond imm19 t} : condHolds s.nzcv cond = true →
      brTarget s.pc imm19.toInt = some t → ExecA64 s (.bcond cond imm19) { s with pc := t }
  | bcondNot {s cond imm19} : condHolds s.nzcv cond = false →
      ExecA64 s (.bcond cond imm19) s.adv
  /-- `CBZ`/`CBNZ Xt, label` (64-bit; Arm ARM C6.2, CBZ and CBNZ): compare `Xt` (`31` reads
  `XZR`) with zero and branch by `imm19 * 4`, flags unchanged. -/
  | cbzTaken {s nz rt imm19 t} : cbTaken nz (s.rz rt) = true →
      brTarget s.pc imm19.toInt = some t → ExecA64 s (.cbz nz rt imm19) { s with pc := t }
  | cbzNot {s nz rt imm19} : cbTaken nz (s.rz rt) = false →
      ExecA64 s (.cbz nz rt imm19) s.adv
  /-- `TBZ`/`TBNZ Rt, #bit, label` (Arm ARM C6.2, TBZ and TBNZ): test bit `bit` of `Rt` and
  branch by `imm14 * 4`, flags unchanged. -/
  | tbzTaken {s nz rt bit imm14 t} : tbTaken nz (s.rz rt) bit = true →
      brTarget s.pc imm14.toInt = some t → ExecA64 s (.tbz nz rt bit imm14) { s with pc := t }
  | tbzNot {s nz rt bit imm14} : tbTaken nz (s.rz rt) bit = false →
      ExecA64 s (.tbz nz rt bit imm14) s.adv
  | nop {s} : ExecA64 s .nop s.adv
  /-- `STP`/`LDP Xt1, Xt2` (64-bit integer pair; Arm ARM C6.2, STP and LDP) in the signed-offset,
  pre-index and post-index forms (`A64St.pairExec`). Only the architecturally defined cases are
  given a semantics: `LDP` with `Xt1 = Xt2` is CONSTRAINED UNPREDICTABLE, and the writeback
  forms are modeled only on an `SP` base (so the base is never also a transfer register); the
  no-allocate `STNP`/`LDNP` (`mode` 0) are not modeled. -/
  | pair {s load mode rt1 rt2 rn imm7} : mode ≠ 0 → (load = true → rt1 ≠ rt2) →
      (mode ≠ 2 → rn = 31) →
      ExecA64 s (.pair load mode rt1 rt2 rn imm7) (s.pairExec load mode rt1 rt2 rn imm7)

/-- The 32-bit little-endian word at byte offset `pc` of the code buffer. -/
def fetch32 (code : List Std.U8) (pc : Nat) : Option (BitVec 32) :=
  match code[pc]?, code[pc + 1]?, code[pc + 2]?, code[pc + 3]? with
  | some b0, some b1, some b2, some b3 => some (b3.bv ++ b2.bv ++ b1.bv ++ b0.bv)
  | _, _, _, _ => none

/-- The AArch64 machine running the code buffer `code`. -/
def a64LTS (code : List Std.U8) : LTS where
  St := A64St
  step s e s' := e = none ∧ ∃ w i, fetch32 code s.pc = some w ∧ decodeA64 w = some i ∧
    ExecA64 s i s'
  final _ _ := False

theorem fetch32_le32 (pre post : List Std.U8) (w : BitVec 32) :
    fetch32 (pre ++ le32 w ++ post) pre.length = some w := by
  simp only [fetch32, le32, List.append_assoc, List.cons_append, List.nil_append]
  simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_append]
  interval_cases j <;> simp

end BeamcProofs.Sim
