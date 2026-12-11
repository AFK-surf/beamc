/-
AArch64 encoder correctness, proved against the Aeneas model of `beamc_core::encode::aarch64`
(`proofs/BeamcCore/Encode/Funs.lean`).

* `decodeA64` is an independent bit-level decoder for the A64 instructions `beamc` emits,
  written from the Arm ARM encoding tables (fixed opcode bits + operand fields).
* For every instruction-word constructor, the extracted Rust function never fails and its word
  decodes to exactly the intended instruction, with the operand fields equal to the (masked)
  arguments (`*_spec`).
* `A64Emitter.w` (`emit32`) appends exactly the 4 little-endian bytes of the word, and the
  emitter methods used by instruction selection (ALU, shifts, compares, loads/stores, the
  reduction-check `subs x27, x27, #c; b.le`) append the bytes of the intended instructions.
-/
import BeamcCore.Encode.Funs
import BeamcProofs.ScalarEval
import BeamcProofs.BitDecode
import BeamcProofs.EmitCommon

open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace BeamcProofs.A64

open beamc_core BeamcProofs

/-! ## Instructions and decoder -/

abbrev Reg := BitVec 5

/-- The A64 instructions produced by `beamc` (64-bit forms). -/
inductive Inst where
  /-- `movz`/`movn`/`movk Xd, #imm16, lsl #(16*hw)`: `opc` = 0 (movn), 2 (movz), 3 (movk). -/
  | movWide (opc : BitVec 2) (rd : Reg) (imm16 : BitVec 16) (hw : BitVec 2)
  /-- `add`/`adds`/`sub`/`subs Xd|SP, Xn|SP, #imm12{, lsl #12}`. -/
  | addSubImm (sub setFlags lsl12 : Bool) (rd rn : Reg) (imm12 : BitVec 12)
  /-- `add`/`adds`/`sub`/`subs Xd, Xn, Xm, <shift> #amount` (`shift`: 0 LSL, 1 LSR, 2 ASR). -/
  | addSubReg (sub setFlags : Bool) (shift : BitVec 2) (rd rn rm : Reg) (amount : BitVec 6)
  /-- `add Xd|SP, Xn|SP, Xm, uxtx`. -/
  | addExt (rd rn rm : Reg)
  /-- `and`/`orr`/`eor`/`ands Xd, Xn, Xm, <shift> #amount` (`opc` 0/1/2/3). -/
  | logicReg (opc : BitVec 2) (shift : BitVec 2) (rd rn rm : Reg) (amount : BitVec 6)
  /-- `and`/`orr`/`eor`/`ands Xd, Xn, #bitmask(N:immr:imms)`. -/
  | logicImm (opc : BitVec 2) (rd rn : Reg) (nImmrImms : BitVec 13)
  /-- `madd`/`msub Xd, Xn, Xm, Xa`. -/
  | mulAdd (sub : Bool) (rd rn rm ra : Reg)
  | smulh (rd rn rm : Reg)
  | sdiv (rd rn rm : Reg)
  /-- `ubfm`/`sbfm Xd, Xn, #immr, #imms` (`lsl`, `lsr`, `asr` immediate aliases). -/
  | bitfield (signed : Bool) (rd rn : Reg) (immr imms : BitVec 6)
  /-- `extr Xd, Xn, Xm, #lsb` (`ror` immediate alias when `n = m`). -/
  | extr (rd rn rm : Reg) (lsb : BitVec 6)
  | fmovDX (dd : Reg) (xn : Reg)
  | fmovXD (xd : Reg) (dn : Reg)
  | fmovDD (dd dn : Reg)
  | fneg (dd dn : Reg)
  | fsqrt (dd dn : Reg)
  | fcvtzs (xd : Reg) (dn : Reg)
  | scvtf (dd : Reg) (xn : Reg)
  | fcmp (dn dm : Reg)
  /-- `fmul`/`fdiv`/`fadd`/`fsub Dd, Dn, Dm` (`opcode` 0/1/2/3). -/
  | fpBin (opcode : BitVec 4) (dd dn dm : Reg)
  /-- `csinc Xd, Xn, Xm, cond` (`cset Xd, c` is `csinc Xd, xzr, xzr, invert(c)`). -/
  | csinc (rd rn rm : Reg) (cond : BitVec 4)
  /-- `b`/`bl #imm26*4`. -/
  | branch (link : Bool) (imm26 : BitVec 26)
  /-- `b.cond #imm19*4`. -/
  | bcond (cond : BitVec 4) (imm19 : BitVec 19)
  /-- `cbz`/`cbnz Xt, #imm19*4` (`nz`: `cbnz`). -/
  | cbz (nz : Bool) (rt : Reg) (imm19 : BitVec 19)
  /-- `tbz`/`tbnz Rt, #bit, #imm14*4` (`nz`: `tbnz`; `bit` = `b5:b40`). -/
  | tbz (nz : Bool) (rt : Reg) (bit : BitVec 6) (imm14 : BitVec 14)
  | br (rn : Reg)
  | blr (rn : Reg)
  /-- `ret` (returns through `x30`). -/
  | ret
  | brk0
  | nop
  /-- `ldr`/`str Xt|Dt, [Xn|SP, #imm12*8]` (`fp`: D register). -/
  | ldStImm (load fp : Bool) (rt rn : Reg) (imm12 : BitVec 12)
  /-- `ldur`/`stur Xt|Dt, [Xn|SP, #simm9]`. -/
  | ldStUnscaled (load fp : Bool) (rt rn : Reg) (imm9 : BitVec 9)
  /-- `ldr`/`str Xt|Dt, [Xn|SP, Xm]`. -/
  | ldStReg (load fp : Bool) (rt rn rm : Reg)
  /-- Zero-extending `ldrb`/`ldrh`/`ldr Wt` `[Xn|SP, Xm]` (`size` 0/1/2). -/
  | ldrRegNarrow (size : BitVec 2) (rt rn rm : Reg)
  /-- `rev Wd, Wn` / `rev Xd, Xn`. -/
  | rev (wide : Bool) (rd rn : Reg)
  /-- `stp`/`ldp Xt1, Xt2, [Xn|SP, #imm7*8]`; `mode` 1 post-index, 2 signed offset, 3 pre-index. -/
  | pair (load : Bool) (mode : BitVec 2) (rt1 rt2 rn : Reg) (imm7 : BitVec 7)
  /-- `adr`/`adrp Xd, #(immhi:immlo)`. -/
  | adr (page : Bool) (rd : Reg) (immlo : BitVec 2) (immhi : BitVec 19)
  deriving DecidableEq

/-- Bit-level A64 decoder for the instruction forms above (Arm ARM C4.1 encoding tables). -/
def decodeA64 (w : BitVec 32) : Option Inst :=
  if w &&& 0xFFFFFFFF#32 = 0xD65F03C0#32 then some .ret
  else if w &&& 0xFFFFFFFF#32 = 0xD4200000#32 then some .brk0
  else if w &&& 0xFFFFFFFF#32 = 0xD503201F#32 then some .nop
  else if w &&& 0xFFFFFC1F#32 = 0xD61F0000#32 then some (.br (w.extractLsb' 5 5))
  else if w &&& 0xFFFFFC1F#32 = 0xD63F0000#32 then some (.blr (w.extractLsb' 5 5))
  else if w &&& 0x9F800000#32 = 0x92800000#32 then
    some (.movWide (w.extractLsb' 29 2) (w.extractLsb' 0 5) (w.extractLsb' 5 16) (w.extractLsb' 21 2))
  else if w &&& 0x9F800000#32 = 0x91000000#32 then
    some (.addSubImm (w.getLsbD 30) (w.getLsbD 29) (w.getLsbD 22) (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 10 12))
  else if w &&& 0x9F200000#32 = 0x8B000000#32 then
    some (.addSubReg (w.getLsbD 30) (w.getLsbD 29) (w.extractLsb' 22 2) (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 16 5)
      (w.extractLsb' 10 6))
  else if w &&& 0xFFE0FC00#32 = 0x8B206000#32 then some (.addExt (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 16 5))
  else if w &&& 0x9F200000#32 = 0x8A000000#32 then
    some (.logicReg (w.extractLsb' 29 2) (w.extractLsb' 22 2) (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 16 5) (w.extractLsb' 10 6))
  else if w &&& 0x9F800000#32 = 0x92000000#32 then
    some (.logicImm (w.extractLsb' 29 2) (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 10 13))
  else if w &&& 0xFFE00000#32 = 0x9B000000#32 then
    some (.mulAdd (w.getLsbD 15) (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 16 5) (w.extractLsb' 10 5))
  else if w &&& 0xFFE0FC00#32 = 0x9B407C00#32 then some (.smulh (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 16 5))
  else if w &&& 0xFFE0FC00#32 = 0x9AC00C00#32 then some (.sdiv (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 16 5))
  else if w &&& 0xBFC00000#32 = 0x93400000#32 then
    some (.bitfield (!w.getLsbD 30) (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 16 6) (w.extractLsb' 10 6))
  else if w &&& 0xFFE00000#32 = 0x93C00000#32 then some (.extr (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 16 5) (w.extractLsb' 10 6))
  else if w &&& 0xFFFFFC00#32 = 0x9E670000#32 then some (.fmovDX (w.extractLsb' 0 5) (w.extractLsb' 5 5))
  else if w &&& 0xFFFFFC00#32 = 0x9E660000#32 then some (.fmovXD (w.extractLsb' 0 5) (w.extractLsb' 5 5))
  else if w &&& 0xFFFFFC00#32 = 0x1E604000#32 then some (.fmovDD (w.extractLsb' 0 5) (w.extractLsb' 5 5))
  else if w &&& 0xFFFFFC00#32 = 0x1E614000#32 then some (.fneg (w.extractLsb' 0 5) (w.extractLsb' 5 5))
  else if w &&& 0xFFFFFC00#32 = 0x1E61C000#32 then some (.fsqrt (w.extractLsb' 0 5) (w.extractLsb' 5 5))
  else if w &&& 0xFFFFFC00#32 = 0x9E780000#32 then some (.fcvtzs (w.extractLsb' 0 5) (w.extractLsb' 5 5))
  else if w &&& 0xFFFFFC00#32 = 0x9E620000#32 then some (.scvtf (w.extractLsb' 0 5) (w.extractLsb' 5 5))
  else if w &&& 0xFFE0FC1F#32 = 0x1E602000#32 then some (.fcmp (w.extractLsb' 5 5) (w.extractLsb' 16 5))
  else if w &&& 0xFFE00C00#32 = 0x1E600800#32 then
    some (.fpBin (w.extractLsb' 12 4) (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 16 5))
  else if w &&& 0xFFE00C00#32 = 0x9A800400#32 then some (.csinc (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 16 5) (w.extractLsb' 12 4))
  else if w &&& 0x7C000000#32 = 0x14000000#32 then
    some (.branch (w.getLsbD 31) (w.extractLsb' 0 26))
  else if w &&& 0xFF000010#32 = 0x54000000#32 then
    some (.bcond (w.extractLsb' 0 4) (w.extractLsb' 5 19))
  else if w &&& 0xFB800000#32 = 0xF9000000#32 then
    some (.ldStImm (w.getLsbD 22) (w.getLsbD 26) (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 10 12))
  else if w &&& 0xFBA00C00#32 = 0xF8000000#32 then
    some (.ldStUnscaled (w.getLsbD 22) (w.getLsbD 26) (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 12 9))
  else if w &&& 0xFBA0FC00#32 = 0xF8206800#32 then
    some (.ldStReg (w.getLsbD 22) (w.getLsbD 26) (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 16 5))
  else if w &&& 0x3FE0FC00#32 = 0x38606800#32 then
    some (.ldrRegNarrow (w.extractLsb' 30 2) (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 16 5))
  else if w &&& 0xFFFFFC00#32 = 0xDAC00C00#32 then some (.rev true (w.extractLsb' 0 5) (w.extractLsb' 5 5))
  else if w &&& 0xFFFFFC00#32 = 0x5AC00800#32 then some (.rev false (w.extractLsb' 0 5) (w.extractLsb' 5 5))
  else if w &&& 0xFE000000#32 = 0xA8000000#32 then
    some (.pair (w.getLsbD 22) (w.extractLsb' 23 2) (w.extractLsb' 0 5) (w.extractLsb' 10 5)
      (w.extractLsb' 5 5) (w.extractLsb' 15 7))
  else if w &&& 0x1F000000#32 = 0x10000000#32 then
    some (.adr (w.getLsbD 31) (w.extractLsb' 0 5) (w.extractLsb' 29 2) (w.extractLsb' 5 19))
  else if w &&& 0xFE000000#32 = 0xB4000000#32 then
    some (.cbz (w.getLsbD 24) (w.extractLsb' 0 5) (w.extractLsb' 5 19))
  else if w &&& 0x7E000000#32 = 0x36000000#32 then
    some (.tbz (w.getLsbD 24) (w.extractLsb' 0 5) (w.extractLsb' 31 1 ++ w.extractLsb' 19 5)
      (w.extractLsb' 5 14))
  else none

/-- Intended A64 condition code of each selector condition (Arm ARM C1.2.4): `EQ`=0, `NE`=1,
`HS`=2, `LO`=3, `VS`=6, `VC`=7, `HI`=8, `LS`=9, `GE`=10, `LT`=11, `GT`=12, `LE`=13. `MulOvf`
is tested as `NE` after `smulh`/`cmp ..., asr #63`; `Unord`/`Ord` are `VS`/`VC` after `fcmp`. -/
def condBits : mach.Cond → BitVec 4
  | .Eq => 0 | .Ne => 1 | .Uge => 2 | .Ult => 3 | .Ovf => 6 | .NoOvf => 7 | .Ugt => 8
  | .Ule => 9 | .Ge => 10 | .Lt => 11 | .Gt => 12 | .Le => 13 | .MulOvf => 1 | .Unord => 6
  | .Ord => 7

/-- Intended `opcode` field of the FP data-processing (2 source) instructions. -/
def fpOpcode : mach.FloatBin → BitVec 4
  | .Mul => 0 | .Div => 1 | .Add => 2 | .Sub => 3

theorem cond_code_spec (c : mach.Cond) :
    encode.aarch64.cond_code c = ok ⟨(condBits c).setWidth 32⟩ := by
  cases c <;> rfl

/-- Decoding a word from its fixed bits `w &&& M = P`: the decoder cascade is resolved once,
on an abstract word (`hdec`, by `decode_with`), then instantiated. -/
theorem decode_fixed {M P : BitVec 32} {f : BitVec 32 → Option Inst}
    (hdec : ∀ w, w &&& M = P → decodeA64 w = f w) {w : BitVec 32} (hw : w &&& M = P) :
    decodeA64 w = f w := hdec w hw

/-- Fields of a decoded word: equal constructor arguments, bit by bit. -/
macro "fields" : tactic => `(tactic| (
  simp only [Option.some.injEq, Inst.movWide.injEq, Inst.addSubImm.injEq, Inst.addSubReg.injEq,
    Inst.addExt.injEq, Inst.logicReg.injEq, Inst.logicImm.injEq, Inst.mulAdd.injEq,
    Inst.smulh.injEq, Inst.sdiv.injEq, Inst.bitfield.injEq, Inst.extr.injEq, Inst.fmovDX.injEq,
    Inst.fmovXD.injEq, Inst.fmovDD.injEq, Inst.fneg.injEq, Inst.fsqrt.injEq, Inst.fcvtzs.injEq,
    Inst.scvtf.injEq, Inst.fcmp.injEq, Inst.fpBin.injEq, Inst.csinc.injEq, Inst.branch.injEq,
    Inst.bcond.injEq, Inst.br.injEq, Inst.blr.injEq, Inst.ldStImm.injEq,
    Inst.ldStUnscaled.injEq, Inst.ldStReg.injEq, Inst.ldrRegNarrow.injEq, Inst.rev.injEq,
    Inst.adr.injEq, Inst.pair.injEq, and_true, true_and]
  try simp only [fpOpcode]
  repeat' constructor
  all_goals first
    | rfl
    | bitblast
    | simp [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_setWidth]))

/-- Prove `∃ w, ctor args = ok w ∧ decodeA64 w.bv = some inst` for an instruction-word
constructor whose definition has been unfolded, given its fixed-bit mask/pattern. -/
macro "word_spec " M:term ", " P:term : tactic => `(tactic| (
  simp (disch := decide) only [encode.aarch64.r, cond_code_spec, ushl_lit, ushr_lit, lift,
    bind_ok, IScalar.hcast, UScalar.cast, Bool.false_eq_true, ite_true, ite_false, u32_div8,
    i32_div8,
    encode.aarch64.XZR, encode.aarch64.logic_reg]
  refine ⟨_, rfl, ?_⟩
  refine (decode_fixed (M := $M) (P := $P) (fun w hM => by
    unfold decodeA64; decode_with hM; rfl) ?_).trans ?_
  · bitblast
  · fields))

/-! ## Instruction words -/

theorem movz_spec (d : Std.U8) (imm hw : Std.U32) (hhw : hw.val < 4) :
    ∃ w, encode.aarch64.movz d imm hw = ok w ∧
      decodeA64 w.bv = some (.movWide 2 (d.bv.setWidth 5) (imm.bv.setWidth 16)
        (hw.bv.setWidth 2)) := by
  obtain ⟨hw, rfl⟩ := u32_narrow hw 2 hhw (by decide)
  unfold encode.aarch64.movz
  word_spec 0xFF800000#32, 0xD2800000#32

theorem movn_spec (d : Std.U8) (imm hw : Std.U32) (hhw : hw.val < 4) :
    ∃ w, encode.aarch64.movn d imm hw = ok w ∧
      decodeA64 w.bv = some (.movWide 0 (d.bv.setWidth 5) (imm.bv.setWidth 16)
        (hw.bv.setWidth 2)) := by
  obtain ⟨hw, rfl⟩ := u32_narrow hw 2 hhw (by decide)
  unfold encode.aarch64.movn
  word_spec 0xFF800000#32, 0x92800000#32

theorem movk_spec (d : Std.U8) (imm hw : Std.U32) (hhw : hw.val < 4) :
    ∃ w, encode.aarch64.movk d imm hw = ok w ∧
      decodeA64 w.bv = some (.movWide 3 (d.bv.setWidth 5) (imm.bv.setWidth 16)
        (hw.bv.setWidth 2)) := by
  obtain ⟨hw, rfl⟩ := u32_narrow hw 2 hhw (by decide)
  unfold encode.aarch64.movk
  word_spec 0xFF800000#32, 0xF2800000#32

/-- `add`/`adds`/`sub`/`subs Xd|SP, Xn|SP, #imm12{, lsl #12}`. -/
theorem addsub_imm_spec (sub flags : Bool) (d n : Std.U8) (imm12 : Std.U32) (lsl12 : Bool) :
    ∃ w, encode.aarch64.addsub_imm sub flags d n imm12 lsl12 = ok w ∧
      decodeA64 w.bv = some (.addSubImm sub flags lsl12 (d.bv.setWidth 5) (n.bv.setWidth 5)
        (imm12.bv.setWidth 12)) := by
  unfold encode.aarch64.addsub_imm
  cases sub <;> cases flags <;> cases lsl12
  · word_spec 0xFFC00000#32, 0x91000000#32
  · word_spec 0xFFC00000#32, 0x91400000#32
  · word_spec 0xFFC00000#32, 0xB1000000#32
  · word_spec 0xFFC00000#32, 0xB1400000#32
  · word_spec 0xFFC00000#32, 0xD1000000#32
  · word_spec 0xFFC00000#32, 0xD1400000#32
  · word_spec 0xFFC00000#32, 0xF1000000#32
  · word_spec 0xFFC00000#32, 0xF1400000#32

/-- Shifted-register `add`/`adds`/`sub`/`subs` (`shift < 4`). -/
theorem addsub_reg_spec (sub flags : Bool) (d n m : Std.U8) (shift amount : Std.U32)
    (hs : shift.val < 4) :
    ∃ w, encode.aarch64.addsub_reg sub flags d n m shift amount = ok w ∧
      decodeA64 w.bv = some (.addSubReg sub flags (shift.bv.setWidth 2) (d.bv.setWidth 5)
        (n.bv.setWidth 5) (m.bv.setWidth 5) (amount.bv.setWidth 6)) := by
  obtain ⟨shift, rfl⟩ := u32_narrow shift 2 hs (by decide)
  unfold encode.aarch64.addsub_reg
  cases sub <;> cases flags
  · word_spec 0xFF200000#32, 0x8B000000#32
  · word_spec 0xFF200000#32, 0xAB000000#32
  · word_spec 0xFF200000#32, 0xCB000000#32
  · word_spec 0xFF200000#32, 0xEB000000#32

theorem add_ext_spec (d n m : Std.U8) :
    ∃ w, encode.aarch64.add_ext d n m = ok w ∧
      decodeA64 w.bv = some (.addExt (d.bv.setWidth 5) (n.bv.setWidth 5) (m.bv.setWidth 5)) := by
  unfold encode.aarch64.add_ext
  word_spec 0xFFE0FC00#32, 0x8B206000#32

/-- `and`/`orr`/`eor`/`ands Xd, Xn, Xm` (`opc < 4`, no shift). -/
theorem logic_reg_spec (opc : Std.U32) (d n m : Std.U8) (ho : opc.val < 4) :
    ∃ w, encode.aarch64.logic_reg opc d n m = ok w ∧
      decodeA64 w.bv = some (.logicReg (opc.bv.setWidth 2) 0 (d.bv.setWidth 5)
        (n.bv.setWidth 5) (m.bv.setWidth 5) 0) := by
  obtain ⟨opc, rfl⟩ := u32_narrow opc 2 ho (by decide)
  unfold encode.aarch64.logic_reg
  word_spec 0x9FE0FC00#32, 0x8A000000#32

/-- `mov Xd, Xm` is `orr Xd, xzr, Xm`. -/
theorem mov_reg_spec (d m : Std.U8) :
    ∃ w, encode.aarch64.mov_reg d m = ok w ∧
      decodeA64 w.bv = some (.logicReg 1 0 (d.bv.setWidth 5) 31 (m.bv.setWidth 5) 0) := by
  unfold encode.aarch64.mov_reg
  word_spec 0xFFE0FFE0#32, 0xAA0003E0#32

/-- Logical immediate with a 13-bit `N:immr:imms` bitmask (`opc < 4`). -/
theorem logic_imm_spec (opc : Std.U32) (d n : Std.U8) (bitmask : Std.U32) (ho : opc.val < 4)
    (hm : bitmask.val < 2 ^ 13) :
    ∃ w, encode.aarch64.logic_imm_enc opc d n bitmask = ok w ∧
      decodeA64 w.bv = some (.logicImm (opc.bv.setWidth 2) (d.bv.setWidth 5) (n.bv.setWidth 5)
        (bitmask.bv.setWidth 13)) := by
  obtain ⟨opc, rfl⟩ := u32_narrow opc 2 ho (by decide)
  obtain ⟨bitmask, rfl⟩ := u32_narrow bitmask 13 hm (by decide)
  unfold encode.aarch64.logic_imm_enc
  word_spec 0x9F800000#32, 0x92000000#32

theorem madd_spec (d n m a : Std.U8) :
    ∃ w, encode.aarch64.madd d n m a = ok w ∧
      decodeA64 w.bv = some (.mulAdd false (d.bv.setWidth 5) (n.bv.setWidth 5)
        (m.bv.setWidth 5) (a.bv.setWidth 5)) := by
  unfold encode.aarch64.madd
  word_spec 0xFFE08000#32, 0x9B000000#32

theorem msub_spec (d n m a : Std.U8) :
    ∃ w, encode.aarch64.msub d n m a = ok w ∧
      decodeA64 w.bv = some (.mulAdd true (d.bv.setWidth 5) (n.bv.setWidth 5)
        (m.bv.setWidth 5) (a.bv.setWidth 5)) := by
  unfold encode.aarch64.msub
  word_spec 0xFFE08000#32, 0x9B008000#32

theorem smulh_spec (d n m : Std.U8) :
    ∃ w, encode.aarch64.smulh d n m = ok w ∧
      decodeA64 w.bv = some (.smulh (d.bv.setWidth 5) (n.bv.setWidth 5) (m.bv.setWidth 5)) := by
  unfold encode.aarch64.smulh
  word_spec 0xFFE0FC00#32, 0x9B407C00#32

theorem sdiv_spec (d n m : Std.U8) :
    ∃ w, encode.aarch64.sdiv d n m = ok w ∧
      decodeA64 w.bv = some (.sdiv (d.bv.setWidth 5) (n.bv.setWidth 5) (m.bv.setWidth 5)) := by
  unfold encode.aarch64.sdiv
  word_spec 0xFFE0FC00#32, 0x9AC00C00#32

/-- `ubfm` (the `lsl #s` / `lsr #s` immediate aliases). -/
theorem ubfm_spec (d n : Std.U8) (immr imms : Std.U32) :
    ∃ w, encode.aarch64.ubfm d n immr imms = ok w ∧
      decodeA64 w.bv = some (.bitfield false (d.bv.setWidth 5) (n.bv.setWidth 5)
        (immr.bv.setWidth 6) (imms.bv.setWidth 6)) := by
  unfold encode.aarch64.ubfm
  word_spec 0xFFC00000#32, 0xD3400000#32

/-- `sbfm` (the `asr #s` immediate alias). -/
theorem sbfm_spec (d n : Std.U8) (immr imms : Std.U32) :
    ∃ w, encode.aarch64.sbfm d n immr imms = ok w ∧
      decodeA64 w.bv = some (.bitfield true (d.bv.setWidth 5) (n.bv.setWidth 5)
        (immr.bv.setWidth 6) (imms.bv.setWidth 6)) := by
  unfold encode.aarch64.sbfm
  word_spec 0xFFC00000#32, 0x93400000#32

theorem ror_imm_spec (d n amt : Std.U8) :
    ∃ w, encode.aarch64.ror_imm d n amt = ok w ∧
      decodeA64 w.bv = some (.extr (d.bv.setWidth 5) (n.bv.setWidth 5) (n.bv.setWidth 5)
        (amt.bv.setWidth 6)) := by
  unfold encode.aarch64.ror_imm
  word_spec 0xFFE00000#32, 0x93C00000#32

theorem fmov_d_x_spec (d n : Std.U8) :
    ∃ w, encode.aarch64.fmov_d_x d n = ok w ∧
      decodeA64 w.bv = some (.fmovDX (d.bv.setWidth 5) (n.bv.setWidth 5)) := by
  unfold encode.aarch64.fmov_d_x
  word_spec 0xFFFFFC00#32, 0x9E670000#32

theorem fmov_x_d_spec (d n : Std.U8) :
    ∃ w, encode.aarch64.fmov_x_d d n = ok w ∧
      decodeA64 w.bv = some (.fmovXD (d.bv.setWidth 5) (n.bv.setWidth 5)) := by
  unfold encode.aarch64.fmov_x_d
  word_spec 0xFFFFFC00#32, 0x9E660000#32

theorem fmov_d_d_spec (d n : Std.U8) :
    ∃ w, encode.aarch64.fmov_d_d d n = ok w ∧
      decodeA64 w.bv = some (.fmovDD (d.bv.setWidth 5) (n.bv.setWidth 5)) := by
  unfold encode.aarch64.fmov_d_d
  word_spec 0xFFFFFC00#32, 0x1E604000#32

theorem fneg_spec (d n : Std.U8) :
    ∃ w, encode.aarch64.fneg d n = ok w ∧
      decodeA64 w.bv = some (.fneg (d.bv.setWidth 5) (n.bv.setWidth 5)) := by
  unfold encode.aarch64.fneg
  word_spec 0xFFFFFC00#32, 0x1E614000#32

theorem fsqrt_spec (d n : Std.U8) :
    ∃ w, encode.aarch64.fsqrt d n = ok w ∧
      decodeA64 w.bv = some (.fsqrt (d.bv.setWidth 5) (n.bv.setWidth 5)) := by
  unfold encode.aarch64.fsqrt
  word_spec 0xFFFFFC00#32, 0x1E61C000#32

theorem fcvtzs_spec (d n : Std.U8) :
    ∃ w, encode.aarch64.fcvtzs d n = ok w ∧
      decodeA64 w.bv = some (.fcvtzs (d.bv.setWidth 5) (n.bv.setWidth 5)) := by
  unfold encode.aarch64.fcvtzs
  word_spec 0xFFFFFC00#32, 0x9E780000#32

theorem scvtf_spec (d n : Std.U8) :
    ∃ w, encode.aarch64.scvtf d n = ok w ∧
      decodeA64 w.bv = some (.scvtf (d.bv.setWidth 5) (n.bv.setWidth 5)) := by
  unfold encode.aarch64.scvtf
  word_spec 0xFFFFFC00#32, 0x9E620000#32

theorem fcmp_spec (n m : Std.U8) :
    ∃ w, encode.aarch64.fcmp n m = ok w ∧
      decodeA64 w.bv = some (.fcmp (n.bv.setWidth 5) (m.bv.setWidth 5)) := by
  unfold encode.aarch64.fcmp
  word_spec 0xFFE0FC1F#32, 0x1E602000#32

theorem fp_dp2_spec (op : mach.FloatBin) (d n m : Std.U8) :
    ∃ w, encode.aarch64.fp_dp2 op d n m = ok w ∧
      decodeA64 w.bv = some (.fpBin (fpOpcode op) (d.bv.setWidth 5) (n.bv.setWidth 5)
        (m.bv.setWidth 5)) := by
  unfold encode.aarch64.fp_dp2
  cases op
  · word_spec 0xFFE0FC00#32, 0x1E602800#32
  · word_spec 0xFFE0FC00#32, 0x1E603800#32
  · word_spec 0xFFE0FC00#32, 0x1E600800#32
  · word_spec 0xFFE0FC00#32, 0x1E601800#32

theorem b_spec (off : Std.I32) :
    ∃ w, encode.aarch64.b off = ok w ∧
      decodeA64 w.bv = some (.branch false (off.bv.setWidth 26)) := by
  unfold encode.aarch64.b
  word_spec 0xFC000000#32, 0x14000000#32

theorem bl_spec (off : Std.I32) :
    ∃ w, encode.aarch64.bl off = ok w ∧
      decodeA64 w.bv = some (.branch true (off.bv.setWidth 26)) := by
  unfold encode.aarch64.bl
  word_spec 0xFC000000#32, 0x94000000#32

theorem br_spec (n : Std.U8) :
    ∃ w, encode.aarch64.br n = ok w ∧ decodeA64 w.bv = some (.br (n.bv.setWidth 5)) := by
  unfold encode.aarch64.br
  word_spec 0xFFFFFC1F#32, 0xD61F0000#32

theorem blr_spec (n : Std.U8) :
    ∃ w, encode.aarch64.blr n = ok w ∧ decodeA64 w.bv = some (.blr (n.bv.setWidth 5)) := by
  unfold encode.aarch64.blr
  word_spec 0xFFFFFC1F#32, 0xD63F0000#32

theorem ret_spec : decodeA64 encode.aarch64.RET.bv = some .ret := by
  simp only [encode.aarch64.RET]; decide

theorem brk0_spec : decodeA64 encode.aarch64.BRK0.bv = some .brk0 := by
  simp only [encode.aarch64.BRK0]; decide

theorem nop_spec : decodeA64 encode.aarch64.NOP.bv = some .nop := by
  simp only [encode.aarch64.NOP]; decide

/-- `ldr Xt, [Xn|SP, #off]` (scaled unsigned offset: `imm12 = off / 8`). -/
theorem ldr_uimm_spec (t n : Std.U8) (off : Std.U32) :
    ∃ w, encode.aarch64.ldr_uimm t n off = ok w ∧
      decodeA64 w.bv = some (.ldStImm true false (t.bv.setWidth 5) (n.bv.setWidth 5)
        ((off.bv >>> 3).setWidth 12)) := by
  unfold encode.aarch64.ldr_uimm
  word_spec 0xFFC00000#32, 0xF9400000#32

theorem str_uimm_spec (t n : Std.U8) (off : Std.U32) :
    ∃ w, encode.aarch64.str_uimm t n off = ok w ∧
      decodeA64 w.bv = some (.ldStImm false false (t.bv.setWidth 5) (n.bv.setWidth 5)
        ((off.bv >>> 3).setWidth 12)) := by
  unfold encode.aarch64.str_uimm
  word_spec 0xFFC00000#32, 0xF9000000#32

theorem ldr_d_uimm_spec (t n : Std.U8) (off : Std.U32) :
    ∃ w, encode.aarch64.ldr_d_uimm t n off = ok w ∧
      decodeA64 w.bv = some (.ldStImm true true (t.bv.setWidth 5) (n.bv.setWidth 5)
        ((off.bv >>> 3).setWidth 12)) := by
  unfold encode.aarch64.ldr_d_uimm
  word_spec 0xFFC00000#32, 0xFD400000#32

theorem str_d_uimm_spec (t n : Std.U8) (off : Std.U32) :
    ∃ w, encode.aarch64.str_d_uimm t n off = ok w ∧
      decodeA64 w.bv = some (.ldStImm false true (t.bv.setWidth 5) (n.bv.setWidth 5)
        ((off.bv >>> 3).setWidth 12)) := by
  unfold encode.aarch64.str_d_uimm
  word_spec 0xFFC00000#32, 0xFD000000#32

/-- `ldur Xt, [Xn|SP, #simm9]` (base + unscaled signed offset). -/
theorem ldur_spec (t n : Std.U8) (off : Std.I32) :
    ∃ w, encode.aarch64.ldur t n off = ok w ∧
      decodeA64 w.bv = some (.ldStUnscaled true false (t.bv.setWidth 5) (n.bv.setWidth 5)
        (off.bv.setWidth 9)) := by
  unfold encode.aarch64.ldur
  word_spec 0xFFE00C00#32, 0xF8400000#32

theorem stur_spec (t n : Std.U8) (off : Std.I32) :
    ∃ w, encode.aarch64.stur t n off = ok w ∧
      decodeA64 w.bv = some (.ldStUnscaled false false (t.bv.setWidth 5) (n.bv.setWidth 5)
        (off.bv.setWidth 9)) := by
  unfold encode.aarch64.stur
  word_spec 0xFFE00C00#32, 0xF8000000#32

theorem ldur_d_spec (t n : Std.U8) (off : Std.I32) :
    ∃ w, encode.aarch64.ldur_d t n off = ok w ∧
      decodeA64 w.bv = some (.ldStUnscaled true true (t.bv.setWidth 5) (n.bv.setWidth 5)
        (off.bv.setWidth 9)) := by
  unfold encode.aarch64.ldur_d
  word_spec 0xFFE00C00#32, 0xFC400000#32

theorem stur_d_spec (t n : Std.U8) (off : Std.I32) :
    ∃ w, encode.aarch64.stur_d t n off = ok w ∧
      decodeA64 w.bv = some (.ldStUnscaled false true (t.bv.setWidth 5) (n.bv.setWidth 5)
        (off.bv.setWidth 9)) := by
  unfold encode.aarch64.stur_d
  word_spec 0xFFE00C00#32, 0xFC000000#32

theorem ldr_reg_spec (t n m : Std.U8) :
    ∃ w, encode.aarch64.ldr_reg t n m = ok w ∧
      decodeA64 w.bv = some (.ldStReg true false (t.bv.setWidth 5) (n.bv.setWidth 5)
        (m.bv.setWidth 5)) := by
  unfold encode.aarch64.ldr_reg
  word_spec 0xFFE0FC00#32, 0xF8606800#32

theorem str_reg_spec (t n m : Std.U8) :
    ∃ w, encode.aarch64.str_reg t n m = ok w ∧
      decodeA64 w.bv = some (.ldStReg false false (t.bv.setWidth 5) (n.bv.setWidth 5)
        (m.bv.setWidth 5)) := by
  unfold encode.aarch64.str_reg
  word_spec 0xFFE0FC00#32, 0xF8206800#32

theorem ldr_d_reg_spec (t n m : Std.U8) :
    ∃ w, encode.aarch64.ldr_d_reg t n m = ok w ∧
      decodeA64 w.bv = some (.ldStReg true true (t.bv.setWidth 5) (n.bv.setWidth 5)
        (m.bv.setWidth 5)) := by
  unfold encode.aarch64.ldr_d_reg
  word_spec 0xFFE0FC00#32, 0xFC606800#32

theorem str_d_reg_spec (t n m : Std.U8) :
    ∃ w, encode.aarch64.str_d_reg t n m = ok w ∧
      decodeA64 w.bv = some (.ldStReg false true (t.bv.setWidth 5) (n.bv.setWidth 5)
        (m.bv.setWidth 5)) := by
  unfold encode.aarch64.str_d_reg
  word_spec 0xFFE0FC00#32, 0xFC206800#32

theorem rev_spec (d n : Std.U8) (wide : Bool) :
    ∃ w, encode.aarch64.rev d n wide = ok w ∧
      decodeA64 w.bv = some (.rev wide (d.bv.setWidth 5) (n.bv.setWidth 5)) := by
  unfold encode.aarch64.rev
  cases wide
  · word_spec 0xFFFFFC00#32, 0x5AC00800#32
  · word_spec 0xFFFFFC00#32, 0xDAC00C00#32

theorem adr_spec (d : Std.U8) (off : Std.I32) :
    ∃ w, encode.aarch64.adr d off = ok w ∧
      decodeA64 w.bv = some (.adr false (d.bv.setWidth 5) (off.bv.setWidth 2)
        ((off.bv >>> 2).setWidth 19)) := by
  unfold encode.aarch64.adr
  word_spec 0x9F000000#32, 0x10000000#32

theorem adrp_spec (d : Std.U8) (pages : Std.I32) :
    ∃ w, encode.aarch64.adrp d pages = ok w ∧
      decodeA64 w.bv = some (.adr true (d.bv.setWidth 5) (pages.bv.setWidth 2)
        ((pages.bv >>> 2).setWidth 19)) := by
  unfold encode.aarch64.adrp
  word_spec 0x9F000000#32, 0x90000000#32

/-- `b.cond`: the condition field is the intended Arm condition of `c`. -/
theorem b_cond_spec (c : mach.Cond) (off : Std.I32) :
    ∃ w, encode.aarch64.b_cond c off = ok w ∧
      decodeA64 w.bv = some (.bcond (condBits c) (off.bv.setWidth 19)) := by
  unfold encode.aarch64.b_cond
  word_spec 0xFF000010#32, 0x54000000#32

/-- `cset Xd, c` = `csinc Xd, xzr, xzr, invert(c)`. -/
theorem cset_spec (d : Std.U8) (c : mach.Cond) :
    ∃ w, encode.aarch64.cset d c = ok w ∧
      decodeA64 w.bv = some (.csinc (d.bv.setWidth 5) 31 31 (condBits c ^^^ 1)) := by
  unfold encode.aarch64.cset
  word_spec 0xFFFF0FE0#32, 0x9A9F07E0#32

/-- `stp t1, t2, [n, #off]!` (pre-index; `imm7 = off / 8`, truncating). -/
theorem stp_pre_spec (t1 t2 n : Std.U8) (off : Std.I32) :
    ∃ w, encode.aarch64.stp_pre t1 t2 n off = ok w ∧
      decodeA64 w.bv = some (.pair false 3 (t1.bv.setWidth 5) (t2.bv.setWidth 5)
        (n.bv.setWidth 5) ((off.bv.sdiv 8#32).setWidth 7)) := by
  unfold encode.aarch64.stp_pre
  word_spec 0xFFC00000#32, 0xA9800000#32

/-- `stp t1, t2, [n, #off]` (signed offset). -/
theorem stp_off_spec (t1 t2 n : Std.U8) (off : Std.I32) :
    ∃ w, encode.aarch64.stp_off t1 t2 n off = ok w ∧
      decodeA64 w.bv = some (.pair false 2 (t1.bv.setWidth 5) (t2.bv.setWidth 5)
        (n.bv.setWidth 5) ((off.bv.sdiv 8#32).setWidth 7)) := by
  unfold encode.aarch64.stp_off
  word_spec 0xFFC00000#32, 0xA9000000#32

/-- `ldp t1, t2, [n], #off` (post-index). -/
theorem ldp_post_spec (t1 t2 n : Std.U8) (off : Std.I32) :
    ∃ w, encode.aarch64.ldp_post t1 t2 n off = ok w ∧
      decodeA64 w.bv = some (.pair true 1 (t1.bv.setWidth 5) (t2.bv.setWidth 5)
        (n.bv.setWidth 5) ((off.bv.sdiv 8#32).setWidth 7)) := by
  unfold encode.aarch64.ldp_post
  word_spec 0xFFC00000#32, 0xA8C00000#32

/-- `ldp t1, t2, [n, #off]` (signed offset). -/
theorem ldp_off_spec (t1 t2 n : Std.U8) (off : Std.I32) :
    ∃ w, encode.aarch64.ldp_off t1 t2 n off = ok w ∧
      decodeA64 w.bv = some (.pair true 2 (t1.bv.setWidth 5) (t2.bv.setWidth 5)
        (n.bv.setWidth 5) ((off.bv.sdiv 8#32).setWidth 7)) := by
  unfold encode.aarch64.ldp_off
  word_spec 0xFFC00000#32, 0xA9400000#32

end BeamcProofs.A64
