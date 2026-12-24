/-
x86-64 encoder correctness, proved against the Aeneas model of
`beamc_core::encode::x86_64::X86Emitter` (`proofs/BeamcCore/Encode/Funs.lean`).

* `decodeX86` is an independent byte-level decoder (legacy prefix, REX, one/two-byte opcode,
  ModR/M, SIB, disp8/disp32, immediate) for the instruction forms `beamc` emits, written from
  the Intel SDM vol. 2 encoding rules.
* `Emits m e bs`: the emitter action `m` never fails on `e` and appends exactly the bytes `bs`.
* For each emitter method, the appended bytes have the exact expected length and decode to the
  intended instruction (opcode, REX.W, register / memory operands, immediate) and nothing else.
-/
import BeamcCore.Encode.Funs
import BeamcCore.Abi.Funs
import BeamcProofs.ScalarEval
import BeamcProofs.BitDecode
import BeamcProofs.EmitCommon

open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace BeamcProofs.X86

open beamc_core BeamcProofs

abbrev Em := encode.x86_64.X86Emitter

/-! ## Decoder -/

/-- Register-direct or memory operand of a ModR/M byte (REX.B / REX.R applied). -/
inductive RM where
  | reg (r : BitVec 4)
  /-- `[base + disp]` (disp8 is sign-extended; SIB only as the no-index form). -/
  | mem (base : BitVec 4) (disp : BitVec 32)
  /-- `[base + index + disp]` (a SIB byte with scale 1 and an index; `MachOp::LoadIdx`). -/
  | memIdx (base index : BitVec 4) (disp : BitVec 32)
  /-- `[base + 4*index + disp]` (a SIB byte with scale 4, `SS = 10`; the jump-table load of
  `emit_jump_table`). -/
  | memIdx4 (base index : BitVec 4) (disp : BitVec 32)
  /-- `[rip + disp32]`. -/
  | rip (disp : BitVec 32)
  deriving DecidableEq

/-- A decoded instruction: mandatory/legacy prefix (`0` if none), `REX.W`, opcode bytes, the
ModR/M `reg` field (or the `+r` register of `B8+r`-style opcodes) with `REX.R`/`REX.B`, the
`r/m` operand, and the immediate / displacement-to-target bytes (little endian). -/
structure Inst where
  pfx : BitVec 8
  w : Bool
  op : List (BitVec 8)
  reg : BitVec 4
  rm : Option RM
  imm : List (BitVec 8)
  deriving DecidableEq

/-- Operand layout of an opcode. -/
inductive Kind where
  /-- ModR/M follows, then an immediate of `imm` bytes. -/
  | modrm (imm : Nat)
  /-- Register in the low 3 opcode bits (`+r`), then an immediate of `imm` bytes. -/
  | plusR (imm : Nat)
  /-- No operand byte; immediate / rel of `imm` bytes. -/
  | plain (imm : Nat)
  deriving DecidableEq

/-- Opcode table (SDM vol. 2, appendix A) restricted to what `beamc` emits. -/
def kind (w : Bool) : List (BitVec 8) → Option Kind
  | [b] =>
    if b &&& 0xF8#8 = 0xB8#8 then some (.plusR (if w then 8 else 4))
    else if b &&& 0xF0#8 = 0x50#8 then some (.plusR 0)
    else if b &&& 0xFF#8 = 0x01#8 ∨ b &&& 0xFF#8 = 0x09#8 ∨ b &&& 0xFF#8 = 0x21#8 ∨
        b &&& 0xFF#8 = 0x29#8 ∨ b &&& 0xFF#8 = 0x31#8 ∨ b &&& 0xFF#8 = 0x39#8 ∨
        b &&& 0xFF#8 = 0x85#8 ∨
        b &&& 0xFF#8 = 0x89#8 ∨ b &&& 0xFF#8 = 0x8B#8 ∨ b &&& 0xFF#8 = 0x8D#8 ∨
        b &&& 0xFF#8 = 0xF7#8 ∨ b &&& 0xFF#8 = 0xFF#8 ∨ b &&& 0xFF#8 = 0x63#8 then
      some (.modrm 0)
    else if b &&& 0xFF#8 = 0x83#8 ∨ b &&& 0xFF#8 = 0xC1#8 then some (.modrm 1)
    else if b &&& 0xFF#8 = 0x81#8 ∨ b &&& 0xFF#8 = 0x69#8 ∨ b &&& 0xFF#8 = 0xC7#8 then
      some (.modrm 4)
    else if b &&& 0xFF#8 = 0x99#8 ∨ b &&& 0xFF#8 = 0xC3#8 then some (.plain 0)
    else if b &&& 0xFF#8 = 0xE8#8 ∨ b &&& 0xFF#8 = 0xE9#8 then some (.plain 4)
    else if b &&& 0xFF#8 = 0xEB#8 ∨ b &&& 0xF0#8 = 0x70#8 then some (.plain 1)
    else none
  | [_, b] =>
    if b &&& 0xF0#8 = 0x80#8 then some (.plain 4)
    else if b &&& 0xF0#8 = 0x90#8 then some (.modrm 0)
    else if b &&& 0xF8#8 = 0xC8#8 then some (.plusR 0)
    else if b &&& 0xFF#8 = 0x0B#8 then some (.plain 0)
    else if b &&& 0xFF#8 = 0x73#8 then some (.modrm 1)
    else if b &&& 0xFF#8 = 0xAF#8 ∨ b &&& 0xFF#8 = 0xB6#8 ∨ b &&& 0xFF#8 = 0xB7#8 ∨
        b &&& 0xFF#8 = 0x28#8 ∨ b &&& 0xFF#8 = 0x57#8 ∨ b &&& 0xFF#8 = 0x10#8 ∨
        b &&& 0xFF#8 = 0x11#8 ∨ b &&& 0xFF#8 = 0x2A#8 ∨ b &&& 0xFF#8 = 0x2C#8 ∨
        b &&& 0xFF#8 = 0x2E#8 ∨ b &&& 0xFF#8 = 0x51#8 ∨ b &&& 0xFF#8 = 0x58#8 ∨
        b &&& 0xFF#8 = 0x59#8 ∨ b &&& 0xFF#8 = 0x5C#8 ∨ b &&& 0xFF#8 = 0x5E#8 ∨
        b &&& 0xFF#8 = 0x6E#8 ∨ b &&& 0xFF#8 = 0x7E#8 ∨ b &&& 0xFF#8 = 0x76#8 then
      some (.modrm 0)
    else none
  | _ => none

/-- Little-endian 32-bit value of four bytes. -/
def le32val (b0 b1 b2 b3 : BitVec 8) : BitVec 32 := b3 ++ b2 ++ b1 ++ b0

/-- ModR/M (+ SIB + displacement) decoding: `(reg, r/m, rest)`. -/
def modrm (rex : BitVec 4) : List (BitVec 8) → Option (BitVec 4 × RM × List (BitVec 8))
  | m :: r =>
    let reg := rex.extractLsb' 2 1 ++ m.extractLsb' 3 3
    if m &&& 0xC0#8 = 0xC0#8 then some (reg, .reg (rex.extractLsb' 0 1 ++ m.extractLsb' 0 3), r)
    else if m &&& 0xC7#8 = 0x05#8 then
      match r with
      | d0 :: d1 :: d2 :: d3 :: r' => some (reg, .rip (le32val d0 d1 d2 d3), r')
      | _ => none
    else
      -- base register and optional index: from a SIB byte when `r/m = 100`; index `100` with
      -- `REX.X = 0` means no index, any other index needs scale 1 (`SS = 00`, tag
      -- `false`) or 4 (`SS = 10`, tag `true`)
      let sib : Option (BitVec 3 × Option (Bool × BitVec 4) × List (BitVec 8)) :=
        if m &&& 0x07#8 = 0x04#8 then
          match r with
          | s :: r' =>
            if !rex.getLsbD 1 ∧ s &&& 0x38#8 = 0x20#8 then some (s.extractLsb' 0 3, none, r')
            else if s &&& 0xC0#8 = 0x00#8 then
              some (s.extractLsb' 0 3, some (false, rex.extractLsb' 1 1 ++ s.extractLsb' 3 3), r')
            else if s &&& 0xC0#8 = 0x80#8 then
              some (s.extractLsb' 0 3, some (true, rex.extractLsb' 1 1 ++ s.extractLsb' 3 3), r')
            else none
          | [] => none
        else some (m.extractLsb' 0 3, none, r)
      match sib with
      | none => none
      | some (b, idx, r) =>
        let base := rex.extractLsb' 0 1 ++ b
        let operand (disp : BitVec 32) : RM :=
          match idx with
          | none => .mem base disp
          | some (false, i) => .memIdx base i disp
          | some (true, i) => .memIdx4 base i disp
        if m &&& 0xC0#8 = 0x40#8 then
          match r with
          | d :: r' => some (reg, operand (d.signExtend 32), r')
          | [] => none
        else if m &&& 0xC0#8 = 0x80#8 then
          match r with
          | d0 :: d1 :: d2 :: d3 :: r' => some (reg, operand (le32val d0 d1 d2 d3), r')
          | _ => none
        else if b = 5#3 then none
        else some (reg, operand 0, r)
  | [] => none

/-- Byte-level x86-64 decoder of one instruction occupying the whole byte list. -/
def decodeX86 (bs : List (BitVec 8)) : Option Inst :=
  -- legacy / mandatory prefix
  let (pfx, bs) := match bs with
    | b :: r =>
      if b &&& 0xFF#8 = 0x66#8 ∨ b &&& 0xFF#8 = 0xF2#8 ∨ b &&& 0xFF#8 = 0xF3#8 then (b, r)
      else (0#8, b :: r)
    | [] => (0#8, [])
  -- REX (`0100WRXB`)
  let (rex, bs) := match bs with
    | b :: r => if b &&& 0xF0#8 = 0x40#8 then (b.setWidth 4, r) else (0#4, b :: r)
    | [] => (0#4, [])
  let w := rex.getLsbD 3
  -- opcode (with `0F` escape)
  let opc : Option (List (BitVec 8) × List (BitVec 8)) := match bs with
    | b :: c :: r => if b &&& 0xFF#8 = 0x0F#8 then some ([b, c], r) else some ([b], c :: r)
    | [b] => some ([b], [])
    | [] => none
  match opc with
  | none => none
  | some (op, bs) =>
    match kind w op with
    | none => none
    | some (.plain n) =>
      if bs.length = n then some ⟨pfx, w, op, 0, none, bs⟩ else none
    | some (.plusR n) =>
      let last := op.getLast?.getD 0
      let op' := op.dropLast ++ [last &&& 0xF8#8]
      if bs.length = n then
        some ⟨pfx, w, op', rex.extractLsb' 0 1 ++ last.extractLsb' 0 3, none, bs⟩
      else none
    | some (.modrm n) =>
      match modrm rex bs with
      | none => none
      | some (reg, rm, bs) => if bs.length = n then some ⟨pfx, w, op, reg, some rm, bs⟩ else none

/-! ## Emission -/

/-- `m` never fails on emitter `e` and appends exactly the bytes `bs` to its buffer. -/
def Emits (m : Result Em) (e : Em) (bs : List Std.U8) : Prop :=
  ∃ e', m = ok e' ∧ e'.buf.val = e.buf.val ++ bs

theorem emits_bind {m : Result Em} {k : Em → Result Em} {e : Em} {bs1 bs2 : List Std.U8}
    (h1 : Emits m e bs1) (h2 : ∀ e1 : Em, e1.buf.val = e.buf.val ++ bs1 → Emits (k e1) e1 bs2) :
    Emits (Std.bind m k) e (bs1 ++ bs2) := by
  obtain ⟨e1, hm, hb1⟩ := h1
  obtain ⟨e2, hk, hb2⟩ := h2 e1 hb1
  exact ⟨e2, by rw [hm, bind_ok, hk], by rw [hb2, hb1, List.append_assoc]⟩

theorem emits_ok (e : Em) : Emits (ok e) e [] := ⟨e, rfl, by simp⟩

theorem emits_congr {m : Result Em} {e : Em} {bs bs' : List Std.U8} (h : Emits m e bs)
    (he : bs = bs') : Emits m e bs' := he ▸ h

theorem b_emits (e : Em) (x : Std.U8) (h : e.buf.val.length + 1 ≤ U32.max) :
    Emits (encode.x86_64.X86Emitter.b e x) e [x] := by
  unfold encode.x86_64.X86Emitter.b
  rw [push_ok _ _ h, bind_ok]
  exact ⟨_, rfl, by simp⟩

/-- The REX byte computed by `X86Emitter::rex` (`0100WRXB` from bit 3 of each register). -/
def rexByte (w : Bool) (r x b : Std.U8) : BitVec 8 :=
  0x40#8 ||| (if w then 8#8 else 0#8) ||| ((r.bv >>> 3) &&& 1#8) <<< 2 |||
    ((x.bv >>> 3) &&& 1#8) <<< 1 ||| ((b.bv >>> 3) &&& 1#8)

/-- Bytes emitted by `X86Emitter::rex`: the REX byte unless it is a plain `0x40` (and not
forced, as for `setcc` on `spl`/`bpl`/`sil`/`dil`). -/
def rexBytes (w : Bool) (r x b : Std.U8) (force : Bool) : List Std.U8 :=
  if rexByte w r x b ≠ 0x40#8 ∨ force then [⟨rexByte w r x b⟩] else []

private theorem rex_shape (e : Em) (v : Std.U8) (force : Bool)
    (h : e.buf.val.length + 1 ≤ U32.max) :
    Emits (if (v != 64#u8) = true then encode.x86_64.X86Emitter.b e v
      else if force = true then encode.x86_64.X86Emitter.b e v else ok e) e
      (if v.bv ≠ 0x40#8 ∨ force then [v] else []) := by
  by_cases hv : v.bv = 0x40#8
  · have hne : (v != 64#u8) = false := by
      have : v = 64#u8 := (UScalar.eq_equiv_bv_eq _ _).mpr (hv.trans (by decide))
      rw [this]; rfl
    cases force
    · simp only [hne, Bool.false_eq_true, ite_false, hv, ne_eq, not_true_eq_false, or_self]
      exact emits_ok e
    · simp only [hne, Bool.false_eq_true, ite_false, ite_true, hv, ne_eq, or_true]
      exact b_emits e v h
  · have hne : (v != 64#u8) = true := by
      apply bne_iff_ne.mpr
      intro hc; apply hv; rw [hc]; rfl
    simp only [hne, ite_true, ne_eq, hv, not_false_eq_true, true_or]
    exact b_emits e v h

theorem rex_emits (e : Em) (w : Bool) (r x b : Std.U8) (force : Bool)
    (h : e.buf.val.length + 1 ≤ U32.max) :
    Emits (encode.x86_64.X86Emitter.rex e w r x b force) e (rexBytes w r x b force) := by
  unfold encode.x86_64.X86Emitter.rex
  simp (disch := decide) only [ushl_lit, ushr_lit, lift, bind_ok]
  cases w <;> simp only [Bool.false_eq_true, ite_true, ite_false, bind_ok] <;>
  · refine emits_congr (rex_shape e _ force h) ?_
    unfold rexBytes
    congr 2

theorem opcode1_emits (e : Em) (a : Std.U8) (h : e.buf.val.length + 1 ≤ U32.max) :
    Emits (encode.x86_64.X86Emitter.opcode e (Array.to_slice (Array.make 1#usize [a]))) e [a] := by
  unfold encode.x86_64.X86Emitter.opcode encode.x86_64.X86Emitter.opcode_loop
  rw [loop]
  simp [encode.x86_64.X86Emitter.opcode_loop.body]
  have i0 : (Array.make 1#usize [a] (by simp)).to_slice.index_usize 0#usize = ok a := by
    simp [Slice.index_usize, Array.to_slice, Array.make]
  obtain ⟨one, h1, v1⟩ := uadd_ok (0#usize : Std.Usize) 1#usize (by have := usize_max_ge; simp; omega)
  rw [i0, bind_ok]
  refine emits_congr (emits_bind (b_emits e a h) (fun e1 he1 => ?_)) (List.append_nil _)
  rw [h1, bind_ok, loop]
  have : ¬ (one.val = 0) := by simp at v1; omega
  simp [this]
  exact emits_ok e1

theorem opcode2_emits (e : Em) (a c : Std.U8) (h : e.buf.val.length + 2 ≤ U32.max) :
    Emits (encode.x86_64.X86Emitter.opcode e (Array.to_slice (Array.make 2#usize [a, c]))) e
      [a, c] := by
  unfold encode.x86_64.X86Emitter.opcode encode.x86_64.X86Emitter.opcode_loop
  rw [loop]
  simp [encode.x86_64.X86Emitter.opcode_loop.body]
  have i0 : (Array.make 2#usize [a, c] (by simp)).to_slice.index_usize 0#usize = ok a := by
    simp [Slice.index_usize, Array.to_slice, Array.make]
  obtain ⟨one, h1, v1⟩ := uadd_ok (0#usize : Std.Usize) 1#usize (by have := usize_max_ge; simp; omega)
  have i1 : (Array.make 2#usize [a, c] (by simp)).to_slice.index_usize one = ok c := by
    simp [Slice.index_usize, Array.to_slice, Array.make] at v1 ⊢; simp [v1]
  obtain ⟨two, h2, v2⟩ := uadd_ok one 1#usize (by have := usize_max_ge; simp at v1 ⊢; omega)
  rw [i0, bind_ok]
  refine emits_congr (emits_bind (b_emits e a (by omega)) (fun e1 he1 => ?_)) (rfl : [a] ++ [c] = _)
  rw [h1, bind_ok, loop]
  have n1 : one.val ≤ 1 := by simp at v1; omega
  simp [n1, i1]
  refine emits_congr (emits_bind (b_emits e1 c (by rw [he1]; simp; omega)) (fun e2 he2 => ?_))
    (List.append_nil _)
  rw [h2, bind_ok, loop]
  have n2 : ¬ (two.val ≤ 1) := by simp at v1 v2; omega
  simp [n2]
  exact emits_ok e2

private theorem i32_loop_facts :
    (8#i32 * 0#i32 : Result Std.I32) = ok 0#i32 ∧ (8#i32 * 1#i32 : Result Std.I32) = ok 8#i32 ∧
    (8#i32 * 2#i32 : Result Std.I32) = ok 16#i32 ∧ (8#i32 * 3#i32 : Result Std.I32) = ok 24#i32 ∧
    (8#i32 * 4#i32 : Result Std.I32) = ok 32#i32 ∧ (8#i32 * 5#i32 : Result Std.I32) = ok 40#i32 ∧
    (8#i32 * 6#i32 : Result Std.I32) = ok 48#i32 ∧ (8#i32 * 7#i32 : Result Std.I32) = ok 56#i32 ∧
    (0#i32 + 1#i32 : Result Std.I32) = ok 1#i32 ∧ (1#i32 + 1#i32 : Result Std.I32) = ok 2#i32 ∧
    (2#i32 + 1#i32 : Result Std.I32) = ok 3#i32 ∧ (3#i32 + 1#i32 : Result Std.I32) = ok 4#i32 ∧
    (4#i32 + 1#i32 : Result Std.I32) = ok 5#i32 ∧ (5#i32 + 1#i32 : Result Std.I32) = ok 6#i32 ∧
    (6#i32 + 1#i32 : Result Std.I32) = ok 7#i32 ∧ (7#i32 + 1#i32 : Result Std.I32) = ok 8#i32 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem i32_lt_facts :
    (0#i32 < 4#i32) = True ∧ (1#i32 < 4#i32) = True ∧ (2#i32 < 4#i32) = True ∧
    (3#i32 < 4#i32) = True ∧ (4#i32 < 4#i32) = False ∧
    (0#i32 < 8#i32) = True ∧ (1#i32 < 8#i32) = True ∧ (2#i32 < 8#i32) = True ∧
    (3#i32 < 8#i32) = True ∧ (4#i32 < 8#i32) = True ∧ (5#i32 < 8#i32) = True ∧
    (6#i32 < 8#i32) = True ∧ (7#i32 < 8#i32) = True ∧ (8#i32 < 8#i32) = False := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- `put_u32`: appends the 4 little-endian bytes of the value. -/
theorem put_u32_ok (v : alloc.vec.Vec Std.U8) (x : Std.U32) (h : v.val.length + 4 ≤ U32.max) :
    ∃ v', encode.put_u32 v x = ok v' ∧ v'.val = v.val ++ le32 x.bv := by
  obtain ⟨m0, m1, m2, m3, -, -, -, -, a0, a1, a2, a3, -, -, -, -⟩ := i32_loop_facts
  obtain ⟨c0, c1, c2, c3, c4, -⟩ := i32_lt_facts
  unfold encode.put_u32 encode.put_u32_loop
  rw [loop]; simp (disch := first | decide | (simp; omega)) only [encode.put_u32_loop.body,
    m0, m1, m2, m3, a0, a1, a2, a3, c0, c1, c2, c3, c4, ushr_lit, push_ok, lift, bind_ok,
    alloc.vec.Vec.from_val, ite_true, ite_false]
  repeat (rw [loop]; simp (disch := first | decide | (simp; omega)) only [
    m0, m1, m2, m3, a0, a1, a2, a3, c0, c1, c2, c3, c4, ushr_lit, push_ok, lift, bind_ok,
    alloc.vec.Vec.from_val, ite_true, ite_false, List.append_assoc, List.cons_append,
    List.nil_append])
  refine ⟨_, rfl, ?_⟩
  simp only [alloc.vec.Vec.from_val, le32, cast_low_byte32, List.cons_append, List.nil_append,
    List.append_assoc, BitVec.ushiftRight_zero]

/-- `put_u64`: appends the 8 little-endian bytes of the value. -/
theorem put_u64_ok (v : alloc.vec.Vec Std.U8) (x : Std.U64) (h : v.val.length + 8 ≤ U32.max) :
    ∃ v', encode.put_u64 v x = ok v' ∧ v'.val = v.val ++ le64 x.bv := by
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, a0, a1, a2, a3, a4, a5, a6, a7⟩ := i32_loop_facts
  obtain ⟨-, -, -, -, -, c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := i32_lt_facts
  unfold encode.put_u64 encode.put_u64_loop
  rw [loop]; simp (disch := first | decide | (simp; omega)) only [encode.put_u64_loop.body,
    m0, m1, m2, m3, m4, m5, m6, m7, a0, a1, a2, a3, a4, a5, a6, a7, c0, c1, c2, c3, c4, c5, c6,
    c7, c8, ushr_lit, push_ok, lift, bind_ok, alloc.vec.Vec.from_val, ite_true, ite_false]
  rw [loop]; simp (disch := first | decide | (simp; omega)) only [
    m0, m1, m2, m3, m4, m5, m6, m7, a0, a1, a2, a3, a4, a5, a6, a7, c0, c1, c2, c3, c4, c5, c6,
    c7, c8, ushr_lit, push_ok, lift, bind_ok, alloc.vec.Vec.from_val, ite_true, ite_false,
    List.append_assoc, List.cons_append, List.nil_append]
  rw [loop]; simp (disch := first | decide | (simp; omega)) only [
    m0, m1, m2, m3, m4, m5, m6, m7, a0, a1, a2, a3, a4, a5, a6, a7, c0, c1, c2, c3, c4, c5, c6,
    c7, c8, ushr_lit, push_ok, lift, bind_ok, alloc.vec.Vec.from_val, ite_true, ite_false,
    List.append_assoc, List.cons_append, List.nil_append]
  rw [loop]; simp (disch := first | decide | (simp; omega)) only [
    m0, m1, m2, m3, m4, m5, m6, m7, a0, a1, a2, a3, a4, a5, a6, a7, c0, c1, c2, c3, c4, c5, c6,
    c7, c8, ushr_lit, push_ok, lift, bind_ok, alloc.vec.Vec.from_val, ite_true, ite_false,
    List.append_assoc, List.cons_append, List.nil_append]
  rw [loop]; simp (disch := first | decide | (simp; omega)) only [
    m0, m1, m2, m3, m4, m5, m6, m7, a0, a1, a2, a3, a4, a5, a6, a7, c0, c1, c2, c3, c4, c5, c6,
    c7, c8, ushr_lit, push_ok, lift, bind_ok, alloc.vec.Vec.from_val, ite_true, ite_false,
    List.append_assoc, List.cons_append, List.nil_append]
  rw [loop]; simp (disch := first | decide | (simp; omega)) only [
    m0, m1, m2, m3, m4, m5, m6, m7, a0, a1, a2, a3, a4, a5, a6, a7, c0, c1, c2, c3, c4, c5, c6,
    c7, c8, ushr_lit, push_ok, lift, bind_ok, alloc.vec.Vec.from_val, ite_true, ite_false,
    List.append_assoc, List.cons_append, List.nil_append]
  rw [loop]; simp (disch := first | decide | (simp; omega)) only [
    m0, m1, m2, m3, m4, m5, m6, m7, a0, a1, a2, a3, a4, a5, a6, a7, c0, c1, c2, c3, c4, c5, c6,
    c7, c8, ushr_lit, push_ok, lift, bind_ok, alloc.vec.Vec.from_val, ite_true, ite_false,
    List.append_assoc, List.cons_append, List.nil_append]
  rw [loop]; simp (disch := first | decide | (simp; omega)) only [
    m0, m1, m2, m3, m4, m5, m6, m7, a0, a1, a2, a3, a4, a5, a6, a7, c0, c1, c2, c3, c4, c5, c6,
    c7, c8, ushr_lit, push_ok, lift, bind_ok, alloc.vec.Vec.from_val, ite_true, ite_false,
    List.append_assoc, List.cons_append, List.nil_append]
  rw [loop]; simp (disch := first | decide | (simp; omega)) only [
    m0, m1, m2, m3, m4, m5, m6, m7, a0, a1, a2, a3, a4, a5, a6, a7, c0, c1, c2, c3, c4, c5, c6,
    c7, c8, ushr_lit, push_ok, lift, bind_ok, alloc.vec.Vec.from_val, ite_true, ite_false,
    List.append_assoc, List.cons_append, List.nil_append]
  refine ⟨_, rfl, ?_⟩
  simp only [alloc.vec.Vec.from_val, le64, cast_low_byte64, List.cons_append, List.nil_append,
    List.append_assoc, BitVec.ushiftRight_zero]

theorem put_u32_emits (e : Em) (x : Std.U32) (h : e.buf.val.length + 4 ≤ U32.max) :
    Emits (do let v ← encode.put_u32 e.buf x; ok { buf := v }) e (le32 x.bv) := by
  obtain ⟨v, hv, hb⟩ := put_u32_ok e.buf x h
  exact ⟨_, by rw [hv, bind_ok], hb⟩

theorem put_u64_emits (e : Em) (x : Std.U64) (h : e.buf.val.length + 8 ≤ U32.max) :
    Emits (do let v ← encode.put_u64 e.buf x; ok { buf := v }) e (le64 x.bv) := by
  obtain ⟨v, hv, hb⟩ := put_u64_ok e.buf x h
  exact ⟨_, by rw [hv, bind_ok], hb⟩

theorem rexBytes_length (w : Bool) (r x b : Std.U8) (force : Bool) :
    (rexBytes w r x b force).length ≤ 1 := by
  unfold rexBytes; split <;> simp

/-- With `REX.W` the REX byte is always emitted. -/
theorem rexBytes_w (r x b : Std.U8) (force : Bool) :
    rexBytes true r x b force = [⟨rexByte true r x b⟩] := by
  unfold rexBytes
  have : rexByte true r x b ≠ 0x40#8 := by
    intro hc
    have := congrArg (·.getLsbD 3) hc
    simp [rexByte, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft] at this
  simp [this]

/-- Register-direct ModR/M byte `11 reg rm`. -/
def modrmRR (reg rm : Std.U8) : BitVec 8 := 0xC0#8 ||| (reg.bv &&& 7#8) <<< 3 ||| (rm.bv &&& 7#8)

theorem op_rr1_emits (e : Em) (w : Bool) (a reg rm : Std.U8) (force : Bool)
    (h : e.buf.val.length + 3 ≤ U32.max) :
    Emits (encode.x86_64.X86Emitter.op_rr e w (Array.to_slice (Array.make 1#usize [a])) reg rm
      force) e (rexBytes w reg 0#u8 rm force ++ ([a] ++ [⟨modrmRR reg rm⟩])) := by
  have hl := rexBytes_length w reg 0#u8 rm force
  unfold encode.x86_64.X86Emitter.op_rr
  simp (disch := decide) only [ushl_lit, lift, bind_ok]
  refine emits_bind (rex_emits e w reg 0#u8 rm force (by omega)) (fun e1 he1 => ?_)
  refine emits_bind (opcode1_emits e1 a (by rw [he1]; simp; omega)) (fun e2 he2 => ?_)
  refine emits_congr (b_emits e2 _ (by rw [he2, he1]; simp; omega)) ?_
  congr 1

theorem op_rr2_emits (e : Em) (w : Bool) (a c reg rm : Std.U8) (force : Bool)
    (h : e.buf.val.length + 4 ≤ U32.max) :
    Emits (encode.x86_64.X86Emitter.op_rr e w (Array.to_slice (Array.make 2#usize [a, c])) reg rm
      force) e (rexBytes w reg 0#u8 rm force ++ ([a, c] ++ [⟨modrmRR reg rm⟩])) := by
  have hl := rexBytes_length w reg 0#u8 rm force
  unfold encode.x86_64.X86Emitter.op_rr
  simp (disch := decide) only [ushl_lit, lift, bind_ok]
  refine emits_bind (rex_emits e w reg 0#u8 rm force (by omega)) (fun e1 he1 => ?_)
  refine emits_bind (opcode2_emits e1 a c (by rw [he1]; simp; omega)) (fun e2 he2 => ?_)
  refine emits_congr (b_emits e2 _ (by rw [he2, he1]; simp; omega)) ?_
  congr 1

/-! ## Decoding shapes

Each shape lemma resolves the decoder once on abstract bytes whose fixed bits are known; the
emitter theorems instantiate it and prove the fixed bits and operand fields by `bitblast`. -/

theorem rex_w_bit {rx : BitVec 8} (h : rx &&& 0xF8#8 = 0x48#8) : (rx.setWidth 4).getLsbD 3 = true := by
  have := congrArg (·.getLsbD 3) h
  simp [BitVec.getLsbD_and] at this
  simp [BitVec.getLsbD_setWidth, this]

/-- `REX.W op /r` with a register-direct ModR/M and an `imm`-byte immediate. -/
theorem decode_rex_op_rr (rx op m : BitVec 8) (imm : List (BitVec 8))
    (hR : rx &&& 0xF8#8 = 0x48#8) (hM : m &&& 0xC0#8 = 0xC0#8) (hop : op &&& 0xFF#8 ≠ 0x0F#8)
    (hk : kind true [op] = some (.modrm imm.length)) :
    decodeX86 ([rx, op, m] ++ imm) = some ⟨0#8, true, [op],
      (rx.setWidth 4).extractLsb' 2 1 ++ m.extractLsb' 3 3,
      some (.reg ((rx.setWidth 4).extractLsb' 0 1 ++ m.extractLsb' 0 3)), imm⟩ := by
  have hw := rex_w_bit hR
  simp only [decodeX86, List.cons_append]
  decode_with2 hR, hM
  simp only [hop, ite_false, hw, hk, modrm, hM]
  simp

/-- `REX.W 0F op /r` (two-byte opcode), register-direct ModR/M, no immediate. -/
theorem decode_rex_0f_rr (rx op m : BitVec 8)
    (hR : rx &&& 0xF8#8 = 0x48#8) (hM : m &&& 0xC0#8 = 0xC0#8)
    (hk : kind true [0x0F#8, op] = some (.modrm 0)) :
    decodeX86 [rx, 0x0F#8, op, m] = some ⟨0#8, true, [0x0F#8, op],
      (rx.setWidth 4).extractLsb' 2 1 ++ m.extractLsb' 3 3,
      some (.reg ((rx.setWidth 4).extractLsb' 0 1 ++ m.extractLsb' 0 3)), []⟩ := by
  have hw := rex_w_bit hR
  simp only [decodeX86]
  decode_with2 hR, hM
  simp only [hw, hk, modrm, hM]
  simp

/-- `pfx [REX] 0F op /r` (SSE form), register-direct, REX present. -/
theorem decode_sse_rex (p rx op m : BitVec 8)
    (hp : (p &&& 0xFF#8 = 0x66#8 ∨ p &&& 0xFF#8 = 0xF2#8 ∨ p &&& 0xFF#8 = 0xF3#8))
    (hR : rx &&& 0xF0#8 = 0x40#8) (hM : m &&& 0xC0#8 = 0xC0#8)
    (hk : ∀ w, kind w [0x0F#8, op] = some (.modrm 0)) :
    decodeX86 [p, rx, 0x0F#8, op, m] = some ⟨p, (rx.setWidth 4).getLsbD 3, [0x0F#8, op],
      (rx.setWidth 4).extractLsb' 2 1 ++ m.extractLsb' 3 3,
      some (.reg ((rx.setWidth 4).extractLsb' 0 1 ++ m.extractLsb' 0 3)), []⟩ := by
  simp (config := {decide := true}) only [decodeX86, hp, ite_true, ite_false, hR, modrm, hM]
  simp only [hk]
  simp

/-- `pfx 0F op /r` (SSE form), register-direct, no REX. -/
theorem decode_sse_norex (p op m : BitVec 8)
    (hp : (p &&& 0xFF#8 = 0x66#8 ∨ p &&& 0xFF#8 = 0xF2#8 ∨ p &&& 0xFF#8 = 0xF3#8))
    (hM : m &&& 0xC0#8 = 0xC0#8) (hk : ∀ w, kind w [0x0F#8, op] = some (.modrm 0)) :
    decodeX86 [p, 0x0F#8, op, m] = some ⟨p, false, [0x0F#8, op],
      0#1 ++ m.extractLsb' 3 3, some (.reg (0#1 ++ m.extractLsb' 0 3)), []⟩ := by
  simp (config := {decide := true}) only [decodeX86, hp, ite_true, ite_false, modrm, hM]
  simp only [hk]
  simp

/-- Value of a disp8 (sign-extended) / disp32 displacement. -/
def dispVal : List (BitVec 8) → BitVec 32
  | [d] => d.signExtend 32
  | [d0, d1, d2, d3] => le32val d0 d1 d2 d3
  | _ => 0

/-- `REX.W op /r` with a `[base + disp]` memory operand (no SIB), `disp8` or `disp32`. -/
theorem decode_rex_op_mem (rx op m : BitVec 8) (disp : List (BitVec 8))
    (hR : rx &&& 0xF8#8 = 0x48#8) (hrm : ¬ (m &&& 0x07#8 = 0x04#8))
    (hop : op &&& 0xFF#8 ≠ 0x0F#8) (hk : kind true [op] = some (.modrm 0))
    (hM : (m &&& 0xC0#8 = 0x40#8 ∧ disp.length = 1) ∨ (m &&& 0xC0#8 = 0x80#8 ∧ disp.length = 4)) :
    decodeX86 ([rx, op, m] ++ disp) = some ⟨0#8, true, [op],
      (rx.setWidth 4).extractLsb' 2 1 ++ m.extractLsb' 3 3,
      some (.mem ((rx.setWidth 4).extractLsb' 0 1 ++ m.extractLsb' 0 3)
        (dispVal disp)), []⟩ := by
  have hw := rex_w_bit hR
  rcases hM with ⟨hM, hl⟩ | ⟨hM, hl⟩
  · match disp, hl with
    | [d], _ =>
      simp only [decodeX86, List.cons_append, List.nil_append]
      decode_with2 hR, hM
      simp only [hop, ite_false, hw, hk, modrm, hrm]
      decode_with hM
      rfl
  · match disp, hl with
    | [d0, d1, d2, d3], _ =>
      simp only [decodeX86, List.cons_append, List.nil_append]
      decode_with2 hR, hM
      simp only [hop, ite_false, hw, hk, modrm, hrm]
      decode_with hM
      rfl

theorem list_len1 {α} (l : List α) (h : l.length = 1) : ∃ a, l = [a] := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp at h ⊢

theorem list_len4 {α} (l : List α) (h : l.length = 4) : ∃ a b c d, l = [a, b, c, d] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩ <;> simp at h ⊢

theorem list_len8 {α} (l : List α) (h : l.length = 8) :
    ∃ a b c d e f g k, l = [a, b, c, d, e, f, g, k] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨k, _ | ⟨x, l⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at h ⊢

/-- `REX B8+r imm` (`mov r, imm32` zero-extending / `movabs r64, imm64` with `REX.W`). -/
theorem decode_rex_plusR (rx b : BitVec 8) (imm : List (BitVec 8))
    (hR : rx &&& 0xF0#8 = 0x40#8) (hB : b &&& 0xF8#8 = 0xB8#8)
    (hl : imm.length = if (rx.setWidth 4).getLsbD 3 then 8 else 4) :
    decodeX86 ([rx, b] ++ imm) = some ⟨0#8, (rx.setWidth 4).getLsbD 3, [0xB8#8],
      (rx.setWidth 4).extractLsb' 0 1 ++ b.extractLsb' 0 3, none, imm⟩ := by
  have hne : imm ≠ [] := by
    intro h; subst h; simp at hl; split at hl <;> simp at hl
  obtain ⟨c, r, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [decodeX86, kind, List.cons_append, List.nil_append]
  decode_with2 hR, hB
  simp only [hl, List.length_cons, ite_true]
  simp [hB]

/-- `B8+r imm32` without REX (`mov r32, imm32`, zero-extending to 64 bits). -/
theorem decode_plusR (b : BitVec 8) (imm : List (BitVec 8))
    (hB : b &&& 0xF8#8 = 0xB8#8) (hl : imm.length = 4) :
    decodeX86 (b :: imm) = some ⟨0#8, false, [0xB8#8], 0#1 ++ b.extractLsb' 0 3, none, imm⟩ := by
  obtain ⟨c0, c1, c2, c3, rfl⟩ := list_len4 imm hl
  simp only [decodeX86, kind]
  decode_with hB
  simp [hB]

theorem rex_x_false {rx : BitVec 8} (h : rx &&& 0xFA#8 = 0x48#8) :
    (rx.setWidth 4).getLsbD 1 = false := by
  have := congrArg (·.getLsbD 1) h
  simp [BitVec.getLsbD_and] at this
  simp [BitVec.getLsbD_setWidth, this]

/-- `REX.W op /r` with any memory form `beamc` emits: `[base]` (`mod = 00`, `r/m ≠ 101`),
`[base + disp8]`, `[base + disp32]`, each with the no-index SIB byte `0x24` (`REX.X = 0`)
when the low base bits are `100` (`rsp`/`r12`). -/
theorem decode_rex_op_mem_any (rx op m : BitVec 8) (sib disp : List (BitVec 8))
    (hR : rx &&& 0xFA#8 = 0x48#8)
    (hop : op &&& 0xFF#8 ≠ 0x0F#8) (hk : kind true [op] = some (.modrm 0))
    (hsib : (m &&& 0x07#8 = 0x04#8 ∧ sib = [0x24#8]) ∨ (¬ (m &&& 0x07#8 = 0x04#8) ∧ sib = []))
    (hM : (m &&& 0xC0#8 = 0x00#8 ∧ ¬ (m &&& 0x07#8 = 0x05#8) ∧ disp = []) ∨
      (m &&& 0xC0#8 = 0x40#8 ∧ ∃ d, disp = [d]) ∨
      (m &&& 0xC0#8 = 0x80#8 ∧ ∃ d0 d1 d2 d3, disp = [d0, d1, d2, d3])) :
    decodeX86 ([rx, op, m] ++ sib ++ disp) = some ⟨0#8, true, [op],
      (rx.setWidth 4).extractLsb' 2 1 ++ m.extractLsb' 3 3,
      some (.mem ((rx.setWidth 4).extractLsb' 0 1 ++ m.extractLsb' 0 3) (dispVal disp)), []⟩ := by
  have hR8 : rx &&& 0xF8#8 = 0x48#8 := by
    have : rx &&& 0xF8#8 = (rx &&& 0xFA#8) &&& 0xF8#8 := by bitblast
    rw [this, hR]; rfl
  have hw := rex_w_bit hR8
  have hx := rex_x_false hR
  have h4 : ∀ (b : BitVec 8), b &&& 0x07#8 = 0x04#8 → b.extractLsb' 0 3 = 4#3 := by
    intro b hb
    rw [show b.extractLsb' 0 3 = (b &&& 0x07#8).extractLsb' 0 3 by bitblast, hb]; rfl
  have h5ne : ∀ (b : BitVec 8), ¬ (b &&& 0x07#8 = 0x05#8) → b.extractLsb' 0 3 ≠ 5#3 := by
    intro b hb heq; apply hb
    have h0 : b[0] = true := by simpa [BitVec.getLsbD_extractLsb', BitVec.getLsbD_eq_getElem] using congrArg (·.getLsbD 0) heq
    have h1 : b[1] = false := by simpa [BitVec.getLsbD_extractLsb', BitVec.getLsbD_eq_getElem] using congrArg (·.getLsbD 1) heq
    have h2 : b[2] = true := by simpa [BitVec.getLsbD_extractLsb', BitVec.getLsbD_eq_getElem] using congrArg (·.getLsbD 2) heq
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    interval_cases j <;> simp [BitVec.getLsbD_and, BitVec.getLsbD_eq_getElem, h0, h1, h2]
  rcases hsib with ⟨hs, rfl⟩ | ⟨hs, rfl⟩ <;>
  rcases hM with ⟨hM, h5, rfl⟩ | ⟨hM, d, rfl⟩ | ⟨hM, d0, d1, d2, d3, rfl⟩
  all_goals
    simp only [decodeX86, List.cons_append, List.nil_append, List.append_nil]
    decode_with2 hR8, hM
    simp (config := {decide := true}) only [hop, ite_false, ite_true, hw, hx, Bool.not_false,
      hk, modrm, hs]
    decode_with hM
    try simp only [maskRest, h5, ite_false]
    try simp only [h5ne _ h5, ite_false]
    try simp (config := {decide := true}) only [ite_true, ite_false]
  all_goals simp [dispVal, h4, hs]

end BeamcProofs.X86
