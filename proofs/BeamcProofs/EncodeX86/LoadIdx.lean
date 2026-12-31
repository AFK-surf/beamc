/- `X86Emitter::load_idx`: `[REX] (0F B6 | 0F B7 | 8B) /r` with a SIB `[base + index]` operand. -/
import BeamcProofs.EncodeX86.Memory

open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace BeamcProofs.X86

open beamc_core BeamcProofs

/-- ModR/M `mod | reg | 100` (SIB follows) of `load_idx`. -/
def idxModrm (md : BitVec 8) (d : Std.U8) : BitVec 8 := md ||| (d.bv &&& 7#8) <<< 3

/-- SIB `00 | index | base` of `load_idx`. -/
def idxSib (i b : Std.U8) : BitVec 8 := (i.bv &&& 7#8) <<< 3 ||| (b.bv &&& 7#8)

private theorem modrm_idx (rex : BitVec 4) (m s : BitVec 8) (disp : List (BitVec 8))
    (hS : s &&& 0xC0#8 = 0#8)
    (hX : ¬ ((!rex.getLsbD 1) = true ∧ s &&& 0x38#8 = 0x20#8))
    (hM : (m &&& 0xC7#8 = 0x04#8 ∧ s.extractLsb' 0 3 ≠ 5#3 ∧ disp = []) ∨
      (m &&& 0xC7#8 = 0x44#8 ∧ disp = [0#8])) :
    modrm rex (m :: s :: disp) =
      some (rex.extractLsb' 2 1 ++ m.extractLsb' 3 3,
        .memIdx (rex.extractLsb' 0 1 ++ s.extractLsb' 0 3)
          (rex.extractLsb' 1 1 ++ s.extractLsb' 3 3) 0, []) := by
  rcases hM with ⟨hM, h5, rfl⟩ | ⟨hM, rfl⟩
  all_goals
    simp only [modrm]
    decode_with hM
    simp only [hX, hS, ite_true, ite_false]
  · simp [h5]
  · simp

theorem rexByte_w_bit (w : Bool) (r x b : Std.U8) :
    ((rexByte w r x b).setWidth 4).getLsbD 3 = w := by
  cases w <;> simp [rexByte, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth]

private theorem decode_idx_any (w : Bool) (d i b : Std.U8) (op : List (BitVec 8))
    (m : BitVec 8) (rest : List (BitVec 8)) (reg : BitVec 4) (rm : RM)
    (hop : op = [0x8B#8] ∨ op = [0x0F#8, 0xB6#8] ∨ op = [0x0F#8, 0xB7#8])
    (hm : modrm ((rexByte w d i b).setWidth 4) (m :: rest) = some (reg, rm, [])) :
    decodeX86 ((rexBytes w d i b false).map (·.bv) ++ op ++ m :: rest) =
      some ⟨0, w, op, reg, some rm, []⟩ := by
  have hw := rexByte_w_bit w d i b
  unfold rexBytes
  by_cases hrex : rexByte w d i b ≠ 0x40#8
  · have hhead : rexByte w d i b &&& 0xF0#8 = 0x40#8 := by
      cases w <;> simp only [rexByte] <;> bitblast
    simp only [Bool.false_eq_true, or_false, ite_eq_left hrex, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append]
    have hnp : ¬ (rexByte w d i b &&& 0xFF#8 = 0x66#8 ∨ rexByte w d i b &&& 0xFF#8 = 0xF2#8 ∨
        rexByte w d i b &&& 0xFF#8 = 0xF3#8) := by
      have hff : rexByte w d i b &&& 0xFF#8 = rexByte w d i b := by bitblast
      rw [hff]
      rintro (h | h | h) <;> rw [h] at hhead <;> exact absurd hhead (by decide)
    rcases hop with rfl | rfl | rfl <;>
    simp (config := {decide := true}) only [decodeX86, hnp, hhead, hw, hm, kind, ↓reduceIte,
      List.cons_append, List.nil_append] <;> simp
  · have heq := Decidable.not_not.mp hrex
    have hw0 : w = false := by rw [← hw, heq]; rfl
    subst hw0
    have hm0 : modrm 0#4 (m :: rest) = some (reg, rm, []) := by
      rw [heq] at hm; exact hm
    simp only [hrex, Bool.false_eq_true, or_false, ite_false, List.map_nil, List.nil_append]
    rcases hop with rfl | rfl | rfl <;>
    simp (config := {decide := true}) only [decodeX86, hm0, kind, ↓reduceIte,
      List.cons_append, List.nil_append, BitVec.reduceAnd, BitVec.reduceNot, BitVec.reduceOr] <;> simp

/-- Opcode bytes `load_idx` emits for `size`. -/
def idxOpBytes (size : Std.U8) : List Std.U8 :=
  if size = 1#u8 then [15#u8, 182#u8] else if size = 2#u8 then [15#u8, 183#u8] else [139#u8]

/-- ModR/M, SIB and (for an `rbp`/`r13` base) the zero disp8 that `load_idx` emits. -/
def idxTailBytes (d i b : Std.U8) : List Std.U8 :=
  if b &&& 7#u8 = 5#u8 then [⟨idxModrm 0x44#8 d⟩, ⟨idxSib i b⟩, 0#u8]
  else [⟨idxModrm 0x04#8 d⟩, ⟨idxSib i b⟩]

theorem load_idx_emits (e : Em) (d b i size : Std.U8)
    (h : e.buf.val.length + 6 ≤ U32.max) :
    Emits (encode.x86_64.X86Emitter.load_idx e d b i size) e
      (rexBytes (decide (size = 8#u8)) d i b false ++ (idxOpBytes size ++ idxTailBytes d i b)) := by
  have hl := rexBytes_length (decide (size = 8#u8)) d i b false
  unfold encode.x86_64.X86Emitter.load_idx
  simp (disch := decide) only [ushl_lit, lift, bind_ok]
  refine emits_bind (rex_emits e _ d i b false (by omega)) (fun e1 he1 => ?_)
  have hl1 : e1.buf.val.length + 5 ≤ U32.max := by rw [he1]; simp; omega
  refine emits_bind ?_ (fun e2 he2 => ?_)
  · split
    · exact emits_congr (opcode2_emits e1 _ _ (by omega)) (by decide)
    · exact emits_congr (opcode2_emits e1 _ _ (by omega)) (by decide)
    · rename_i h1 h2
      exact emits_congr (b_emits e1 _ (by omega)) (by
        simp only [idxOpBytes, show ¬ size = 1#u8 from h1, show ¬ size = 2#u8 from h2, ite_false])
  · have hl2 : e2.buf.val.length + 3 ≤ U32.max := by
      rw [he2]; simp only [idxOpBytes]; split_ifs <;> simp <;> omega
    have m4 : (4#u8 ||| (⟨(d &&& 7#u8).bv <<< 3⟩ : Std.U8)) = ⟨idxModrm 0x04#8 d⟩ := by
      apply UScalar.eq_of_val_eq; rfl
    have m44 : (68#u8 ||| (⟨(d &&& 7#u8).bv <<< 3⟩ : Std.U8)) = ⟨idxModrm 0x44#8 d⟩ := by
      apply UScalar.eq_of_val_eq; rfl
    have ms : ((⟨(i &&& 7#u8).bv <<< 3⟩ : Std.U8) ||| b &&& 7#u8) = ⟨idxSib i b⟩ := by
      apply UScalar.eq_of_val_eq; rfl
    rw [m4, m44, ms]
    unfold idxTailBytes
    split
    · exact emits_bind (b_emits e2 _ (by omega)) (fun e3 he3 =>
        emits_bind (b_emits e3 _ (by rw [he3]; simp; omega)) (fun e4 he4 =>
          b_emits e4 _ (by rw [he4, he3]; simp; omega)))
    · exact emits_bind (b_emits e2 _ (by omega)) (fun e3 he3 =>
        b_emits e3 _ (by rw [he3]; simp; omega))

/-- Opcode of the `load_idx` form for `size`: `movzx` (1, 2) or `mov` (4, 8). -/
def loadIdxOpc (size : Std.U8) : List (BitVec 8) :=
  if size = 1#u8 then [0x0F#8, 0xB6#8] else if size = 2#u8 then [0x0F#8, 0xB7#8] else [0x8B#8]

/-- The instruction `load_idx d, [b + i]` decodes to (`REX.W` iff `size = 8`). -/
def loadIdxInst (d b i size : Std.U8) : Inst :=
  ⟨0, decide (size = 8#u8), loadIdxOpc size, d.bv.setWidth 4,
    some (.memIdx (b.bv.setWidth 4) (i.bv.setWidth 4) 0), []⟩

private theorem idx_not_none (x : BitVec 8) (h1 : x.toNat < 16) (h2 : x.toNat ≠ 4) :
    ¬ ((!x.getLsbD 3) = true ∧ (x &&& 7#8) <<< 3 = 0x20#8) := by
  generalize hn : x.toNat = n at h1 h2
  have : x = BitVec.ofNat 8 n := by
    apply BitVec.eq_of_toNat_eq; rw [hn, BitVec.toNat_ofNat]; omega
  subst this
  interval_cases n <;> first | decide | exact absurd rfl h2

private theorem idx_rex_x (w : Bool) (d i b : Std.U8) :
    ((rexByte w d i b).setWidth 4).getLsbD 1 = i.bv.getLsbD 3 := by
  cases w <;> simp [rexByte, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]

private theorem idx_reg (w : Bool) (d i b : Std.U8) (md : BitVec 8) (hmd : md &&& 0x38#8 = 0#8) :
    ((rexByte w d i b).setWidth 4).extractLsb' 2 1 ++ (idxModrm md d).extractLsb' 3 3 =
      d.bv.setWidth 4 := by
  have hb : ∀ j : Nat, (hj : j < 8) → 3 ≤ j → j < 6 → md[j] = false := by
    intro j hj h3 h6
    have := congrArg (·[j]) hmd
    simp only [BitVec.getElem_and] at this
    interval_cases j <;> simp_all
  have h3 := hb 3 (by omega) (by omega) (by omega)
  have h4 := hb 4 (by omega) (by omega) (by omega)
  have h5 := hb 5 (by omega) (by omega) (by omega)
  cases w <;> simp only [rexByte, idxModrm] <;> bitblast

private theorem idx_base (w : Bool) (d i b : Std.U8) :
    ((rexByte w d i b).setWidth 4).extractLsb' 0 1 ++ (idxSib i b).extractLsb' 0 3 =
      b.bv.setWidth 4 := by
  cases w <;> simp only [rexByte, idxSib] <;> bitblast

private theorem idx_index (w : Bool) (d i b : Std.U8) :
    ((rexByte w d i b).setWidth 4).extractLsb' 1 1 ++ (idxSib i b).extractLsb' 3 3 =
      i.bv.setWidth 4 := by
  cases w <;> simp only [rexByte, idxSib] <;> bitblast

/-- `load_idx d, [b + i]` for every destination, base and size, and every index register but
`rsp` (index field `100` without `REX.X` means "no index"). -/
theorem load_idx_spec (e : Em) (d b i size : Std.U8) (hi : i.val < 16) (hi4 : i.val ≠ 4)
    (h : e.buf.val.length + 6 ≤ U32.max) :
    ∃ bs, Emits (encode.x86_64.X86Emitter.load_idx e d b i size) e bs ∧ bs.length ≤ 6 ∧
      decodeX86 (bs.map (·.bv)) = some (loadIdxInst d b i size) := by
  refine ⟨_, load_idx_emits e d b i size h, ?_, ?_⟩
  · have := rexBytes_length (decide (size = 8#u8)) d i b false
    simp only [List.length_append, idxOpBytes, idxTailBytes]
    split_ifs <;> simp <;> omega
  have hop : (idxOpBytes size).map (·.bv) = loadIdxOpc size := by
    unfold idxOpBytes loadIdxOpc; split_ifs <;> rfl
  have hop3 : loadIdxOpc size = [0x8B#8] ∨ loadIdxOpc size = [0x0F#8, 0xB6#8] ∨
      loadIdxOpc size = [0x0F#8, 0xB7#8] := by
    unfold loadIdxOpc; split_ifs <;> simp
  set w := decide (size = 8#u8)
  set rex := (rexByte w d i b).setWidth 4
  have hS : idxSib i b &&& 0xC0#8 = 0#8 := by unfold idxSib; bitblast
  have hrx : rex.getLsbD 1 = i.bv.getLsbD 3 := idx_rex_x w d i b
  have hs38 : idxSib i b &&& 0x38#8 = (i.bv &&& 7#8) <<< 3 := by unfold idxSib; bitblast
  have hX : ¬ ((!rex.getLsbD 1) = true ∧ idxSib i b &&& 0x38#8 = 0x20#8) := by
    rw [hrx, hs38]; exact idx_not_none i.bv hi hi4
  have hreg := idx_reg w d i b
  have hbase := idx_base w d i b
  have hidx := idx_index w d i b
  have hbyte : ∀ x : BitVec 8, (⟨x⟩ : Std.U8).bv = x := fun _ => rfl
  unfold idxTailBytes
  by_cases h5 : b &&& 7#u8 = 5#u8
  · simp only [h5, ite_true]
    have hm := modrm_idx rex (idxModrm 0x44#8 d) (idxSib i b) [0#8] hS hX
      (Or.inr ⟨by unfold idxModrm; bitblast, rfl⟩)
    rw [hreg _ (by decide), hbase, hidx] at hm
    have key := decode_idx_any w d i b _ _ _ _ _ hop3 hm
    simp only [List.map_append, hop, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append, hbyte, U8.ofNat_bv, UScalarTy.U8_numBits_eq] at key ⊢
    rw [key]; rfl
  · simp only [h5, ite_false]
    have b5 : (b &&& 7#u8 = 5#u8) ↔ b.bv &&& 7#8 = 5#8 := by
      rw [u8_eq_bv]; simp only [UScalar.bv_and, U8.ofNat_bv, UScalarTy.U8_numBits_eq]
    have h5' : (idxSib i b).extractLsb' 0 3 ≠ 5#3 := by
      intro hc; apply h5; rw [b5]
      have : b.bv &&& 7#8 = ((idxSib i b).extractLsb' 0 3).setWidth 8 := by unfold idxSib; bitblast
      rw [this, hc]; rfl
    have hm := modrm_idx rex (idxModrm 0x04#8 d) (idxSib i b) [] hS hX
      (Or.inl ⟨by unfold idxModrm; bitblast, h5', rfl⟩)
    rw [hreg _ (by decide), hbase, hidx] at hm
    have key := decode_idx_any w d i b _ _ _ _ _ hop3 hm
    simp only [List.map_append, hop, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append, hbyte, U8.ofNat_bv, UScalarTy.U8_numBits_eq] at key ⊢
    rw [key]; rfl

end BeamcProofs.X86
