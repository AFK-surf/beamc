/- The `movsxd s, dword [base + 4*s]` of `x86_64.rs` `emit_jump_table` (`REX.W 63 /r`, SIB scale 4). -/
import BeamcProofs.EncodeX86.LoadIdx

open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace BeamcProofs.X86

open beamc_core BeamcProofs

/-- ModR/M `00 | s | 100` (SIB follows). -/
def tableModrm (s : Std.U8) : BitVec 8 := (s.bv &&& 7#8) <<< 3 ||| 4#8

/-- SIB `10 | s | base` (scale 4). -/
def tableSib (s b : Std.U8) : BitVec 8 := 0x80#8 ||| (s.bv &&& 7#8) <<< 3 ||| (b.bv &&& 7#8)

/-- `movsxd s, dword [b + 4*s]`. -/
def movsxdTableBytes (s b : Std.U8) : List Std.U8 :=
  [⟨rexByte true s s b⟩, 99#u8, ⟨tableModrm s⟩, ⟨tableSib s b⟩]

/-- `REX.W 63 /r` with `mod = 00`, a SIB byte of scale 4 and a base other than `rbp` / `r13`
(whose `mod = 00` form has no base register). -/
theorem decode_movsxd_idx4 (rx m sib : BitVec 8) (hR : rx &&& 0xF8#8 = 0x48#8)
    (hM : m &&& 0xC7#8 = 0x04#8) (hS : sib &&& 0xC0#8 = 0x80#8)
    (hX : ¬ ((!(rx.setWidth 4).getLsbD 1) = true ∧ sib &&& 0x38#8 = 0x20#8))
    (h5 : sib.extractLsb' 0 3 ≠ 5#3) :
    decodeX86 [rx, 0x63#8, m, sib] = some ⟨0#8, true, [0x63#8],
      (rx.setWidth 4).extractLsb' 2 1 ++ m.extractLsb' 3 3,
      some (.memIdx4 ((rx.setWidth 4).extractLsb' 0 1 ++ sib.extractLsb' 0 3)
        ((rx.setWidth 4).extractLsb' 1 1 ++ sib.extractLsb' 3 3) 0), []⟩ := by
  have hw := rex_w_bit hR
  have hk : kind true [0x63#8] = some (.modrm 0) := by decide
  have hm : modrm (rx.setWidth 4) [m, sib] =
      some ((rx.setWidth 4).extractLsb' 2 1 ++ m.extractLsb' 3 3,
        .memIdx4 ((rx.setWidth 4).extractLsb' 0 1 ++ sib.extractLsb' 0 3)
          ((rx.setWidth 4).extractLsb' 1 1 ++ sib.extractLsb' 3 3) 0, []) := by
    have h0 : ¬ (sib &&& 0xC0#8 = 0x00#8) := by rw [hS]; decide
    simp only [modrm]
    decode_with hM
    simp only [hX, h0, hS, ite_true, ite_false]
    simp [h5]
  simp only [decodeX86]
  decode_with hR
  simp only [hw, hk, hm]
  simp

private theorem sib_index (x : BitVec 8) (h1 : x.toNat < 16) (h2 : x.toNat ≠ 4) :
    ¬ ((!x.getLsbD 3) = true ∧ (x &&& 7#8) <<< 3 = 0x20#8) := by
  generalize hn : x.toNat = n at h1 h2
  have : x = BitVec.ofNat 8 n := by
    apply BitVec.eq_of_toNat_eq; rw [hn, BitVec.toNat_ofNat]; omega
  subst this
  interval_cases n <;> first | decide | exact absurd rfl h2

/-- `movsxdTableBytes s b` decodes as `movsxd s, dword [b + 4*s]` for every index `s` but `rsp`
and every base `b` but `rbp` / `r13` (production: `s = r10`, `b = r11`, `switch_opt::jump_table`). -/
theorem movsxdTable_decode (s b : Std.U8) (hs : s.val < 16) (hs4 : s.val ≠ 4)
    (h5 : b.val % 8 ≠ 5) :
    decodeX86 ((movsxdTableBytes s b).map (·.bv)) = some ⟨0, true, [0x63], s.bv.setWidth 4,
      some (.memIdx4 (b.bv.setWidth 4) (s.bv.setWidth 4) 0), []⟩ := by
  have hsib38 : tableSib s b &&& 0x38#8 = (s.bv &&& 7#8) <<< 3 := by unfold tableSib; bitblast
  have hrx : ((rexByte true s s b).setWidth 4).getLsbD 1 = s.bv.getLsbD 3 := by
    simp [rexByte, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  have hbase : (tableSib s b).extractLsb' 0 3 = b.bv.extractLsb' 0 3 := by
    unfold tableSib; bitblast
  have h := decode_movsxd_idx4 (rexByte true s s b) (tableModrm s) (tableSib s b)
    (by simp only [rexByte, ite_true]; bitblast) (by unfold tableModrm; bitblast)
    (by unfold tableSib; bitblast) (by rw [hrx, hsib38]; exact sib_index s.bv hs hs4)
    (by
      rw [hbase]
      intro hc
      have := congrArg BitVec.toNat hc
      rw [BitVec.extractLsb'_toNat] at this
      exact h5 (by simpa using this))
  refine (show decodeX86 ((movsxdTableBytes s b).map (·.bv)) = _ from h).trans ?_
  simp only [Option.some.injEq, Inst.mk.injEq, RM.memIdx4.injEq, true_and, and_true]
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · simp only [rexByte, tableModrm, ite_true]; bitblast
  · simp only [rexByte, tableSib, ite_true]; bitblast
  · simp only [rexByte, tableSib, ite_true]; bitblast

end BeamcProofs.X86
