/- The bytes of the extracted `emit_jump_table` (x86-64): the dispatch stub `X86TableStub` reads,
`ud2`, padding to a multiple of 4 and the zeroed table (`patch_jump_table` fills it). -/
import BeamcCore.Verify.Funs
import BeamcProofs.EncodeVerifyLits
import BeamcProofs.EncodePatch
import BeamcProofs.EncodeX86.JumpTable
import BeamcProofs.EncodeX86.DivRem
import BeamcProofs.Sim.MachToIsa.X86JumpTable
import BeamcProofs.Sim.MachToIsa.VerifyEnvSym

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Patch (byteOf patch_u32_spec)
open BeamcProofs.Sim.VerifyEnvSym (lea_rip_pos)

/-- `patch_u32` over a `le32` field. -/
theorem patch_le32 {A C b' : List Std.U8} {w v : BitVec 32}
    (h : ∀ j : Nat, b'[j]? = if A.length ≤ j ∧ j < A.length + 4 then some (byteOf v (j - A.length))
      else (A ++ (le32 w ++ C))[j]?) : b' = A ++ (le32 v ++ C) := by
  have len (x : BitVec 32) : (le32 x).length = 4 := rfl
  apply List.ext_getElem?
  intro j
  rw [h j]
  split
  · next hj =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj.1
    have hk : k < 4 := by omega
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [len]; exact hk)]
    interval_cases k <;> simp [le32, byteOf]
  · next hj =>
    by_cases hlt : j < A.length
    · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
    · have h4 : A.length + 4 ≤ j := by omega
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by rw [len]; omega),
        List.getElem?_append_right (by omega), List.getElem?_append_right (by rw [len]; omega),
        len, len]

theorem next_multiple_of_four (x : Std.Usize) (h : x.val + 3 ≤ U32.max) :
    ∃ z, core.num.Usize.next_multiple_of x 4#usize = ok z ∧ z.val = (x.val + 3) / 4 * 4 := by
  have hv : (4#usize : Std.Usize).val = 4 := by simp
  have hmax := usize_max_ge
  unfold core.num.Usize.next_multiple_of
  rw [hv, ite_eq_right (by decide), show x.val + 4 - 1 = x.val + 3 by omega]
  have e := UScalar.tryMk_eq .Usize ((x.val + 3) / 4 * 4)
  split at e
  · next z hz => exact ⟨z, Result.match.isOk.mp hz, e.1⟩
  · exfalso
    apply e
    simp only [UScalar.inBounds]
    have := UScalar.max_def .Usize
    have : 0 < 2 ^ UScalarTy.Usize.numBits := Nat.two_pow_pos _
    have hu : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
    omega
  · exact e.elim

private theorem bind_step {α β : Type} {m : Result α} {a : α} {k : α → Result β} {z : Result β}
    (hm : m = ok a) (hk : k a = z) : Std.bind m k = z := by
  rw [hm, bind_ok]; exact hk

set_option maxHeartbeats 1600000 in
/-- **The extracted `emit_jump_table`.** It appends the dispatch stub through `r` (its `lea`
displacement pointing at the table), `ud2`, `pad < 4` zero bytes and `4 * n` zero bytes, and returns
the table's 4-aligned start. -/
theorem x86_emit_jumpTable (e : Em) (r : Std.U8) (n : Std.Usize)
    (h : e.buf.val.length + 24 + 4 * n.val ≤ U32.max) :
    ∃ (start : Std.U32) (e' : Em) (disp : BitVec 32) (add jmp : List Std.U8) (pad : Nat),
      encode.x86_64.emit_jump_table e r n = ok (start, e') ∧
      e'.buf.val = e.buf.val ++ (leaRipBytes r disp ++ (movsxdTableBytes 10#u8 r ++ (add ++ (jmp ++
        ([15#u8, 11#u8] ++ (List.replicate pad 0#u8 ++ List.replicate (4 * n.val) 0#u8)))))) ∧
      pad < 4 ∧ start.val % 4 = 0 ∧ start.val + 4 * n.val = e'.buf.val.length ∧
      ((e.buf.val.length + 7 : Nat) : Int) + disp.toInt = start.val ∧
      add.length = 3 ∧ decodeX86 (add.map (·.bv)) =
        some (x86RegAlu .Add (r.bv.setWidth 4) ((10#u8 : Std.U8).bv.setWidth 4)) ∧
      2 ≤ jmp.length ∧ jmp.length ≤ 3 ∧ decodeX86 (jmp.map (·.bv)) =
        some ⟨0, false, [0xFF], 4, some (.reg (r.bv.setWidth 4)), []⟩ := by
  have hmax := usize_max_ge
  have hum : UScalar.max .Usize = Usize.max := UScalar.max_USize_eq
  have hu : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
  have v4 : (4#usize : Std.Usize).val = 4 := by simp
  obtain ⟨p, e1, he1, hb1, hp⟩ := lea_rip_pos e r (by omega)
  have l1 : e1.buf.val.length = e.buf.val.length + 7 := by
    rw [hb1, List.length_append, leaRipBytes_length]
  obtain ⟨e2, he2, hb2⟩ := rex_emits e1 true 10#u8 10#u8 r false (by omega)
  rw [rexBytes_w] at hb2
  have l2 : e2.buf.val.length = e.buf.val.length + 8 := by rw [hb2]; simp [l1]
  obtain ⟨e3, he3, hb3⟩ := b_emits e2 99#u8 (by omega)
  have l3 : e3.buf.val.length = e.buf.val.length + 9 := by rw [hb3]; simp [l2]
  obtain ⟨e4, he4, hb4⟩ := b_emits e3 ⟨tableModrm 10#u8⟩ (by omega)
  have l4 : e4.buf.val.length = e.buf.val.length + 10 := by rw [hb4]; simp [l3]
  obtain ⟨e5, he5, hb5⟩ := b_emits e4 ⟨tableSib 10#u8 r⟩ (by omega)
  have l5 : e5.buf.val.length = e.buf.val.length + 11 := by rw [hb5]; simp [l4]
  obtain ⟨add, ⟨e6, he6, hb6⟩, addLen, addDec⟩ := alu_rr_spec e5 .Add r 10#u8 (by omega)
  have addLen' : add.length = 3 := addLen
  have l6 : e6.buf.val.length = e.buf.val.length + 14 := by rw [hb6]; simp [l5, addLen']
  obtain ⟨jmp, ⟨e7, he7, hb7⟩, jmpLen, jmpDec⟩ := jmp_reg_spec e6 r (by omega)
  have jmpLen2 : 2 ≤ jmp.length := by
    rcases jmp with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · exact absurd jmpDec (by simp [decodeX86])
    · exfalso
      have hall : ∀ a : BitVec 8, decodeX86 [a] ≠
          some ⟨0, false, [0xFF], 4, some (.reg (r.bv.setWidth 4)), []⟩ := by
        intro a hc
        have hop : ((decodeX86 [a]).map (·.op)) = some [0xFF#8] := by rw [hc]; rfl
        exact absurd hop (by clear hop hc; revert a; decide)
      exact hall _ jmpDec
    · simp
  have l7 : e7.buf.val.length = e.buf.val.length + 14 + jmp.length := by rw [hb7]; simp [l6]
  obtain ⟨e8a, he8a, hb8a⟩ := b_emits e7 15#u8 (by omega)
  have l8a : e8a.buf.val.length = e.buf.val.length + 15 + jmp.length := by
    rw [hb8a]; simp [l7]; omega
  obtain ⟨e8, he8, hb8⟩ := b_emits e8a 11#u8 (by omega)
  have l8 : e8.buf.val.length = e.buf.val.length + 16 + jmp.length := by
    rw [hb8]; simp [l8a]; omega
  have hud : encode.x86_64.X86Emitter.ud2 e7 = ok e8 := by
    unfold encode.x86_64.X86Emitter.ud2; rw [he8a, bind_ok, he8]
  have vlen : (alloc.vec.Vec.len e8.buf).val = e8.buf.val.length := by simp [alloc.vec.Vec.len]
  obtain ⟨start, hs, vs⟩ := next_multiple_of_four (alloc.vec.Vec.len e8.buf) (by rw [vlen]; omega)
  rw [vlen] at vs
  obtain ⟨i9, h9, v9⟩ := umul_ok (4#usize : Std.Usize) n (by rw [v4]; omega)
  obtain ⟨i10, h10, v10⟩ := uadd_ok start i9 (by rw [v9, v4]; omega)
  rw [v9, v4] at v10
  obtain ⟨v, hv, bv⟩ := result_spec_ok
    (alloc.vec.Vec.resize_spec core.clone.CloneU8 e8.buf i10 0#u8 rfl)
  have bv' : v.val = e8.buf.val ++ (List.replicate (start.val - e8.buf.val.length) 0#u8 ++
      List.replicate (4 * n.val) 0#u8) := by
    rw [bv, ← List.replicate_add]
    simp only [List.resize, ge_iff_le, Nat.zero_le, ite_true]
    rw [List.take_of_length_le (by omega)]
    congr 2
    omega
  obtain ⟨i11, h11, v11⟩ := uadd_ok p 4#usize (by rw [v4]; omega)
  rw [v4] at v11
  obtain ⟨i12, h12, v12⟩ := usub_ok start i11 (by omega)
  have vlen' : v.val.length = start.val + 4 * n.val := by
    rw [bv']; simp only [List.length_append, List.length_replicate]; omega
  obtain ⟨s2, hs2, -, get2⟩ := patch_u32_spec (alloc.vec.Vec.deref_mut v).1 p
    (UScalar.cast .U32 i12) (by
      show p.val + 4 ≤ v.val.length
      omega)
  have c12 : (UScalar.cast .U32 i12 : Std.U32).val = i12.val := u32_cast_len i12 _ rfl (by omega)
  have cs : (UScalar.cast .U32 start : Std.U32).val = start.val := u32_cast_len start _ rfl (by omega)
  have tail : v.val = (e.buf.val ++ [⟨rexByte true r 0#u8 0#u8⟩, 141#u8, ⟨modrmRip r⟩]) ++
      (le32 0 ++ (movsxdTableBytes 10#u8 r ++ (add ++ (jmp ++ ([15#u8, 11#u8] ++
        (List.replicate (start.val - e8.buf.val.length) 0#u8 ++
          List.replicate (4 * n.val) 0#u8)))))) := by
    rw [bv', hb8, hb8a, hb7, hb6, hb5, hb4, hb3, hb2, hb1]
    simp only [leaRipBytes, movsxdTableBytes, List.append_assoc, List.cons_append, List.nil_append]
  have patched : s2.val = (e.buf.val ++ [⟨rexByte true r 0#u8 0#u8⟩, 141#u8, ⟨modrmRip r⟩]) ++
      (le32 (UScalar.cast .U32 i12 : Std.U32).bv ++ (movsxdTableBytes 10#u8 r ++ (add ++ (jmp ++
        ([15#u8, 11#u8] ++ (List.replicate (start.val - e8.buf.val.length) 0#u8 ++
          List.replicate (4 * n.val) 0#u8)))))) := by
    refine patch_le32 (w := 0) fun j => ?_
    rw [get2 j, ← tail]
    have : p.val = (e.buf.val ++ [⟨rexByte true r 0#u8 0#u8⟩, 141#u8, ⟨modrmRip r⟩]).length := by
      rw [hp]; simp
    rw [this]
    rfl
  refine ⟨UScalar.cast .U32 start, { buf := (alloc.vec.Vec.deref_mut v).2 s2 },
    (UScalar.cast .U32 i12 : Std.U32).bv, add, jmp, start.val - e8.buf.val.length, ?_, ?_,
    by omega, by rw [cs]; omega, ?_, ?_, addLen', addDec, jmpLen2, jmpLen, jmpDec⟩
  · unfold encode.x86_64.emit_jump_table
    have hri : mach.reg_info .LinuxX86_64 = ok mach.X86_REGS := rfl
    have hs0 : mach.X86_REGS.s0 = 10#u8 := by simp [mach.X86_REGS]
    have m1 : ((⟨(10#u8 &&& 7#u8 : Std.U8).bv <<< 3⟩ : Std.U8) ||| 4#u8) = ⟨tableModrm 10#u8⟩ := by
      apply UScalar.eq_of_val_eq; rfl
    have m2 : (128#u8 ||| (⟨(10#u8 &&& 7#u8 : Std.U8).bv <<< 3⟩ : Std.U8) ||| (r &&& 7#u8)) =
        ⟨tableSib 10#u8 r⟩ := by
      apply UScalar.eq_of_val_eq; rfl
    simp (disch := decide) only [hri, bind_ok, hs0, he1, he2, he3, ushl_lit, lift, m1, he4, m2, he5,
      he6, he7, hud, hs, h9, h10, hv, h11, h12, hs2]
    -- `simp` stops at the `let (lea, e1) := (p, e1)`: run the rest one bind at a time.
    refine bind_step he2 (bind_step he3 (bind_step he4 (bind_step he5 (bind_step he6 ?_))))
    refine bind_step he7 (bind_step hud (bind_step hs (bind_step h10 (bind_step hv ?_))))
    exact bind_step h11 (bind_step h12 (bind_step hs2 rfl))
  · show s2.val = _
    rw [patched]
    simp only [leaRipBytes, List.append_assoc, List.cons_append, List.nil_append]
  · rw [cs]
    show _ = s2.val.length
    have := congrArg List.length patched
    have ht := congrArg List.length tail
    simp only [List.length_append, show ∀ w, (le32 w).length = 4 from fun _ => rfl] at this ht
    omega
  · rw [cs]
    have small : i12.val < 2 ^ 31 := by omega
    have : (UScalar.cast .U32 i12 : Std.U32).bv.toInt = i12.val := by
      rw [BitVec.toInt_eq_toNat_of_lt (by
        show 2 * (UScalar.cast .U32 i12 : Std.U32).val < 2 ^ 32
        rw [c12]; omega)]
      exact_mod_cast c12
    rw [this]
    omega

end BeamcProofs.Sim
