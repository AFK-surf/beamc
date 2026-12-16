import BeamcProofs.Top.NativeXEntryX86Cert
import BeamcProofs.Sim.MachToIsa.VerifyEntryX86Shift

/-!
# The x-entry stubs past the argument registers from the certified validator (x86-64)

`x86_entry_stub_len_shift`: when `verify_encoded_layout` accepts and function `g` has
`6 ≤ nparams ≤ 256`, its x-entry stub at `xentry` is the six argument loads, the shift loop's
blocks (`shiftOps x86Cfg`, `expected_xentry_shift`), then `jmp rel32` to the function's text
offset; the same placement argument as `x86_entry_stub_len`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim.VerifyLocalX86

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach BeamcProofs.Top BeamcProofs.Sim
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.VerifyX86 (uadd_val from_residual_err)

theorem x86_entry_stub_bytes {B : List Std.U8} {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {exp : Slice Std.U32} {si si' : Std.Usize} {en en' : encode.verify.Entries}
    {f : mach.PhysMachFunction} {cf : encode.CompiledFunc}
    (h : encode.verify.x86_entry prog out prims w fi exp si en = ok (.Ok (), w', si', en'))
    (hf : prog.functions.val[fi.val]? = some f) (hcf : out.funcs.val[fi.val]? = some cf)
    (hxe : cf.xentry ≠ 0#u32) (hfi : fi.val ≤ U32.max)
    (htext : out.text.val.length ≤ U32.max)
    (hstub : ∀ b fx, encode.x86_64.expected_entry fi f 1#u8 = ok (b, fx) →
      ∃ p : Std.U32, b.val = B ++ jmp32Bytes 0 ∧ p.val = B.length + 1 ∧
        fx.val = [⟨p, UScalar.cast .U32 fi⟩]) :
    ∃ de : BitVec 32,
      X86BytesAt out.text.val cf.xentry.val (B ++ jmp32Bytes de) ∧
      x86Target (cf.xentry.val + B.length) 5 de = some cf.text_offset.val ∧
      ∀ b' fx', encode.x86_64.expected_entry fi f 1#u8 = ok (b', fx') →
        b'.val.length = B.length + 5 := by
  obtain ⟨b, fx, w0, w1, hex, hceb⟩ := x86_entry_xentry h hf hcf hxe
  obtain ⟨p, hb, hp, hfx⟩ := hstub _ _ hex
  obtain ⟨hle, hbytes, hflds⟩ := check_entry_bytes_spec hceb
  simp only [alloc.vec.Vec.deref, Slice.from_val] at hle hbytes hflds
  set L := B.length with hL
  have hfv : (UScalar.cast .U32 fi).val = fi.val := by
    rw [UScalar.cast_val_eq]; simp; rw [U32.max_eq] at hfi; omega
  obtain ⟨q, cf', hq, hcf', htg⟩ := hflds ⟨p, UScalar.cast .U32 fi⟩ (by rw [hfx]; simp)
  simp only [hfv] at hcf'
  rw [hcf, Option.some.injEq] at hcf'
  subst hcf'
  obtain ⟨d, hle4, hbyt, htv⟩ := VerifyBranchLayoutX86.x86_target_val
    (by simpa [alloc.vec.Vec.deref] using htext) htg
  simp only [alloc.vec.Vec.deref, Slice.from_val] at hle4 hbyt
  have hbl : b.val.length = L + 5 := by rw [hb]; simp [jmp32Bytes, le32, hL]
  have hqv : q.val = cf.xentry.val + L + 1 := by simp only at hq; rw [hq, hp]; omega
  refine ⟨d.bv, x86BytesAt_of_prefix (VerifyEnvPrim.prefix_of_getElem? ?_ fun x hx => ?_)
    (by omega), ?_, fun b' fx' hex' => ?_⟩
  · simp [jmp32Bytes, le32, ← hL]; omega
  · rw [List.getElem?_drop]
    have hxl : x < L + 5 := by simpa [jmp32Bytes, le32, ← hL] using hx
    by_cases hfld : L + 1 ≤ x
    · have hk : x - (L + 1) < 4 := by omega
      have := hbyt (x - (L + 1)) hk
      rw [show q.val + (x - (L + 1)) = cf.xentry.val + x by omega] at this
      rw [this]
      simp only [List.getElem?_append_right (by omega : L ≤ x), jmp32Bytes, ← hL]
      rw [show x - L = (x - (L + 1)) + 1 by omega]
      simp
    · have hnf : ¬ InFixup fx.val x := by
        rintro ⟨ff, hm, h1, h2⟩
        rw [hfx] at hm; simp at hm; subst hm; rw [hp] at h1; omega
      rw [hbytes x (by omega) hnf, hb]
      by_cases hxL : x < L
      · rw [List.getElem?_append_left hxL, List.getElem?_append_left hxL]
      · have : x = L := by omega
        subst this
        rw [List.getElem?_append_right (le_refl _), List.getElem?_append_right (le_refl _)]
        simp [jmp32Bytes]
  · unfold x86Target
    have hv : ((cf.xentry.val + L : Nat) : Int) + ((5 : Nat) : Int) + d.bv.toInt =
        (cf.text_offset.val : Int) := by push_cast; omega
    dsimp only
    rw [hv]
    simp
  · rw [hex] at hex'
    have e := Result.ok_injective hex'
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e
    exact hbl


/-- **The x-entry stub of a function with `6 ≤ nparams ≤ 256`**, placed by the validator: the
six argument loads, the shift loop's blocks (`shiftOps x86Cfg`), then `jmp rel32` to its text. -/
theorem x86_entry_stub_len_shift {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {exp : Slice Std.U32} {si si' : Std.Usize} {en en' : encode.verify.Entries}
    {f : mach.PhysMachFunction} {cf : encode.CompiledFunc}
    (h : encode.verify.x86_entry prog out prims w fi exp si en = ok (.Ok (), w', si', en'))
    (hf : prog.functions.val[fi.val]? = some f) (hcf : out.funcs.val[fi.val]? = some cf)
    (hxe : cf.xentry ≠ 0#u32) (h6 : 6 ≤ f.nparams.val) (hn : f.nparams.val ≤ 256)
    (hfi : fi.val ≤ U32.max) (htext : out.text.val.length ≤ U32.max) :
    ∃ (bss : Nat → List Std.U8) (sb : List (List Std.U8 × mach.MachOp)) (de : BitVec 32),
      (∀ k < 6, XEntryLoad k (bss k)) ∧ (∀ e ∈ sb, BlockInX86 e.1 (effOp e.2)) ∧
      sb.map (·.2) = MachEv.shiftOps x86Cfg 15#u8 10#u8 11#u8 (f.nparams.val - 6) ∧
      X86BytesAt out.text.val cf.xentry.val
        ((List.range 6).flatMap bss ++ sb.flatMap (·.1) ++ jmp32Bytes de) ∧
      x86Target (cf.xentry.val + ((List.range 6).flatMap bss ++ sb.flatMap (·.1)).length) 5 de =
        some cf.text_offset.val := by
  obtain ⟨b0, fx0, -, -, hex0, -⟩ := x86_entry_xentry h hf hcf hxe
  obtain ⟨bss, sb, p0, hloads, hblk, hops, hb0, hp0, hfx0⟩ := expected_xentry_shift h6 hn hex0
  obtain ⟨de, hbytes, htgt, -⟩ := x86_entry_stub_bytes
    (B := (List.range 6).flatMap bss ++ sb.flatMap (·.1)) h hf hcf hxe hfi htext
    (fun b fx hex => by
      rw [hex0] at hex
      have e := Result.ok_injective hex
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨p0, hb0, hp0, hfx0⟩)
  exact ⟨bss, sb, de, hloads, hblk, hops, hbytes, htgt⟩

end BeamcProofs.Sim.VerifyLocalX86
