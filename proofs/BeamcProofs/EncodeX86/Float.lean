/- The scalar-double encoder's operand fields and multi-instruction alias handling. -/
import BeamcProofs.EncodeX86.RR2
import BeamcProofs.EncodeX86.FloatMemory

open Aeneas Aeneas.Std Result

namespace BeamcProofs.X86

open beamc_core BeamcProofs
open encode.x86_64 (X86Emitter)

def movapsInst (d s : Std.U8) : Inst :=
  ⟨0, false, [0x0F, 0x28], d.bv.setWidth 4, some (.reg (s.bv.setWidth 4)), []⟩

def floatSDInst (op : mach.FloatBin) (d s : Std.U8) : Inst :=
  ⟨0xF2, false, [0x0F, sdOpcode op], d.bv.setWidth 4, some (.reg (s.bv.setWidth 4)), []⟩

theorem movaps_spec (e : Em) (d s : Std.U8) (h : e.buf.val.length + 4 ≤ U32.max) :
    Emits (X86Emitter.movaps e d s) e (rr2Bytes false 40#u8 d s false) ∧
      decodeX86 ((rr2Bytes false 40#u8 d s false).map (·.bv)) = some (movapsInst d s) := by
  refine ⟨?_, rr2_bytes_decode false 40#u8 d s false (by intro w; cases w <;> decide)⟩
  have hl := rexBytes_length false d 0#u8 s false
  unfold X86Emitter.movaps rr2Bytes
  simp (disch := decide) only [ushl_lit, lift, bind_ok]
  refine emits_bind (rex_emits e false d 0#u8 s false (by omega)) (fun e1 he1 => ?_)
  refine emits_bind (b_emits e1 15#u8 (by rw [he1]; simp; omega)) (fun e2 he2 => ?_)
  refine emits_bind (b_emits e2 40#u8 (by rw [he2, he1]; simp; omega)) (fun e3 he3 => ?_)
  apply emits_congr (b_emits e3 _ (by rw [he3, he2, he1]; simp; omega))
  congr 1

theorem xorpd_spec (e : Em) (d s : Std.U8) (h : e.buf.val.length + 5 ≤ U32.max) :
    ∃ bs, Emits (X86Emitter.xorpd e d s) e bs ∧ bs.length ≤ 5 ∧
      decodeX86 (bs.map (·.bv)) =
        some ⟨0x66, false, [0x0F, 0x57], d.bv.setWidth 4, some (.reg (s.bv.setWidth 4)), []⟩ :=
  sse_rr_spec e 102#u8 false 87#u8 d s (by decide) (by intro w; cases w <;> decide) h

/-- The commutative cases are precisely the arithmetic ops the emitter may swap. -/
def floatCommutes : mach.FloatBin → Bool
  | .Add | .Mul => true
  | _ => false

def floatBinInsts (op : mach.FloatBin) (d l r : Std.U8) : List Inst :=
  if d = l then [floatSDInst op d r]
  else if d = r then
    if floatCommutes op then [floatSDInst op d l]
    else [movapsInst encode.x86_64.XMM_FS1 l, floatSDInst op encode.x86_64.XMM_FS1 r,
      movapsInst d encode.x86_64.XMM_FS1]
  else [movapsInst d l, floatSDInst op d r]

private theorem float_bin_action (e : Em) (op : mach.FloatBin) (d l r : Std.U8) :
    X86Emitter.float_bin e op d l r =
      if d = l then e.float_sd op d r
      else if d = r then
        if floatCommutes op then e.float_sd op d l
        else (do
          let e1 ← e.movaps encode.x86_64.XMM_FS1 l
          let e2 ← e1.float_sd op encode.x86_64.XMM_FS1 r
          e2.movaps d encode.x86_64.XMM_FS1)
      else (do
        let e1 ← e.movaps d l
        e1.float_sd op d r) := by
  let isAdd := match op with | .Add => true | _ => false
  have hAdd : mach.FloatBin.Insts.CoreCmpPartialEqFloatBin.eq op .Add = ok isAdd := by
    cases op <;>
      simp (config := {decide := true}) [isAdd, floatCommutes, mach.FloatBin.Insts.CoreCmpPartialEqFloatBin.eq,
        read_discriminant, mach.FloatBin.read_discriminant] <;> decide
  have hComm : (if isAdd then ok true else mach.FloatBin.Insts.CoreCmpPartialEqFloatBin.eq op .Mul) =
      ok (floatCommutes op) := by
    cases op <;>
      simp (config := {decide := true}) [isAdd, floatCommutes, mach.FloatBin.Insts.CoreCmpPartialEqFloatBin.eq,
        read_discriminant, mach.FloatBin.read_discriminant] <;> decide
  unfold X86Emitter.float_bin
  rw [hAdd, bind_ok, hComm, bind_ok]
  by_cases hl : d = l
  · simp only [ite_eq_left hl]
  · by_cases hr : d = r
    · have hn : (d != r) = false := by simp [hr]
      simp only [ite_eq_right hl, ite_eq_left hr, hn, Bool.false_eq_true, ↓reduceIte]
    · have hn : (d != r) = true := bne_iff_ne.mpr hr
      simp only [ite_eq_right hl, ite_eq_right hr, hn, ↓reduceIte]

/-- Exact instruction boundaries, including the three-instruction XMM15 path for
a noncommutative op with the destination aliasing the right operand. -/
theorem float_bin_spec (e : Em) (op : mach.FloatBin) (d l r : Std.U8)
    (h : e.buf.val.length + 13 ≤ U32.max) :
    ∃ chunks : List (List Std.U8), Emits (X86Emitter.float_bin e op d l r) e chunks.flatten ∧
      chunks.flatten.length ≤ 13 ∧
      chunks.map (fun bs => decodeX86 (bs.map (·.bv))) = (floatBinInsts op d l r).map some := by
  rw [float_bin_action]
  by_cases hl : d = l
  · simp only [floatBinInsts, ite_eq_left hl]
    obtain ⟨bs, he, hlen, hdec⟩ := float_sd_spec e op d r (by omega)
    exact ⟨[bs], by simpa using he, by simpa using (show bs.length ≤ 13 by omega),
      by simp [hdec, floatSDInst]⟩
  by_cases hr : d = r
  · by_cases hc : floatCommutes op = true
    · simp only [floatBinInsts, ite_eq_right hl, ite_eq_left hr, hc, ↓reduceIte]
      obtain ⟨bs, he, hlen, hdec⟩ := float_sd_spec e op d l (by omega)
      exact ⟨[bs], by simpa using he, by simpa using (show bs.length ≤ 13 by omega),
        by simp [hdec, floatSDInst]⟩
    · simp only [floatBinInsts, ite_eq_right hl, ite_eq_left hr, ite_eq_right hc]
      let t := encode.x86_64.XMM_FS1
      let bs1 := rr2Bytes false 40#u8 t l false
      have hl1 := rr2Bytes_bound false 40#u8 t l false
      obtain ⟨⟨e1, he1, hb1⟩, hd1⟩ := movaps_spec e t l (by omega)
      obtain ⟨bs2, ⟨e2, he2, hb2⟩, hl2, hd2⟩ := float_sd_spec e1 op t r (by
        rw [hb1]; simp only [List.length_append]; omega)
      let bs3 := rr2Bytes false 40#u8 d t false
      have hl3 := rr2Bytes_bound false 40#u8 d t false
      obtain ⟨⟨e3, he3, hb3⟩, hd3⟩ := movaps_spec e2 d t (by
        rw [hb2, hb1]; simp only [List.length_append]; omega)
      exact ⟨[bs1, bs2, bs3], ⟨e3, by
        change Aeneas.Std.bind (e.movaps t l)
          (fun z => Aeneas.Std.bind (z.float_sd op t r) (fun z' => z'.movaps d t)) = ok e3
        rw [he1, bind_ok, he2, bind_ok, he3],
        by simp [bs1, bs3, hb1, hb2, hb3, List.append_assoc]⟩,
        by simp only [List.flatten_cons, List.flatten_nil, List.length_append, List.length_nil,
          bs1, bs3]; omega, by simp [bs1, bs3, hd1, hd2, hd3, floatSDInst, t]⟩
  · simp only [floatBinInsts, ite_eq_right hl, ite_eq_right hr]
    let bs1 := rr2Bytes false 40#u8 d l false
    have hl1 := rr2Bytes_bound false 40#u8 d l false
    obtain ⟨⟨e1, he1, hb1⟩, hd1⟩ := movaps_spec e d l (by omega)
    obtain ⟨bs2, ⟨e2, he2, hb2⟩, hl2, hd2⟩ := float_sd_spec e1 op d r (by
      rw [hb1]; simp only [List.length_append]; omega)
    exact ⟨[bs1, bs2], ⟨e2, by simp only [he1, he2, bind_ok],
      by simp [bs1, hb1, hb2, List.append_assoc]⟩,
      by simp only [List.flatten_cons, List.flatten_nil, List.length_append, List.length_nil, bs1]; omega,
      by simp [bs1, hd1, hd2, floatSDInst]⟩

end BeamcProofs.X86
