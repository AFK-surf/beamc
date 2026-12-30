/- Scalar conversions and bit-preserving moves between the scalar-double and general register files. -/
import BeamcProofs.Sim.MachToIsa.X86BlockMemory
import BeamcProofs.EncodeX86.Float

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach

theorem x86_movaps_block {bs d r} (hd : X86Fpr d.val) (hr : X86Fpr r.val)
    (dec : decodeX86 (bs.map (·.bv)) = some (movapsInst d r)) :
    BlockX86 bs (effOp (.MovRR d r)) := by
  intro code s m hf h _
  refine ⟨_, x86_run_one hf dec ExecX86.movaps, rfl, ?_⟩
  simpa only [RegsRelX86, effOp, xmm_rel h hr, X86St.adv] using xmm_write_keep h d (m.regs r.val) hd

theorem x86_movq_fg_block {bs d r} (hd : X86Fpr d.val) (hr : r.val < 16)
    (dec : decodeX86 (bs.map (·.bv)) = some
      ⟨0x66, true, [0x0F, 0x6E], d.bv.setWidth 4, some (.reg (r.bv.setWidth 4)), []⟩) :
    BlockX86 bs (effOp (.MovRR d r)) := by
  intro code s m hf h _
  refine ⟨_, x86_run_one hf dec ExecX86.movqFG, rfl, ?_⟩
  simpa only [RegsRelX86, effOp, x86_reg4 r hr, h.regs _ hr, X86St.adv] using
    xmm_write_keep h d (m.regs r.val) hd

theorem x86_movq_gf_block {bs d r} (hd : d.val < 16) (hr : X86Fpr r.val)
    (dec : decodeX86 (bs.map (·.bv)) = some
      ⟨0x66, true, [0x0F, 0x7E], r.bv.setWidth 4, some (.reg (d.bv.setWidth 4)), []⟩) :
    BlockX86 bs (effOp (.MovRR d r)) := by
  intro code s m hf h _
  refine ⟨_, x86_run_one hf dec ExecX86.movqGF, rfl, ?_⟩
  simpa only [RegsRelX86, effOp, xmm_rel h hr, X86St.adv] using x86_write_keep h d (m.regs r.val) hd


theorem x86_int_to_float_block {bs d r} (hd : X86Fpr d.val) (hr : r.val < 16)
    (dec : decodeX86 (bs.map (·.bv)) = some
      ⟨0xF2, true, [0x0F, 0x2A], d.bv.setWidth 4, some (.reg (r.bv.setWidth 4)), []⟩) :
    BlockX86 bs (effOp (.IntToFloat d r)) := by
  intro code s m hf h _
  refine ⟨_, x86_run_one hf dec ExecX86.cvtsi2sd, rfl, ?_⟩
  simpa only [RegsRelX86, effOp, x86_reg4 r hr, h.regs _ hr, X86St.adv] using
    xmm_write_keep h d (F64.ofSigned (m.regs r.val)) hd

theorem x86_float_to_int_block {bs d r} (hd : d.val < 16) (hr : X86Fpr r.val)
    (dec : decodeX86 (bs.map (·.bv)) = some
      ⟨0xF2, true, [0x0F, 0x2C], d.bv.setWidth 4, some (.reg (r.bv.setWidth 4)), []⟩) :
    BlockX86 bs (effOp (.FloatToInt d r)) (EffPre (.FloatToInt d r)) := by
  intro code s m hf h hv
  have hin : F64.truncInRange (s.xmm (r.bv.setWidth 4)) := by
    rw [xmm_rel h hr]
    exact hv
  refine ⟨_, x86_run_one hf dec (ExecX86.cvttsd2si hin), rfl, ?_⟩
  simpa only [RegsRelX86, effOp, xmm_rel h hr, X86St.adv] using
    x86_write_keep h d (F64.truncWord (m.regs r.val)) hd


/-- Clearing the lane with XORPS breaks the conversion's false dependency
on the old destination. The low lane is overwritten by CVTSI2SD next. -/
theorem xorps_self_spec (e : Em) (d : Std.U8) (h : e.buf.val.length + 4 ≤ U32.max) :
    Emits (encode.x86_64.X86Emitter.xorps e d d) e (rr2Bytes false 87#u8 d d false) ∧
      decodeX86 ((rr2Bytes false 87#u8 d d false).map (·.bv)) =
        some ⟨0, false, [0x0F, 0x57], d.bv.setWidth 4, some (.reg (d.bv.setWidth 4)), []⟩ := by
  refine ⟨?_, rr2_bytes_decode false 87#u8 d d false (by intro w; cases w <;> decide)⟩
  have hl := rexBytes_length false d 0#u8 d false
  unfold encode.x86_64.X86Emitter.xorps rr2Bytes
  simp (disch := decide) only [ushl_lit, lift, bind_ok]
  refine emits_bind (rex_emits e false d 0#u8 d false (by omega)) (fun e1 he1 => ?_)
  refine emits_bind (b_emits e1 15#u8 (by rw [he1]; simp; omega)) (fun e2 he2 => ?_)
  refine emits_bind (b_emits e2 87#u8 (by rw [he2, he1]; simp; omega)) (fun e3 he3 => ?_)
  apply emits_congr (b_emits e3 _ (by rw [he3, he2, he1]; simp; omega))
  congr 1

theorem x86_cleared_int_to_float_block {first second d r} (hd : X86Fpr d.val) (hr : r.val < 16)
    (hfirst : decodeX86 (first.map (·.bv)) = some
      ⟨0, false, [0x0F, 0x57], d.bv.setWidth 4, some (.reg (d.bv.setWidth 4)), []⟩)
    (hsecond : decodeX86 (second.map (·.bv)) = some
      ⟨0xF2, true, [0x0F, 0x2A], d.bv.setWidth 4, some (.reg (r.bv.setWidth 4)), []⟩) :
    BlockX86 (first ++ second) (effOp (.IntToFloat d r)) := by
  intro code s m hall h _
  obtain ⟨pre, post, hcode, hpc⟩ := hall
  let t := (s.writeXmm (d.bv.setWidth 4) 0).adv first.length
  have ht : t.pc = s.pc + first.length := rfl
  have h1 : X86BytesAt code s.pc first := ⟨pre, second ++ post, by simpa [List.append_assoc] using hcode, hpc⟩
  have h2 : X86BytesAt code t.pc second := ⟨pre ++ first, post,
    by simpa [List.append_assoc] using hcode, by simp [ht, hpc]⟩
  have hreg : RegsRelX86 (m.set d.val 0) t := xmm_write_keep h d 0 hd
  obtain ⟨u, hrun, hu, hrel⟩ := x86_int_to_float_block hd hr hsecond code t (m.set d.val 0) h2 hreg trivial
  refine ⟨u, (x86_run_one h1 hfirst ExecX86.xorpsSelf).trans hrun,
    by rw [hu, ht, List.length_append, Nat.add_assoc], ?_⟩
  have hne : r.val ≠ d.val := by have := hd.1; omega
  simpa only [effOp, MState.set, Function.update_of_ne hne, update_update] using hrel


/-- The selector places a noncommutative op in a separate destination when
its right operand would otherwise be overwritten. -/
def X86FloatBinLegal (op : mach.FloatBin) (d a b : Std.U8) : Prop :=
  d = a ∨ d ≠ b ∨ floatCommutes op = true

private theorem bin_commute (op : mach.FloatBin) (a b : BitVec 64) (h : floatCommutes op = true) :
    F64.binWord op a b = F64.binWord op b a ∧
      (F64.binEnabled op a b ↔ F64.binEnabled op b a) := by
  cases op
  · exact ⟨F64.binWord_add_comm a b, by simp [F64.binEnabled, and_comm]⟩
  · cases h
  · exact ⟨F64.binWord_mul_comm a b, by simp [F64.binEnabled, and_comm]⟩
  · cases h

private theorem x86_float_sd_block {bs op d r} (hd : X86Fpr d.val) (hr : X86Fpr r.val)
    (dec : decodeX86 (bs.map (·.bv)) = some (floatSDInst op d r)) :
    BlockX86 bs (effOp (.FloatBin op d d r)) (EffPre (.FloatBin op d d r)) := by
  intro code s m hf h hv
  have hvalid : F64.binEnabled op (s.xmm (d.bv.setWidth 4)) (s.xmm (r.bv.setWidth 4)) := by
    rw [xmm_rel h hd, xmm_rel h hr]
    exact hv
  refine ⟨_, x86_run_one hf dec (ExecX86.floatSD hvalid), rfl, ?_⟩
  simpa only [RegsRelX86, effOp, xmm_rel h hd, xmm_rel h hr, X86St.adv] using
    xmm_write_keep h d (F64.binWord op (m.regs d.val) (m.regs r.val)) hd

private theorem x86_float_copy_sd_block {first second op d a b}
    (hd : X86Fpr d.val) (ha : X86Fpr a.val) (hb : X86Fpr b.val) (hne : d ≠ b)
    (hfirst : decodeX86 (first.map (·.bv)) = some (movapsInst d a))
    (hsecond : decodeX86 (second.map (·.bv)) = some (floatSDInst op d b)) :
    BlockX86 (first ++ second) (effOp (.FloatBin op d a b)) (EffPre (.FloatBin op d a b)) := by
  intro code s m hall h hv
  obtain ⟨pre, post, hcode, hpc⟩ := hall
  have h1 : X86BytesAt code s.pc first :=
    ⟨pre, second ++ post, by simpa [List.append_assoc] using hcode, hpc⟩
  let mid := m.set d.val (m.regs a.val)
  obtain ⟨t, hrun, ht, hrel⟩ := x86_movaps_block hd ha hfirst code s m h1 h trivial
  have h2 : X86BytesAt code t.pc second :=
    ⟨pre ++ first, post, by simpa [List.append_assoc] using hcode, by simp [ht, hpc]⟩
  have hne' : b.val ≠ d.val := fun he => hne (UScalar.eq_of_val_eq he.symm)
  have hvalid : EffPre (.FloatBin op d d b) mid := by
    simpa only [EffPre, mid, MState.set, Function.update_self, Function.update_of_ne hne'] using hv
  obtain ⟨u, hr, hu, hfin⟩ :=
    x86_float_sd_block hd hb hsecond code t mid h2 hrel hvalid
  refine ⟨u, hrun.trans hr, by rw [hu, ht, List.length_append, Nat.add_assoc], ?_⟩
  simpa only [effOp, mid, MState.set, Function.update_self, Function.update_of_ne hne',
    update_update] using hfin

private theorem float_bin_paths (e : Em) (op : mach.FloatBin) (d a b : Std.U8)
    (h : X86FloatBinLegal op d a b) :
    e.float_bin op d a b =
      if d = a then e.float_sd op d b
      else if d = b then e.float_sd op d a
      else Aeneas.Std.bind (e.movaps d a) (fun mid => mid.float_sd op d b) := by
  let isAdd := match op with | .Add => true | _ => false
  have hAdd : mach.FloatBin.Insts.CoreCmpPartialEqFloatBin.eq op .Add = ok isAdd := by
    cases op <;>
      simp (config := {decide := true}) [isAdd, mach.FloatBin.Insts.CoreCmpPartialEqFloatBin.eq,
        mach.FloatBin.read_discriminant]
  have hComm : (if isAdd then ok true else mach.FloatBin.Insts.CoreCmpPartialEqFloatBin.eq op .Mul) =
      ok (floatCommutes op) := by
    cases op <;>
      simp (config := {decide := true}) [isAdd, floatCommutes, mach.FloatBin.Insts.CoreCmpPartialEqFloatBin.eq,
        mach.FloatBin.read_discriminant]
  unfold encode.x86_64.X86Emitter.float_bin
  rw [hAdd, bind_ok, hComm, bind_ok]
  by_cases ha : d = a
  · simp only [ite_eq_left ha]
  · by_cases hb : d = b
    · have comm := (h.resolve_left ha).resolve_left (fun hne => hne hb)
      simp only [ite_eq_right ha, ite_eq_left hb, comm, ↓reduceIte]
    · simp only [ite_eq_right ha, ite_eq_right hb, bne_iff_ne.mpr hb, ↓reduceIte]

/-- The emitted SSE2 sequence implements all selector-legal destination
alias cases, including the commutative operation with the operands swapped. -/
theorem x86_float_bin_block (e : Em) (op : mach.FloatBin) (d a b : Std.U8)
    (hd : X86Fpr d.val) (ha : X86Fpr a.val) (hb : X86Fpr b.val) (hlegal : X86FloatBinLegal op d a b)
    (h : e.buf.val.length + 10 ≤ U32.max) :
    ∃ bs, Emits (e.float_bin op d a b) e bs ∧ bs.length ≤ 10 ∧
      BlockX86 bs (effOp (.FloatBin op d a b)) (EffPre (.FloatBin op d a b)) := by
  rw [float_bin_paths e op d a b hlegal]
  by_cases hda : d = a
  · subst a
    rw [ite_eq_left (rfl : d = d)]
    obtain ⟨bs, he, hl, hdec⟩ := float_sd_spec e op d b (by omega)
    exact ⟨bs, he, by omega, x86_float_sd_block hd hb hdec⟩
  · rw [ite_eq_right hda]
    by_cases hdb : d = b
    · have hcomm := (hlegal.resolve_left hda).resolve_left (fun hne => hne hdb)
      subst b
      rw [ite_eq_left (rfl : d = d)]
      obtain ⟨bs, he, hl, hdec⟩ := float_sd_spec e op d a (by omega)
      refine ⟨bs, he, by omega, ?_⟩
      intro code s m hbytes hr hv
      obtain ⟨u, hrun, hu, hfin⟩ := x86_float_sd_block hd ha hdec code s m hbytes hr
        ((bin_commute op (m.regs a.val) (m.regs d.val) hcomm).2.mp hv)
      exact ⟨u, hrun, hu, by
        simpa only [effOp, (bin_commute op (m.regs d.val) (m.regs a.val) hcomm).1] using hfin⟩
    · rw [ite_eq_right hdb]
      let first := rr2Bytes false 40#u8 d a false
      have hl := rr2Bytes_bound false 40#u8 d a false
      obtain ⟨⟨mid, hm, hmid⟩, hd1⟩ := movaps_spec e d a (by omega)
      obtain ⟨second, ⟨e', he, hbytes⟩, hl2, hd2⟩ := float_sd_spec mid op d b (by
        rw [hmid, List.length_append]; omega)
      exact ⟨first ++ second, ⟨e', by rw [hm, bind_ok, he], by simp [first, hbytes, hmid, List.append_assoc]⟩,
        by simp only [first, List.length_append]; omega, x86_float_copy_sd_block hd ha hb hdb hd1 hd2⟩


private theorem x86_sqrt_sd_block {bs d a} (hd : X86Fpr d.val) (ha : X86Fpr a.val)
    (dec : decodeX86 (bs.map (·.bv)) = some
      ⟨0xF2, false, [0x0F, 0x51], d.bv.setWidth 4, some (.reg (a.bv.setWidth 4)), []⟩) :
    BlockX86 bs (effOp (.FloatSqrt d a)) (EffPre (.FloatSqrt d a)) := by
  intro code s m hf h hv
  have hvalid : F64.sqrtEnabled (s.xmm (a.bv.setWidth 4)) := by
    rw [xmm_rel h ha]
    exact hv
  refine ⟨_, x86_run_one hf dec (ExecX86.sqrtSD hvalid), rfl, ?_⟩
  simpa only [RegsRelX86, effOp, xmm_rel h ha, X86St.adv] using
    xmm_write_keep h d (F64.sqrtWord (m.regs a.val)) hd

/-- The two-instruction alias-free SQRTSD sequence copies the source lane
before taking the square root in place. -/
theorem x86_float_copy_sqrt_block {first second d a}
    (hd : X86Fpr d.val) (ha : X86Fpr a.val)
    (hfirst : decodeX86 (first.map (·.bv)) = some (movapsInst d a))
    (hsecond : decodeX86 (second.map (·.bv)) = some
      ⟨0xF2, false, [0x0F, 0x51], d.bv.setWidth 4, some (.reg (d.bv.setWidth 4)), []⟩) :
    BlockX86 (first ++ second) (effOp (.FloatSqrt d a)) (EffPre (.FloatSqrt d a)) := by
  intro code s m hall h hv
  obtain ⟨pre, post, hcode, hpc⟩ := hall
  have h1 : X86BytesAt code s.pc first :=
    ⟨pre, second ++ post, by simpa [List.append_assoc] using hcode, hpc⟩
  let mid := m.set d.val (m.regs a.val)
  obtain ⟨t, hrun, ht, hrel⟩ := x86_movaps_block hd ha hfirst code s m h1 h trivial
  have h2 : X86BytesAt code t.pc second :=
    ⟨pre ++ first, post, by simpa [List.append_assoc] using hcode, by simp [ht, hpc]⟩
  have hvalid : EffPre (.FloatSqrt d d) mid := by
    simpa only [EffPre, mid, MState.set, Function.update_self] using hv
  obtain ⟨u, hr, hu, hfin⟩ := x86_sqrt_sd_block hd hd hsecond code t mid h2 hrel hvalid
  refine ⟨u, hrun.trans hr, by rw [hu, ht, List.length_append, Nat.add_assoc], ?_⟩
  simpa only [effOp, mid, MState.set, Function.update_self, update_update] using hfin

theorem x86_float_in_place_sqrt_block {bs d} (hd : X86Fpr d.val)
    (dec : decodeX86 (bs.map (·.bv)) = some
      ⟨0xF2, false, [0x0F, 0x51], d.bv.setWidth 4, some (.reg (d.bv.setWidth 4)), []⟩) :
    BlockX86 bs (effOp (.FloatSqrt d d)) (EffPre (.FloatSqrt d d)) :=
  x86_sqrt_sd_block hd hd dec

theorem x86_float_condition {order : F64.Comparison} {c : mach.Cond} {r : Bool}
    (h : order.condition c = some r) :
    x86CondHolds (x86FloatFlags order) (condX86 c) = some r := by
  cases order <;> cases c <;> simp [F64.Comparison.condition] at h <;> cases h <;> decide

/-- The extracted comparison leaves the operand registers intact and sets the
x86 condition consumed by the floating branch or SETcc. -/
theorem x86_emit_float_cmp (e : Em) (st : encode.x86_64.OpsState)
    (ops : Slice mach.MachOp) (i : Std.Usize) (pb : Std.U32) (a b : Std.U8)
    (hop : ops.val[i.val]? = some (.FloatCmp a b)) (ha : X86Fpr a.val) (hb : X86Fpr b.val)
    (bound : e.buf.val.length + 5 ≤ U32.max) :
    ∃ e' bytes, encode.x86_64.emit_op e st ops i pb = ok (1#usize, e', st) ∧
      e'.buf.val = e.buf.val ++ bytes ∧
      ∀ code (s : X86St) (m : MState), X86BytesAt code s.pc bytes → RegsRelX86 m s →
        let order := F64.compareWords (m.regs a.val) (m.regs b.val)
        let next := ({ s with flags := x86FloatFlags order }).adv bytes.length
        (x86LTS code).step s none next ∧
          ∀ c r, order.condition c = some r → x86CondHolds next.flags (condX86 c) = some r := by
  obtain ⟨bytes, ⟨e', he, hbytes⟩, _, dec⟩ := ucomisd_spec e a b bound
  refine ⟨e', bytes, ?_, hbytes, ?_⟩
  · simp only [encode.x86_64.emit_op, slice_index_ok' ops i _ hop, bind_ok, he]
  · intro code s m atPC related order next
    refine ⟨?_, fun _ _ h => x86_float_condition h⟩
    have step := x86_step atPC dec ExecX86.ucomisd
    simpa only [next, order, xmm_rel related ha, xmm_rel related hb] using step

/-- `UCOMISD a, b` implements `MachOp::FloatCmp`: the flag source is the comparison order. -/
theorem x86_float_cmp_block {bs a b} (ha : X86Fpr a.val) (hb : X86Fpr b.val)
    (dec : decodeX86 (bs.map (·.bv)) = some
      ⟨0x66, false, [0x0F, 0x2E], a.bv.setWidth 4, some (.reg (b.bv.setWidth 4)), []⟩) :
    BlockX86 bs (effOp (.FloatCmp a b)) := by
  intro code s m hf h _
  refine ⟨_, x86_run_one hf dec ExecX86.ucomisd, rfl, h.tracked, by simp [effOp, MState.fcmp,
    MState.setFlags], h.mem, by simp [effOp, MState.fcmp, MState.setFlags], ?_⟩
  intro src hs
  simp only [effOp, MState.fcmp, MState.setFlags, Option.some.injEq] at hs
  subst hs
  simp [X86FlagSrcAgree, X86St.adv, xmm_rel h ha, xmm_rel h hb]

/-- SUBSD after the selector's MOVAPS copy implements self-subtraction.
The scratch and input must be distinct because both are named in SUBSD. -/
theorem x86_run_self_difference {code s first second} (dst src : Std.U8)
    (hd : X86Fpr dst.val) (hs : X86Fpr src.val) (different : dst ≠ src)
    (atPC : X86BytesAt code s.pc (first ++ second))
    (copy : decodeX86 (first.map (·.bv)) = some (movapsInst dst src))
    (sub : decodeX86 (second.map (·.bv)) = some (floatSDInst .Sub dst src)) :
    ∃ result, F64.SelfDifference (s.xmm (src.bv.setWidth 4)) result ∧
      Star (x86LTS code) s []
        (((s.writeXmm (dst.bv.setWidth 4) (s.xmm (src.bv.setWidth 4))).adv first.length
          |>.writeXmm (dst.bv.setWidth 4) result).adv second.length) := by
  obtain ⟨pre, post, hcode, hpc⟩ := atPC
  let d := dst.bv.setWidth 4
  let r := src.bv.setWidth 4
  let input := s.xmm r
  let mid := (s.writeXmm d input).adv first.length
  have atCopy : X86BytesAt code s.pc first :=
    ⟨pre, second ++ post, by simpa [List.append_assoc] using hcode, hpc⟩
  have atSub : X86BytesAt code mid.pc second :=
    ⟨pre ++ first, post, by simpa [List.append_assoc] using hcode, by simp [mid, X86St.adv, X86St.writeXmm, hpc]⟩
  have copyRun : Star (x86LTS code) s [] mid := x86_run_one atCopy copy ExecX86.movaps
  have same : mid.xmm d = input := by
    simp [mid, X86St.xmm, X86St.writeXmm, X86St.adv]
  have distinct : 32 + r.toNat ≠ 32 + d.toNat := by
    dsimp [r, d]
    rw [xmm_reg4 src hs, xmm_reg4 dst hd]
    exact fun h => different (UScalar.eq_of_val_eq h.symm)
  have saved : mid.xmm r = input := by
    simp [mid, X86St.xmm, X86St.writeXmm, X86St.adv, Function.update_of_ne distinct, input]
  by_cases finite : F64.finite input
  · have enabled : F64.binEnabled .Sub (mid.xmm d) (mid.xmm r) := by
      rw [same, saved]
      exact ⟨finite, finite, trivial⟩
    have run := x86_run_one atSub sub (ExecX86.floatSD enabled)
    rw [same, saved, F64.binWord_sub_self] at run
    exact ⟨0, by change F64.SelfDifference input 0; simp [F64.SelfDifference, finite], copyRun.trans run⟩
  · let nan : BitVec 64 := 0x7FF8000000000000
    have nanBits : F64.isNaN nan := by decide
    have nonfinite : ¬ F64.finite (mid.xmm d) := same.symm ▸ finite
    have run := x86_run_one atSub sub
      (ExecX86.subSDNonfiniteSelf (same.trans saved.symm) nonfinite nanBits)
    exact ⟨nan, by
      change F64.SelfDifference input nan
      simpa only [F64.SelfDifference, ite_eq_right finite] using nanBits, copyRun.trans run⟩

end BeamcProofs.Sim
