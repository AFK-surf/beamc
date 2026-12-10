/- x86-64 `FloatNeg`: `pcmpeqd fs1, fs1; psllq fs1, 63; [movaps d, s;] xorpd d, fs1`. -/
import BeamcProofs.Sim.MachToIsa.X86BlockFloat

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach

/-- Running two blocks back to back runs their composed effect. -/
theorem BlockX86.seq {b1 b2 : List Std.U8} {f g : MState → MState} {en en1 en2 : MState → Prop}
    (h1 : BlockX86 b1 f en1) (h2 : BlockX86 b2 g en2) (hen : ∀ m, en m → en1 m ∧ en2 (f m)) :
    BlockX86 (b1 ++ b2) (fun m => g (f m)) en := by
  intro code s m hall h hm
  obtain ⟨pre, post, hcode, hpc⟩ := hall
  have hb1 : X86BytesAt code s.pc b1 :=
    ⟨pre, b2 ++ post, by simpa [List.append_assoc] using hcode, hpc⟩
  obtain ⟨t, hrun, ht, hrel⟩ := h1 code s m hb1 h (hen m hm).1
  have hb2 : X86BytesAt code t.pc b2 :=
    ⟨pre ++ b1, post, by simpa [List.append_assoc] using hcode, by simp [ht, hpc]⟩
  obtain ⟨u, hr, hu, hfin⟩ := h2 code t (f m) hb2 hrel (hen m hm).2
  exact ⟨u, hrun.trans hr, by rw [hu, ht, List.length_append, Nat.add_assoc], hfin⟩

theorem BlockX86.mono {bs : List Std.U8} {f : MState → MState} {en en' : MState → Prop}
    (h : BlockX86 bs f en) (hen : ∀ m, en' m → en m) : BlockX86 bs f en' :=
  fun code s m hb hr hm => h code s m hb hr (hen m hm)

theorem BlockX86.congr {bs : List Std.U8} {f g : MState → MState} {en : MState → Prop}
    (h : BlockX86 bs f en) (hfg : ∀ m, en m → g m = f m) : BlockX86 bs g en := by
  intro code s m hb hr hm
  rw [hfg m hm]
  exact h code s m hb hr hm

/-- `pcmpeqd xmm15, xmm15` (`66 45 0F 76 FF`). -/
def fnegOnesBytes : List Std.U8 := [102#u8, 69#u8, 15#u8, 118#u8, 255#u8]

/-- `psllq xmm15, 63` (`66 41 0F 73 F7 3F`). -/
def fnegShiftBytes : List Std.U8 := [102#u8, 65#u8, 15#u8, 115#u8, 247#u8, 63#u8]

theorem fneg_ones_decode :
    decodeX86 (fnegOnesBytes.map (·.bv)) = some ⟨0x66, false, [0x0F, 0x76], 15, some (.reg 15), []⟩ := by
  decide

theorem fneg_shift_decode :
    decodeX86 (fnegShiftBytes.map (·.bv)) = some ⟨0x66, false, [0x0F, 0x73], 6, some (.reg 15), [63]⟩ := by
  decide

theorem pcmpeqdLow_self (a : BitVec 64) : pcmpeqdLow a a = BitVec.allOnes 64 := by
  simp only [pcmpeqdLow, ite_true]
  decide

private theorem fs1_rel {m s} (h : RegsRelX86 m s) (v : BitVec 64) :
    RegsRelX86 (m.set 47 v) (s.writeXmm 15 v) := by
  have := xmm_write_keep h (47#u8) v (by unfold X86Fpr; decide)
  rwa [show (47#u8 : Std.U8).bv.setWidth 4 = 15#4 by decide] at this

/-- The two mask instructions leave the binary64 sign bit in `fs1` (Mach register 47). -/
theorem x86_fneg_mask_block :
    BlockX86 (fnegOnesBytes ++ fnegShiftBytes) (fun m => m.set 47 signMask) := by
  intro code s m hall h _
  obtain ⟨pre, post, hcode, hpc⟩ := hall
  have hb1 : X86BytesAt code s.pc fnegOnesBytes :=
    ⟨pre, fnegShiftBytes ++ post, by simpa [List.append_assoc] using hcode, hpc⟩
  have step1 := x86_step hb1 fneg_ones_decode (ExecX86.pcmpeqd (n := fnegOnesBytes.length) (s := s))
  rw [pcmpeqdLow_self] at step1
  let t := (s.writeXmm 15 (BitVec.allOnes 64)).adv fnegOnesBytes.length
  have hb2 : X86BytesAt code t.pc fnegShiftBytes :=
    ⟨pre ++ fnegOnesBytes, post, by simpa [List.append_assoc] using hcode,
      by simp [t, X86St.adv, X86St.writeXmm, hpc]⟩
  have step2 := x86_step hb2 fneg_shift_decode (ExecX86.psllq (n := fnegShiftBytes.length) (s := t))
  have hx : t.xmm 15 = BitVec.allOnes 64 := by
    simp [t, X86St.xmm, X86St.adv, X86St.writeXmm]
  have hv : ∀ x : BitVec 64, x = BitVec.allOnes 64 →
      (if BitVec.toNat (63 : BitVec 8) < 64 then x <<< BitVec.toNat (63 : BitVec 8) else 0) =
        signMask := by
    rintro x rfl; decide
  have step2' : (x86LTS code).step t none ((t.writeXmm 15 signMask).adv fnegShiftBytes.length) := by
    rw [← hv _ hx]; exact step2
  refine ⟨_, Star.step step1 (Star.single step2'), ?_, ?_⟩
  · simp [t, X86St.adv, X86St.writeXmm, fnegOnesBytes, fnegShiftBytes] <;> omega
  · have := fs1_rel (fs1_rel h (BitVec.allOnes 64)) signMask
    simpa [t, RegsRelX86, X86St.adv, X86St.writeXmm, MState.set, Function.update_idem] using this

/-- `xorpd d, xmm15` with the sign mask in `fs1` flips the sign bit of `d`. -/
theorem x86_xorpd_fs1_block {bs : List Std.U8} {d : Std.U8} (hd : X86Fpr d.val)
    (dec : decodeX86 (bs.map (·.bv)) =
      some ⟨0x66, false, [0x0F, 0x57], d.bv.setWidth 4, some (.reg 15), []⟩) :
    BlockX86 bs (fun m => m.set d.val (m.regs d.val ^^^ m.regs 47)) := by
  intro code s m hf h _
  refine ⟨_, x86_run_one hf dec ExecX86.xorpd, rfl, ?_⟩
  have h47 : s.xmm 15 = m.regs 47 := h.tracked 47 (.inr (by unfold X86Fpr; decide))
  simpa only [RegsRelX86, xmm_rel h hd, h47, X86St.adv] using
    xmm_write_keep h d (m.regs d.val ^^^ m.regs 47) hd

private theorem regs_eq {m m' : MState} (h : m' = { m with regs := m'.regs }) (hr : m'.regs = m.regs) :
    m' = m := by rw [h, hr]

/-- The composed Mach effect of the expansion is `MState.floatNeg` with scratch 47. -/
private theorem fneg_eff (m : MState) {d s : Nat} (hd : d ≠ 47) (hs : s ≠ 47)
    (henv : m.fnegScratch = some 47) :
    (let m1 := m.set 47 signMask
     let m2 := m1.set d (m1.regs s)
     m2.set d (m2.regs d ^^^ m2.regs 47)) = m.floatNeg d s := by
  simp only [MState.floatNeg, henv, MState.set]
  congr 1
  funext r
  by_cases hrd : r = d
  · subst hrd; simp [Function.update, hd, hs]
  · by_cases hr47 : r = 47
    · subst hr47; simp [Function.update, hrd]
    · simp [Function.update, hrd, hr47]

/-- The x86-64 `FloatNeg` expansion implements `MState.floatNeg` with `fs1 = 47`. -/
theorem x86_floatNeg_block {mid post : List Std.U8} {d s : Std.U8}
    (hd : X86Fpr d.val) (hs : X86Fpr s.val)
    (hmid : (d = s ∧ mid = []) ∨
      (d ≠ s ∧ decodeX86 (mid.map (·.bv)) = some (movapsInst d s)))
    (hpost : decodeX86 (post.map (·.bv)) =
      some ⟨0x66, false, [0x0F, 0x57], d.bv.setWidth 4, some (.reg 15), []⟩) :
    BlockX86 (fnegOnesBytes ++ fnegShiftBytes ++ mid ++ post) (effOp (.FloatNeg d s))
      (fun m => EffPre (.FloatNeg d s) m ∧ m.env.fneg = some ⟨some 47⟩) := by
  have scratch {m : MState} (henv : m.env.fneg = some ⟨some 47⟩) : m.fnegScratch = some 47 := by
    simp [MState.fnegScratch, henv]
  rcases hmid with ⟨rfl, rfl⟩ | ⟨_, hmov⟩
  · rw [List.append_nil]
    refine BlockX86.congr (BlockX86.seq x86_fneg_mask_block (x86_xorpd_fs1_block hd hpost)
      (fun _ _ => ⟨trivial, trivial⟩)) ?_
    intro m hm
    have h47 := hm.1.2 47 (scratch hm.2)
    rw [effOp, ← fneg_eff m h47.1 h47.2 (scratch hm.2)]
    simp [MState.set]
  · have inner := BlockX86.seq (en := fun _ => True) x86_fneg_mask_block (x86_movaps_block hd hs hmov)
      (fun _ _ => ⟨trivial, trivial⟩)
    refine BlockX86.congr (BlockX86.seq inner (x86_xorpd_fs1_block hd hpost)
      (fun _ _ => ⟨trivial, trivial⟩)) ?_
    intro m hm
    have h47 := hm.1.2 47 (scratch hm.2)
    exact (fneg_eff m h47.1 h47.2 (scratch hm.2)).symm

theorem fneg_ones_emits (e : Em) (h : e.buf.val.length + 5 ≤ U32.max) :
    Emits (encode.x86_64.X86Emitter.pcmpeqd e encode.x86_64.XMM_FS1 encode.x86_64.XMM_FS1) e
      fnegOnesBytes := by
  unfold encode.x86_64.X86Emitter.pcmpeqd encode.x86_64.XMM_FS1
  exact emits_congr (sse_rr_emits e _ false _ _ _ h) (by decide)

theorem fneg_shift_emits (e : Em) (h : e.buf.val.length + 6 ≤ U32.max) :
    Emits (encode.x86_64.X86Emitter.psllq_ri e encode.x86_64.XMM_FS1 63#u8) e fnegShiftBytes := by
  unfold encode.x86_64.X86Emitter.psllq_ri encode.x86_64.XMM_FS1
  refine emits_congr (emits_bind (sse_rr_emits e _ false _ _ _ (by omega)) (fun e1 he1 =>
    b_emits e1 63#u8 (by
      have := rexBytes_length false 6#u8 0#u8 15#u8 false
      rw [he1]; simp; omega))) (by decide)

/-- The production per-op emitter's `FloatNeg` bytes run `MState.floatNeg` on x86-64
(`fs1 = 47`, `env.fneg = some ⟨some 47⟩`). -/
theorem x86_emit_floatNeg (e : Em) (st : encode.x86_64.OpsState) (ops : Slice mach.MachOp)
    (i : Std.Usize) (pb : Std.U32) (d s : Std.U8) (hop : ops.val[i.val]? = some (.FloatNeg d s))
    (hd : X86Fpr d.val) (hs : X86Fpr s.val) (h : e.buf.val.length + 21 ≤ U32.max) :
    ∃ e' bs, encode.x86_64.emit_op e st ops i pb = ok (1#usize, e', st) ∧
      e'.buf.val = e.buf.val ++ bs ∧ bs.length ≤ 21 ∧
      BlockX86 bs (effOp (.FloatNeg d s))
        (fun m => EffPre (.FloatNeg d s) m ∧ m.env.fneg = some ⟨some 47⟩) := by
  unfold encode.x86_64.emit_op
  rw [slice_index_ok' ops i _ hop, bind_ok]
  obtain ⟨e1, he1, hb1⟩ := fneg_ones_emits e (by omega)
  obtain ⟨e2, he2, hb2⟩ := fneg_shift_emits e1 (by rw [hb1]; simp [fnegOnesBytes]; omega)
  have hl2 : e2.buf.val.length = e.buf.val.length + 11 := by
    rw [hb2, hb1]; simp [fnegOnesBytes, fnegShiftBytes]
  have fs1 : (encode.x86_64.XMM_FS1).bv.setWidth 4 = 15#4 := by
    unfold encode.x86_64.XMM_FS1; decide
  by_cases halias : d = s
  · subst halias
    obtain ⟨bs, ⟨e4, he4, hb4⟩, hlen, hdec⟩ := xorpd_spec e2 d encode.x86_64.XMM_FS1 (by omega)
    rw [fs1] at hdec
    refine ⟨e4, fnegOnesBytes ++ fnegShiftBytes ++ [] ++ bs, ?_, ?_, ?_,
      x86_floatNeg_block hd hd (.inl ⟨rfl, rfl⟩) hdec⟩
    · simp [he1, he2, he4]
    · rw [hb4, hb2, hb1]; simp
    · simp [fnegOnesBytes, fnegShiftBytes]; omega
  · obtain ⟨⟨e3, he3, hb3⟩, hd3⟩ := movaps_spec e2 d s (by omega)
    have hl3 := rr2Bytes_bound false 40#u8 d s false
    obtain ⟨bs, ⟨e4, he4, hb4⟩, hlen, hdec⟩ := xorpd_spec e3 d encode.x86_64.XMM_FS1 (by
      rw [hb3, List.length_append, hl2]; omega)
    rw [fs1] at hdec
    refine ⟨e4, fnegOnesBytes ++ fnegShiftBytes ++ rr2Bytes false 40#u8 d s false ++ bs, ?_, ?_, ?_,
      x86_floatNeg_block hd hs (.inr ⟨halias, hd3⟩) hdec⟩
    · simp [he1, he2, halias, he3, he4]
    · rw [hb4, hb3, hb2, hb1]; simp
    · simp [fnegOnesBytes, fnegShiftBytes]; omega

end BeamcProofs.Sim
