/-
AArch64 `FrameEnter` / `FrameExit` / `Ret` on the ISA model (the shared runs are in
`A64FrameCore.lean`).
-/
import BeamcProofs.Sim.MachToIsa.A64FrameCore

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec.Mach

/-! ## `FrameEnter` -/

/-- The registers a frame saves, in ascending slot order: the masked CSRs, then `x30` (LR). -/
def a64FrameSaves (mask : Nat) : List Nat := selCsrs a64CsrList mask ++ [30]

/-- Offset (from the post-`FrameEnter` SP) of the first save slot: slot `k` of
`a64FrameSaves mask` lives at `a64SlotBase frame mask + 8k`, i.e. CSR `k` of `n` at
`frame - 8 (n + 1 - k)` and LR at `frame - 8`. -/
def a64SlotBase (frame mask : Nat) : Nat := frame - 8 * ((selCsrs a64CsrList mask).length + 1)

/-- Frame sizes the frame proofs cover: nonzero, 16-byte multiples, room for the save slots,
at most `32768` (`mach::MAX_FRAME_BYTES` is `32752`); 16-byte multiples keep SP aligned. -/
structure A64FrameOk (frame mask : Nat) : Prop where
  ne : frame ≠ 0
  /-- SP stays 16-aligned after the frame is allocated (the SP-based `STP`/`LDP` would fault on
  hardware otherwise; the ISA model does not check alignment). -/
  al : frame % 16 = 0
  room : 8 * ((selCsrs a64CsrList mask).length + 1) ≤ frame
  le : frame ≤ 32768

theorem selCsrs_len7 (mask : Nat) : (selCsrs a64CsrList mask).length ≤ 7 :=
  selCsrs_length_le a64CsrList mask

theorem layout_of_loop0 (mask : Std.U8) (csrs : Std.Array Std.U8 7#usize) (n : Std.Usize)
    (hn : n.val = (selCsrs a64CsrList mask.val).length)
    (hmap : csrs.val.map (fun c : Std.U8 => c.val) = selCsrs a64CsrList mask.val ++
        List.replicate (7 - n.val) 0) (base : Std.I32) (hb0 : 0 ≤ base.val)
    (hb8 : base.val % 8 = 0) (htop : base.val + 8 * n.val ≤ 32760) :
    SlotLayout csrs n base (selCsrs a64CsrList mask.val) := by
  have hn7 := selCsrs_len7 mask.val
  refine ⟨hn.symm, by omega, ?_, ?_, ?_, hb0, hb8, htop⟩
  · intro j hj
    have := congrArg (fun l => l[j]?) hmap
    simp only [List.getElem?_map] at this
    rw [List.getElem?_eq_getElem (by rw [arr7_len]; omega),
      List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)] at this
    simpa using this
  · intro r hr
    have := selCsrs_mem _ _ _ hr
    simp [a64CsrList] at this; omega
  · exact (selCsrs_sublist a64CsrList mask.val).nodup (by decide)

theorem frame_i32 (frame : Std.U32) (h : frame.val ≤ 32768) :
    (UScalar.hcast .I32 frame).val = frame.val := hcast_i32_small frame (by omega)


theorem selCsrs_zero : selCsrs a64CsrList 0 = [] := by decide

theorem mask_val_zero (m : Std.U8) (h : m = 0#u8) : m.val = 0 := by rw [h]; rfl

theorem mask_val_ne (m : Std.U8) (h : ¬ m = 0#u8) : m.val ≠ 0 := by
  intro h0; apply h; apply UScalar.eq_of_val_eq; rw [h0]; rfl

/-- **`FrameEnter frame`** (`frame ≠ 0`): the extracted `emit_op` appends `sp_adjust` (one or two
`sub sp, sp, #imm`) and the save words (`stp`/`str` of the masked CSRs and LR); run from any
state they lower `SP` by `frame` and store `a64FrameSaves mask` at the slots
`sp' + a64SlotBase frame mask + 8k`, changing no register, flag or other byte. -/
theorem a64_emit_frameEnter (e : encode.aarch64.A64Emitter) (st : encode.aarch64.OpsState)
    (ops : Slice mach.MachOp) (i : Std.Usize) (pb : Std.U32) (frame : Std.U32)
    (hop : ops.val[i.val]? = some (.FrameEnter frame))
    (hf : A64FrameOk frame.val st.saved_csr_mask.val)
    (hbuf : e.buf.val.length + 128 ≤ U32.max) :
    ∃ e' ws, encode.aarch64.emit_op e st ops i pb = ok (1#usize, e', st) ∧
      e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length ≤ 12 ∧ (∀ w ∈ ws, A64Falls w) ∧
      ∀ code (s : A64St), CodeAt code s.pc ws → Star (a64LTS code) s []
        { s with pc := s.pc + 4 * ws.length, sp := s.sp - BitVec.ofNat 64 frame.val,
                 mem := storeSeq s.mem (s.sp - BitVec.ofNat 64 frame.val)
                   (a64SlotBase frame.val st.saved_csr_mask.val)
                   ((a64FrameSaves st.saved_csr_mask.val).map s.x) } := by
  have hfv := frame_i32 frame hf.le
  have hroom := hf.room; have hal : frame.val % 8 = 0 := (by have := hf.al; omega); have hle := hf.le; have hne0 := hf.ne
  have hn7 := selCsrs_len7 st.saved_csr_mask.val
  obtain ⟨e1, ws1, he1, hb1, hl1, hf1, hr1⟩ := sp_adjust_run e true frame hf.ne (by omega) (by omega)
  have hbuf1 : e1.buf.val.length + 64 ≤ U32.max := by rw [hb1, List.length_append, flat_len]; omega
  have combine : ∀ ws2, StoresRun ws2 (a64SlotBase frame.val st.saved_csr_mask.val)
      (a64FrameSaves st.saved_csr_mask.val) → (∀ w ∈ ws1 ++ ws2, A64Falls w) ∧
      ∀ code (s : A64St), CodeAt code s.pc (ws1 ++ ws2) →
      Star (a64LTS code) s []
        { s with pc := s.pc + 4 * (ws1 ++ ws2).length, sp := s.sp - BitVec.ofNat 64 frame.val,
                 mem := storeSeq s.mem (s.sp - BitVec.ofNat 64 frame.val)
                   (a64SlotBase frame.val st.saved_csr_mask.val)
                   ((a64FrameSaves st.saved_csr_mask.val).map s.x) } := by
    intro ws2 h2
    refine ⟨a64Falls_append hf1 h2.1, ?_⟩
    intro code s hc
    obtain ⟨hc1, hc2⟩ := codeAt_append hc
    have r1 := hr1 code s hc1
    let s1 : A64St := { s with pc := s.pc + 4 * ws1.length, sp := spMove true s.sp frame.val }
    have r2 := h2.2 code s1 hc2
    refine star_eq (star_trans0 r1 r2) ?_
    simp only [s1, spMove, ite_true, List.length_append]
    congr 1; ring
  have hnz : (frame != 0#u32) = true := by
    simp only [bne_iff_ne, ne_eq]; intro h; apply hne0; rw [h]; rfl
  unfold encode.aarch64.emit_op
  rw [slice_index_ok' ops i _ hop, bind_ok]
  dsimp only
  rw [if_pos hnz, he1, bind_ok]
  by_cases hm : st.saved_csr_mask = 0#u8
  · have hm0 := mask_val_zero _ hm
    rw [if_pos hm]
    obtain ⟨o, ho, vo⟩ := isub_ok (UScalar.hcast .I32 frame) 8#i32 (by
      simp only [IScalar.inBounds, hfv]; simp [I32.min, I32.max, I32.numBits]; omega)
    have vo' : o.val = frame.val - 8 := by rw [vo, hfv]; simp
    obtain ⟨e2, w, he2, hb2, hr2⟩ := store_slot e1 encode.aarch64.LR o (by rw [lr_val]; omega)
      ⟨by omega, by omega, by omega⟩ (by omega)
    simp only [lift, bind_ok, ho, he2]
    refine ⟨e2, ws1 ++ [w], rfl, by rw [hb2, hb1]; simp, by simp; omega, ?_⟩
    apply combine
    simp only [a64SlotBase, a64FrameSaves, hm0, selCsrs_zero, List.nil_append, List.length_nil]
    rw [lr_val] at hr2
    convert hr2 using 2; omega
  · rw [if_neg hm]
    obtain ⟨csrs, n, hl0, hn, hmap⟩ := csr_loop0 st.saved_csr_mask
    set L := selCsrs a64CsrList st.saved_csr_mask.val with hL
    have hnv : (UScalar.hcast .I32 n).val = n.val := hcast_i32_small n (by omega)
    obtain ⟨i3, h3, v3⟩ := iadd_ok (UScalar.hcast .I32 n) 1#i32 (by
      simp only [IScalar.inBounds, hnv]; simp [I32.min, I32.max, I32.numBits]; omega)
    obtain ⟨i4, h4, v4⟩ := imul_ok 8#i32 i3 (by rw [v3, hnv]; simp [I32.min, I32.numBits]; omega)
      (by rw [v3, hnv]; simp [I32.max, I32.numBits]; omega)
    obtain ⟨base, hbase, vbase⟩ := isub_ok (UScalar.hcast .I32 frame) i4 (by
      simp only [IScalar.inBounds, hfv, v4, v3, hnv]; simp [I32.min, I32.max, I32.numBits]; omega)
    have vb : base.val = frame.val - 8 * (n.val + 1) := by rw [vbase, hfv, v4, v3, hnv]; simp
    have hlay := layout_of_loop0 st.saved_csr_mask csrs n hn hmap base (by rw [vb]; omega)
      (by rw [vb]; omega) (by rw [vb]; omega)
    obtain ⟨e2, k, ws2, hl1, hk1, hk2, hb2, hwl2, hr2⟩ := enter_loop1 e1 csrs n base L hlay hbuf1
    have hbase_nat : base.val.toNat = a64SlotBase frame.val st.saved_csr_mask.val := by
      rw [vb, a64SlotBase, ← hn]; omega
    have hbuf2 : e2.buf.val.length + 8 ≤ U32.max := by
      rw [hb2, List.length_append, flat_len]; omega
    simp only [hl0, lift, bind_ok, uncurry_apply_pair]
    simp only [h3, h4, hbase, hl1, bind_ok, uncurry_apply_pair]
    by_cases hkn : k < n
    · have hkn' : k.val + 1 = n.val := by have : k.val < n.val := hkn; omega
      rw [if_pos hkn]
      obtain ⟨o, ho, vo⟩ := isub_ok (UScalar.hcast .I32 frame) 16#i32 (by
        simp only [IScalar.inBounds, hfv]; simp [I32.min, I32.max, I32.numBits]; omega)
      have vo' : o.val = frame.val - 16 := by rw [vo, hfv]; simp
      have hoff : o.val.toNat = a64SlotBase frame.val st.saved_csr_mask.val + 8 * k.val := by
        rw [vo', a64SlotBase, ← hn]; omega
      obtain ⟨c, hc, vc, hc31⟩ := csrs_index csrs n base L hlay k hkn
      have hLk : L = L.take k.val ++ [L[k.val]'(by rw [hlay.len]; exact hkn)] := by
        have := take_add_one L k.val (by rw [hlay.len]; exact hkn)
        have hk1L : k.val + 1 = L.length := by rw [hlay.len]; exact hkn'
        rw [hk1L, List.take_length] at this
        exact this
      have hsaves : a64FrameSaves st.saved_csr_mask.val =
          L.take k.val ++ [L[k.val]'(by rw [hlay.len]; exact hkn), 30] := by
        calc a64FrameSaves st.saved_csr_mask.val = L ++ [30] := rfl
          _ = (L.take k.val ++ [L[k.val]'(by rw [hlay.len]; exact hkn)]) ++ [30] :=
            congrArg (· ++ [30]) hLk
          _ = _ := by simp only [List.append_assoc, List.cons_append, List.nil_append]
      have tail : ∀ ws3, StoresRun ws3 o.val.toNat [c.val, 30] →
          StoresRun (ws2 ++ ws3) (a64SlotBase frame.val st.saved_csr_mask.val)
            (a64FrameSaves st.saved_csr_mask.val) := by
        intro ws3 h3'
        rw [hsaves, ← hbase_nat]
        refine storesRun_append hr2 ?_
        rw [← vc]; convert h3' using 2
        rw [hoff, ← hbase_nat, List.length_take, hlay.len, Nat.min_eq_left (by omega)]
      rw [ho, bind_ok, if_pos (i32_ge0 o (by omega))]
      by_cases h504 : o.val ≤ 504
      · rw [if_pos ((i32_le504 o).2 h504)]
        obtain ⟨w, hw, hrw⟩ := stp_slot c encode.aarch64.LR o hc31 (by rw [lr_val]; omega)
          (by omega) (by omega) h504
        obtain ⟨e3, he3, hb3⟩ := w_spec e2 w (by omega)
        simp only [hc, hw, he3, bind_ok]
        refine ⟨e3, ws1 ++ (ws2 ++ [w.bv]), rfl, by rw [hb3, hb2, hb1]; simp, by simp; omega, ?_⟩
        apply combine
        exact tail _ (by rw [lr_val] at hrw; exact hrw)
      · rw [if_neg (fun h => h504 ((i32_le504 o).1 h))]
        obtain ⟨o8, ho8, vo8⟩ := iadd_ok o 8#i32 (by
          simp only [IScalar.inBounds, vo']; simp [I32.min, I32.max, I32.numBits]; omega)
        have vo8' : o8.val = frame.val - 8 := by rw [vo8, vo']; simp; ring
        obtain ⟨e3, w1, he3, hb3, hr3⟩ := store_slot e2 c o hc31 ⟨by omega, by omega, by omega⟩
          (by omega)
        obtain ⟨e4, w2, he4, hb4, hr4⟩ := store_slot e3 encode.aarch64.LR o8
          (by rw [lr_val]; omega) ⟨by omega, by omega, by omega⟩
          (by rw [hb3]; simp [le32]; omega)
        simp only [hc, he3, ho8, he4, bind_ok]
        refine ⟨e4, ws1 ++ (ws2 ++ [w1, w2]), rfl, by rw [hb4, hb3, hb2, hb1]; simp,
          by simp; omega, ?_⟩
        apply combine
        apply tail
        rw [lr_val] at hr4
        have := storesRun_append (ws1 := [w1]) (ws2 := [w2]) hr3
          (by convert hr4 using 2; simp; omega)
        simpa using this
    · have hkn' : k.val = n.val := by have : ¬ (k.val < n.val) := hkn; omega
      rw [if_neg hkn]
      obtain ⟨o, ho, vo⟩ := isub_ok (UScalar.hcast .I32 frame) 8#i32 (by
        simp only [IScalar.inBounds, hfv]; simp [I32.min, I32.max, I32.numBits]; omega)
      have vo' : o.val = frame.val - 8 := by rw [vo, hfv]; simp
      obtain ⟨e3, w, he3, hb3, hr3⟩ := store_slot e2 encode.aarch64.LR o (by rw [lr_val]; omega)
        ⟨by omega, by omega, by omega⟩ (by omega)
      simp only [ho, he3, bind_ok]
      refine ⟨e3, ws1 ++ (ws2 ++ [w]), rfl, by rw [hb3, hb2, hb1]; simp, by simp; omega, ?_⟩
      apply combine
      have hsaves : a64FrameSaves st.saved_csr_mask.val = L.take k.val ++ [30] := by
        rw [a64FrameSaves, ← hL, hkn', ← hlay.len, List.take_length]
      rw [hsaves, ← hbase_nat]
      refine storesRun_append hr2 ?_
      rw [lr_val] at hr3
      convert hr3 using 2
      rw [vo', List.length_take, hlay.len, hkn', vb]; omega


/-! ## `FrameExit` -/

theorem selCsrs_ne30 (mask r : Nat) (h : r ∈ selCsrs a64CsrList mask) : r ≠ 30 := by
  have := selCsrs_mem _ _ _ h
  simp [a64CsrList] at this; omega

/-- **`emit_frame_exit e frame mask`** (`frame ≠ 0`): the reload words (`ldp`/`ldr` of the
masked CSRs and LR from their slots) and `sp_adjust` (one or two `add sp, sp, #imm`); run from
any state they load `a64FrameSaves mask` from `sp + a64SlotBase frame mask + 8k` and raise
`SP` by `frame`, changing no other register, flag or memory. -/
theorem a64_frame_exit_words (e : encode.aarch64.A64Emitter) (frame : Std.U32) (mask : Std.U8)
    (hf : A64FrameOk frame.val mask.val) (hbuf : e.buf.val.length + 128 ≤ U32.max) :
    ∃ e' ws, encode.aarch64.emit_frame_exit e frame mask = ok e' ∧
      e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length ≤ 12 ∧ (∀ w ∈ ws, A64Falls w) ∧
      ∀ code (s : A64St), CodeAt code s.pc ws → Star (a64LTS code) s []
        { s with pc := s.pc + 4 * ws.length,
                 x := loadSeq s.x s.mem s.sp (a64SlotBase frame.val mask.val)
                   (a64FrameSaves mask.val),
                 sp := s.sp + BitVec.ofNat 64 frame.val } := by
  have hfv := frame_i32 frame hf.le
  have hroom := hf.room; have hal : frame.val % 8 = 0 := (by have := hf.al; omega); have hle := hf.le; have hne0 := hf.ne
  have hn7 := selCsrs_len7 mask.val
  have finish : ∀ (e2 : encode.aarch64.A64Emitter) ws2,
      e2.buf.val = e.buf.val ++ (ws2.map le32).flatten → ws2.length ≤ 9 →
      LoadsRun ws2 (a64SlotBase frame.val mask.val) (a64FrameSaves mask.val) →
      ∃ e' ws, encode.aarch64.A64Emitter.sp_adjust e2 false frame = ok e' ∧
        e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length ≤ 12 ∧ (∀ w ∈ ws, A64Falls w) ∧
        ∀ code (s : A64St), CodeAt code s.pc ws → Star (a64LTS code) s []
          { s with pc := s.pc + 4 * ws.length,
                   x := loadSeq s.x s.mem s.sp (a64SlotBase frame.val mask.val)
                     (a64FrameSaves mask.val),
                   sp := s.sp + BitVec.ofNat 64 frame.val } := by
    intro e2 ws2 hb2 hl2 hr2
    obtain ⟨e3, ws3, he3, hb3, hl3, hf3, hr3⟩ := sp_adjust_run e2 false frame hne0 (by omega)
      (by rw [hb2, List.length_append, flat_len]; omega)
    refine ⟨e3, ws2 ++ ws3, he3, by rw [hb3, hb2]; simp, by simp; omega,
      a64Falls_append hr2.1 hf3, ?_⟩
    intro code s hc
    obtain ⟨hc2, hc3⟩ := codeAt_append hc
    have r2 := hr2.2 code s hc2
    let s2 : A64St := { s with pc := s.pc + 4 * ws2.length, x := loadSeq s.x s.mem s.sp (a64SlotBase frame.val mask.val) (a64FrameSaves mask.val) }
    have r3 := hr3 code s2 hc3
    refine star_eq (star_trans0 r2 r3) ?_
    simp only [s2, spMove, Bool.false_eq_true, ite_false, List.length_append]
    congr 1; ring
  have hnz : (frame != 0#u32) = true := by
    simp only [bne_iff_ne, ne_eq]; intro h; apply hne0; rw [h]; rfl
  unfold encode.aarch64.emit_frame_exit
  rw [if_pos hnz]
  by_cases hm : mask = 0#u8
  · have hm0 := mask_val_zero _ hm
    rw [if_pos hm]
    obtain ⟨o, ho, vo⟩ := isub_ok (UScalar.hcast .I32 frame) 8#i32 (by
      simp only [IScalar.inBounds, hfv]; simp [I32.min, I32.max, I32.numBits]; omega)
    have vo' : o.val = frame.val - 8 := by rw [vo, hfv]; simp
    obtain ⟨e2, w, he2, hb2, hr2⟩ := load_slot e encode.aarch64.LR o (by rw [lr_val]; omega)
      ⟨by omega, by omega, by omega⟩ (by omega)
    obtain ⟨e', ws, hfin, hb', hl', hf', hr'⟩ := finish e2 [w] (by simpa using hb2) (by simp) (by
      simp only [a64SlotBase, a64FrameSaves, hm0, selCsrs_zero, List.nil_append, List.length_nil]
      rw [lr_val] at hr2
      convert hr2 using 2; omega)
    simp only [lift, bind_ok, ho, he2, hfin]
    exact ⟨e', ws, rfl, hb', hl', hf', hr'⟩
  · rw [if_neg hm]
    obtain ⟨csrs, n, hl0, hn, hmap⟩ := csr_loop0 mask
    rw [exit_loop0_eq]
    set L := selCsrs a64CsrList mask.val with hL
    have hnv : (UScalar.hcast .I32 n).val = n.val := hcast_i32_small n (by omega)
    obtain ⟨i3, h3, v3⟩ := iadd_ok (UScalar.hcast .I32 n) 1#i32 (by
      simp only [IScalar.inBounds, hnv]; simp [I32.min, I32.max, I32.numBits]; omega)
    obtain ⟨i4, h4, v4⟩ := imul_ok 8#i32 i3 (by rw [v3, hnv]; simp [I32.min, I32.numBits]; omega)
      (by rw [v3, hnv]; simp [I32.max, I32.numBits]; omega)
    obtain ⟨base, hbase, vbase⟩ := isub_ok (UScalar.hcast .I32 frame) i4 (by
      simp only [IScalar.inBounds, hfv, v4, v3, hnv]; simp [I32.min, I32.max, I32.numBits]; omega)
    have vb : base.val = frame.val - 8 * (n.val + 1) := by rw [vbase, hfv, v4, v3, hnv]; simp
    have hlay := layout_of_loop0 mask csrs n hn hmap base (by rw [vb]; omega)
      (by rw [vb]; omega) (by rw [vb]; omega)
    obtain ⟨e2, k, ws2, hl1, hk1, hk2, hb2, hwl2, hr2⟩ :=
      exit_loop1 e csrs n base L hlay (by omega)
    have hbase_nat : base.val.toNat = a64SlotBase frame.val mask.val := by
      rw [vb, a64SlotBase, ← hn]; omega
    have hbuf2 : e2.buf.val.length + 8 ≤ U32.max := by
      rw [hb2, List.length_append, flat_len]; omega
    simp only [hl0, lift, bind_ok, uncurry_apply_pair]
    simp only [h3, h4, hbase, hl1, bind_ok, uncurry_apply_pair]
    by_cases hkn : k < n
    · have hkn' : k.val + 1 = n.val := by have : k.val < n.val := hkn; omega
      rw [if_pos hkn]
      obtain ⟨o, ho, vo⟩ := isub_ok (UScalar.hcast .I32 frame) 16#i32 (by
        simp only [IScalar.inBounds, hfv]; simp [I32.min, I32.max, I32.numBits]; omega)
      have vo' : o.val = frame.val - 16 := by rw [vo, hfv]; simp
      have hoff : o.val.toNat = a64SlotBase frame.val mask.val + 8 * k.val := by
        rw [vo', a64SlotBase, ← hn]; omega
      obtain ⟨c, hc, vc, hc31⟩ := csrs_index csrs n base L hlay k hkn
      have hc30 : c.val ≠ 30 := by
        rw [vc]; exact selCsrs_ne30 mask.val _ (List.getElem_mem _)
      have hLk : L = L.take k.val ++ [L[k.val]'(by rw [hlay.len]; exact hkn)] := by
        have := take_add_one L k.val (by rw [hlay.len]; exact hkn)
        have hk1L : k.val + 1 = L.length := by rw [hlay.len]; exact hkn'
        rw [hk1L, List.take_length] at this
        exact this
      have hsaves : a64FrameSaves mask.val =
          L.take k.val ++ [L[k.val]'(by rw [hlay.len]; exact hkn), 30] := by
        calc a64FrameSaves mask.val = L ++ [30] := rfl
          _ = (L.take k.val ++ [L[k.val]'(by rw [hlay.len]; exact hkn)]) ++ [30] :=
            congrArg (· ++ [30]) hLk
          _ = _ := by simp only [List.append_assoc, List.cons_append, List.nil_append]
      have tail : ∀ ws3, LoadsRun ws3 o.val.toNat [c.val, 30] →
          LoadsRun (ws2 ++ ws3) (a64SlotBase frame.val mask.val) (a64FrameSaves mask.val) := by
        intro ws3 h3'
        rw [hsaves, ← hbase_nat]
        refine loadsRun_append hr2 ?_
        rw [← vc]; convert h3' using 2
        rw [hoff, ← hbase_nat, List.length_take, hlay.len, Nat.min_eq_left (by omega)]
      rw [ho, bind_ok, if_pos (i32_ge0 o (by omega))]
      by_cases h504 : o.val ≤ 504
      · rw [if_pos ((i32_le504 o).2 h504)]
        obtain ⟨w, hw, hrw⟩ := ldp_slot c encode.aarch64.LR o hc31 (by rw [lr_val]; omega)
          (by rw [lr_val]; exact hc30) (by omega) (by omega) h504
        obtain ⟨e3, he3, hb3⟩ := w_spec e2 w (by omega)
        obtain ⟨e', ws, hfin, hb', hl', hf', hr'⟩ := finish e3 (ws2 ++ [w.bv])
          (by rw [hb3, hb2]; simp) (by simp; omega)
          (tail _ (by rw [lr_val] at hrw; exact hrw))
        simp only [hc, hw, he3, bind_ok, hfin]
        exact ⟨e', ws, rfl, hb', hl', hf', hr'⟩
      · rw [if_neg (fun h => h504 ((i32_le504 o).1 h))]
        obtain ⟨o8, ho8, vo8⟩ := iadd_ok o 8#i32 (by
          simp only [IScalar.inBounds, vo']; simp [I32.min, I32.max, I32.numBits]; omega)
        have vo8' : o8.val = frame.val - 8 := by rw [vo8, vo']; simp; ring
        obtain ⟨e3, w1, he3, hb3, hr3⟩ := load_slot e2 c o hc31 ⟨by omega, by omega, by omega⟩
          (by omega)
        obtain ⟨e4, w2, he4, hb4, hr4⟩ := load_slot e3 encode.aarch64.LR o8
          (by rw [lr_val]; omega) ⟨by omega, by omega, by omega⟩
          (by rw [hb3]; simp [le32]; omega)
        rw [lr_val] at hr4
        have h34 := loadsRun_append (ws1 := [w1]) (ws2 := [w2]) hr3
          (by convert hr4 using 2; simp; omega)
        obtain ⟨e', ws, hfin, hb', hl', hf', hr'⟩ := finish e4 (ws2 ++ [w1, w2])
          (by rw [hb4, hb3, hb2]; simp) (by simp; omega) (tail _ (by simpa using h34))
        simp only [hc, he3, ho8, he4, bind_ok, hfin]
        exact ⟨e', ws, rfl, hb', hl', hf', hr'⟩
    · have hkn' : k.val = n.val := by have : ¬ (k.val < n.val) := hkn; omega
      rw [if_neg hkn]
      obtain ⟨o, ho, vo⟩ := isub_ok (UScalar.hcast .I32 frame) 8#i32 (by
        simp only [IScalar.inBounds, hfv]; simp [I32.min, I32.max, I32.numBits]; omega)
      have vo' : o.val = frame.val - 8 := by rw [vo, hfv]; simp
      obtain ⟨e3, w, he3, hb3, hr3⟩ := load_slot e2 encode.aarch64.LR o (by rw [lr_val]; omega)
        ⟨by omega, by omega, by omega⟩ (by omega)
      have hsaves : a64FrameSaves mask.val = L.take k.val ++ [30] := by
        rw [a64FrameSaves, ← hL, hkn', ← hlay.len, List.take_length]
      have hrun : LoadsRun (ws2 ++ [w]) (a64SlotBase frame.val mask.val) (a64FrameSaves mask.val) := by
        rw [hsaves, ← hbase_nat]
        refine loadsRun_append hr2 ?_
        rw [lr_val] at hr3
        convert hr3 using 2
        rw [vo', List.length_take, hlay.len, hkn', vb]; omega
      obtain ⟨e', ws, hfin, hb', hl', hf', hr'⟩ := finish e3 (ws2 ++ [w])
        (by rw [hb3, hb2]; simp) (by simp; omega) hrun
      simp only [ho, he3, bind_ok, hfin]
      exact ⟨e', ws, rfl, hb', hl', hf', hr'⟩

/-- **`FrameExit frame`** through the extracted `emit_op`. -/
theorem a64_emit_frameExit (e : encode.aarch64.A64Emitter) (st : encode.aarch64.OpsState)
    (ops : Slice mach.MachOp) (i : Std.Usize) (pb : Std.U32) (frame : Std.U32)
    (hop : ops.val[i.val]? = some (.FrameExit frame))
    (hf : A64FrameOk frame.val st.saved_csr_mask.val)
    (hbuf : e.buf.val.length + 128 ≤ U32.max) :
    ∃ e' ws, encode.aarch64.emit_op e st ops i pb = ok (1#usize, e', st) ∧
      e'.buf.val = e.buf.val ++ (ws.map le32).flatten ∧ ws.length ≤ 12 ∧ (∀ w ∈ ws, A64Falls w) ∧
      ∀ code (s : A64St), CodeAt code s.pc ws → Star (a64LTS code) s []
        { s with pc := s.pc + 4 * ws.length,
                 x := loadSeq s.x s.mem s.sp (a64SlotBase frame.val st.saved_csr_mask.val)
                   (a64FrameSaves st.saved_csr_mask.val),
                 sp := s.sp + BitVec.ofNat 64 frame.val } := by
  obtain ⟨e', ws, he, hb, hl, hfa, hr⟩ := a64_frame_exit_words e frame st.saved_csr_mask hf hbuf
  refine ⟨e', ws, ?_, hb, hl, hfa, hr⟩
  unfold encode.aarch64.emit_op
  rw [slice_index_ok' ops i _ hop, bind_ok]
  dsimp only
  rw [he, bind_ok]


/-! ## Slot memory facts -/

theorem write64_byte_keep (mem : Memory) (base word address : BitVec 64)
    (separate : ∀ i < 8, address ≠ base + BitVec.ofNat 64 i) :
    (mem.write64 base word) address = mem address := by
  unfold Memory.write64
  have outside : ∀ i ∈ List.range 8, address ≠ base + BitVec.ofNat 64 i :=
    fun i member => separate i (List.mem_range.mp member)
  clear separate
  generalize List.range 8 = offsets at *
  induction offsets generalizing mem with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun j member => outside j (List.mem_cons_of_mem _ member))]
    exact Function.update_of_ne (outside i (List.mem_cons_self ..)) _ mem

theorem ofNat_add_ne (sp : BitVec 64) (a b : Nat) (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) (h : a ≠ b) :
    sp + BitVec.ofNat 64 a ≠ sp + BitVec.ofNat 64 b := by
  intro he
  have := congrArg BitVec.toNat (add_left_cancel he)
  simp only [BitVec.toNat_ofNat] at this
  omega

theorem a64_read64_write64_far (m : Memory) (sp v : BitVec 64) (i j : Nat)
    (h : i + 8 ≤ j ∨ j + 8 ≤ i) (hi : i < 2 ^ 62) (hj : j < 2 ^ 62) :
    (m.write64 (sp + BitVec.ofNat 64 j) v).read64 (sp + BitVec.ofNat 64 i) =
      m.read64 (sp + BitVec.ofNat 64 i) := by
  have keep : ∀ k < 8, (m.write64 (sp + BitVec.ofNat 64 j) v) (sp + BitVec.ofNat 64 i + BitVec.ofNat 64 k) =
      m (sp + BitVec.ofNat 64 i + BitVec.ofNat 64 k) := by
    intro k hk
    apply write64_byte_keep
    intro l hl
    rw [add_assoc, add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact ofNat_add_ne sp _ _ (by omega) (by omega) (by omega)
  have k0 := keep 0 (by omega)
  rw [show BitVec.ofNat 64 0 = 0 from rfl, add_zero] at k0
  simp only [Memory.read64]
  rw [show (7 : BitVec 64) = BitVec.ofNat 64 7 from rfl, show (6 : BitVec 64) = BitVec.ofNat 64 6 from rfl,
    show (5 : BitVec 64) = BitVec.ofNat 64 5 from rfl, show (4 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
    show (3 : BitVec 64) = BitVec.ofNat 64 3 from rfl, show (2 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
    show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl]
  rw [keep 7 (by omega), keep 6 (by omega), keep 5 (by omega), keep 4 (by omega),
    keep 3 (by omega), keep 2 (by omega), keep 1 (by omega), k0]

theorem storeSeq_read_below (sp : BitVec 64) : ∀ (m : Memory) (off : Nat) (vs : List (BitVec 64))
    (i : Nat), i + 8 ≤ off → off + 8 * vs.length < 2 ^ 62 →
    (storeSeq m sp off vs).read64 (sp + BitVec.ofNat 64 i) = m.read64 (sp + BitVec.ofNat 64 i)
  | m, off, [], i, _, _ => rfl
  | m, off, v :: vs, i, h, hb => by
    simp only [storeSeq, List.length_cons] at hb ⊢
    rw [storeSeq_read_below sp _ (off + 8) vs i (by omega) (by omega),
      a64_read64_write64_far m sp v i off (Or.inl h) (by omega) (by omega)]

/-- Reading slot `j` after `storeSeq` returns the `j`-th stored value. -/
theorem storeSeq_read (sp : BitVec 64) : ∀ (m : Memory) (off : Nat) (vs : List (BitVec 64))
    (j : Nat) (hj : j < vs.length), off + 8 * vs.length < 2 ^ 62 →
    (storeSeq m sp off vs).read64 (sp + BitVec.ofNat 64 (off + 8 * j)) = vs[j]
  | m, off, [], j, hj, _ => absurd hj (by simp)
  | m, off, v :: vs, 0, _, hb => by
    simp only [storeSeq, List.length_cons] at hb ⊢
    have e0 : off + 8 * 0 = off := by omega
    rw [e0, storeSeq_read_below sp _ (off + 8) vs off (by omega) (by omega),
      Memory.read64_write64_same]
    rfl
  | m, off, v :: vs, j + 1, hj, hb => by
    simp only [storeSeq, List.length_cons] at hb hj ⊢
    rw [show off + 8 * (j + 1) = (off + 8) + 8 * j by ring,
      storeSeq_read sp _ (off + 8) vs j (by omega) (by omega)]
    rfl

/-- Bytes outside the stored slots are unchanged by `storeSeq`. -/
theorem storeSeq_byte_keep (sp : BitVec 64) : ∀ (m : Memory) (off : Nat) (vs : List (BitVec 64))
    (a : BitVec 64), (∀ k, off ≤ k → k < off + 8 * vs.length → a ≠ sp + BitVec.ofNat 64 k) →
    storeSeq m sp off vs a = m a
  | m, off, [], a, _ => rfl
  | m, off, v :: vs, a, h => by
    simp only [storeSeq, List.length_cons] at h ⊢
    rw [storeSeq_byte_keep sp _ (off + 8) vs a (fun k h1 h2 => h k (by omega) (by omega)),
      write64_byte_keep]
    intro i hi
    rw [add_assoc, ← BitVec.ofNat_add]
    exact h (off + i) (by omega) (by omega)

/-- Reloading registers whose slots hold their current values changes nothing. -/
theorem loadSeq_self (sp : BitVec 64) (M : Memory) : ∀ (x : Nat → BitVec 64) (off : Nat)
    (rs : List Nat), (∀ j (h : j < rs.length), M.read64 (sp + BitVec.ofNat 64 (off + 8 * j)) =
      x rs[j]) → loadSeq x M sp off rs = x
  | x, off, [], _ => rfl
  | x, off, r :: rs, h => by
    simp only [loadSeq]
    have h0 := h 0 (by simp)
    simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] at h0
    rw [h0, Function.update_eq_self]
    exact loadSeq_self sp M x (off + 8) rs (fun j hj => by
      have := h (j + 1) (by simp; omega)
      rw [show off + 8 * (j + 1) = off + 8 + 8 * j by ring] at this
      simpa using this)

/-- After `FrameEnter`, slot `k` (`sp' + a64SlotBase frame mask + 8k`) holds the entry value
of the `k`-th saved register (CSR `k`, or LR for the last slot). -/
theorem frameEnter_slot (m : Memory) (sp' : BitVec 64) (x : Nat → BitVec 64) (frame mask : Nat)
    (hf : A64FrameOk frame mask) (k : Nat) (hk : k < (a64FrameSaves mask).length) :
    (storeSeq m sp' (a64SlotBase frame mask) ((a64FrameSaves mask).map x)).read64
        (sp' + BitVec.ofNat 64 (a64SlotBase frame mask + 8 * k)) =
      x ((a64FrameSaves mask)[k]) := by
  have hn7 := selCsrs_len7 mask
  have hl : (a64FrameSaves mask).length = (selCsrs a64CsrList mask).length + 1 := by
    simp [a64FrameSaves]
  rw [storeSeq_read sp' m _ _ k (by simpa using hk) (by
    simp only [List.length_map, hl, a64SlotBase]; have := hf.le; omega)]
  simp

/-- After `FrameEnter`, bytes outside `[sp', sp' + frame)` are unchanged. -/
theorem frameEnter_outside (m : Memory) (sp' : BitVec 64) (x : Nat → BitVec 64) (frame mask : Nat)
    (hf : A64FrameOk frame mask) (a : BitVec 64) (ha : ¬ (a - sp').toNat < frame) :
    storeSeq m sp' (a64SlotBase frame mask) ((a64FrameSaves mask).map x) a = m a := by
  have hn7 := selCsrs_len7 mask
  have hroom := hf.room; have hle := hf.le
  apply storeSeq_byte_keep
  intro k h1 h2 he
  apply ha
  rw [he]
  simp only [List.length_map, a64FrameSaves, List.length_append, List.length_singleton,
    a64SlotBase] at h2
  rw [add_sub_cancel_left, BitVec.toNat_ofNat]
  omega


/-- **`FrameEnter` then `FrameExit`** (adjacent words; the body between them is the caller's
concern): every register, `SP` and NZCV are back at their entry values, and the frame memory
holds the saved words. -/
theorem a64_frame_enter_exit {code : List Std.U8} {wsE wsX : List (BitVec 32)} {frame mask : Nat}
    (hf : A64FrameOk frame mask)
    (hE : ∀ code (s : A64St), CodeAt code s.pc wsE → Star (a64LTS code) s []
        { s with pc := s.pc + 4 * wsE.length, sp := s.sp - BitVec.ofNat 64 frame,
                 mem := storeSeq s.mem (s.sp - BitVec.ofNat 64 frame) (a64SlotBase frame mask)
                   ((a64FrameSaves mask).map s.x) })
    (hX : ∀ code (s : A64St), CodeAt code s.pc wsX → Star (a64LTS code) s []
        { s with pc := s.pc + 4 * wsX.length,
                 x := loadSeq s.x s.mem s.sp (a64SlotBase frame mask) (a64FrameSaves mask),
                 sp := s.sp + BitVec.ofNat 64 frame })
    (s : A64St) (hc : CodeAt code s.pc (wsE ++ wsX)) :
    Star (a64LTS code) s []
      { s with pc := s.pc + 4 * (wsE ++ wsX).length,
               mem := storeSeq s.mem (s.sp - BitVec.ofNat 64 frame) (a64SlotBase frame mask)
                 ((a64FrameSaves mask).map s.x) } := by
  obtain ⟨hcE, hcX⟩ := codeAt_append hc
  have r1 := hE code s hcE
  let s1 : A64St := { s with pc := s.pc + 4 * wsE.length, sp := s.sp - BitVec.ofNat 64 frame, mem := storeSeq s.mem (s.sp - BitVec.ofNat 64 frame) (a64SlotBase frame mask) ((a64FrameSaves mask).map s.x) }
  have r2 := hX code s1 hcX
  refine star_eq (star_trans0 r1 r2) ?_
  have hx : loadSeq s.x s1.mem s1.sp (a64SlotBase frame mask) (a64FrameSaves mask) = s.x := by
    apply loadSeq_self
    intro j hj
    have := frameEnter_slot s.mem (s.sp - BitVec.ofNat 64 frame) s.x frame mask hf j hj
    exact this
  simp only [s1, List.length_append] at hx ⊢
  rw [hx, sub_add_cancel]
  congr 1; ring

/-! ## `Ret` -/

/-- **`Ret`**: one `ret` word; it jumps to `x30` and changes nothing else. -/
theorem a64_emit_ret (e : encode.aarch64.A64Emitter) (st : encode.aarch64.OpsState)
    (ops : Slice mach.MachOp) (i : Std.Usize) (pb : Std.U32)
    (hop : ops.val[i.val]? = some .Ret) (hbuf : e.buf.val.length + 4 ≤ U32.max) :
    ∃ e', encode.aarch64.emit_op e st ops i pb = ok (1#usize, e', st) ∧
      e'.buf.val = e.buf.val ++ le32 encode.aarch64.RET.bv ∧
      ∀ code (s : A64St), CodeAt code s.pc [encode.aarch64.RET.bv] →
        Star (a64LTS code) s [] { s with pc := (s.x 30).toNat } := by
  obtain ⟨e', he, hb⟩ := w_spec e encode.aarch64.RET hbuf
  refine ⟨e', ?_, hb, fun code s hc => star_one (a64_step (codeAt_head hc) ret_spec ExecA64.ret)⟩
  unfold encode.aarch64.emit_op
  rw [slice_index_ok' ops i _ hop, bind_ok]
  dsimp only
  rw [he, bind_ok]


/-! ## Reading back `loadSeq` -/

theorem loadSeq_not_mem (M : Memory) (sp : BitVec 64) : ∀ (x : Nat → BitVec 64) (off : Nat)
    (rs : List Nat) (r : Nat), r ∉ rs → loadSeq x M sp off rs r = x r
  | x, off, [], r, _ => rfl
  | x, off, q :: rs, r, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [loadSeq]
    rw [loadSeq_not_mem M sp _ (off + 8) rs r h.2, Function.update_of_ne h.1]

theorem loadSeq_get (M : Memory) (sp : BitVec 64) : ∀ (x : Nat → BitVec 64) (off : Nat)
    (rs : List Nat) (j : Nat) (hj : j < rs.length), rs.Nodup →
    loadSeq x M sp off rs rs[j] = M.read64 (sp + BitVec.ofNat 64 (off + 8 * j))
  | x, off, [], j, hj, _ => absurd hj (by simp)
  | x, off, q :: rs, 0, _, hnd => by
    simp only [List.nodup_cons] at hnd
    simp only [loadSeq, List.getElem_cons_zero]
    rw [loadSeq_not_mem M sp _ (off + 8) rs q hnd.1, Function.update_self]
    simp
  | x, off, q :: rs, j + 1, hj, hnd => by
    simp only [List.nodup_cons] at hnd
    simp only [loadSeq, List.getElem_cons_succ]
    rw [loadSeq_get M sp _ (off + 8) rs j (by simpa using hj) hnd.2]
    congr 2; ring

theorem loadSeq_congr (M : Memory) (sp : BitVec 64) : ∀ (x y : Nat → BitVec 64) (off : Nat)
    (rs : List Nat) (r : Nat), x r = y r → loadSeq x M sp off rs r = loadSeq y M sp off rs r
  | x, y, off, [], r, h => h
  | x, y, off, q :: rs, r, h => by
    simp only [loadSeq]
    apply loadSeq_congr
    by_cases hq : r = q
    · subst hq; simp
    · rw [Function.update_of_ne hq, Function.update_of_ne hq]; exact h

end BeamcProofs.Sim
