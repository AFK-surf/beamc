import BeamcProofs.CertCheck.StructSlice
import BeamcProofs.Sim.F0.CertBridgeAssemble
import BeamcProofs.Sim.F0.CertBridgeClass

/-!
# CUT-STRUCT-UNCHECKED: what `check_func_struct` accepting gives (V1b)

`StructAcc`: the structural predicates of `check_func_struct` (the cut route's
`check_function_cut` runs it on every function, `CUT_STRUCT`), each read in the strict route's
extraction through `StructSlice`. Below it, the facts of one function the native hop and the CUT
guard take, by the strict route's lemmas (`Sim/F0/CertBridge*.lean`). No certificate row and no
selection equivalence enters.
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.CertCheck.StructFacts

open beamc_core BeamcProofs.Spec
open BeamcCore.Opt
open BeamcProofs.Sim BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.CertCheck BeamcProofs.Sim.F0.CertBridge
open MachEv MachRel
open BeamcCore.MachVerify
open Result
open BeamcProofs.Ssa (vidx_ok)

/-- **`check_func_struct` accepting `mf`**, read on the record `x` it builds (with an empty
certificate). -/
structure StructAcc (target : Target) (mf : BeamcCore.Mach.mach.PhysMachFunction) (x : RFx) :
    Prop where
  hmf : x.mf = mf
  ar : ArchRel x.a (archOfTarget target)
  frame : x.frame.val = mf.frame_size.val
  save : mach_verify.cert.save_bytes x.a mf = .ok x.save
  /-- 54 -/
  labels : LabelsOf mf.ops.val (x.label_at.val.map (·.val))
  nlabels : x.label_at.val.length = mf.num_labels.val
  /-- 58 -/
  small : mf.ops.val.length + 3 ≤ NONE
  /-- 55 -/
  parity : mf.frame_size.val = 0 ∨ (mf.frame_size.val + (archOfTarget target).raPush) % 16 = 0
  /-- 57 -/
  fits : mach_verify.cert.frame_fits x.frame x.save = .ok true
  /-- 65 -/
  mask : mf.saved_csr_mask.val / 2 ^ x.a.csrs.val.length = 0 ∧
    (x.frame.val = 0 → mf.saved_csr_mask.val = 0)
  /-- 70 -/
  roots : mach_verify.cert.roots_in_frame x = .ok true
  /-- 71 -/
  csr : mach_verify.cert.csr_mask_roots_ok x = .ok true
  /-- 61 -/
  depth : mach_verify.cert.frame_depth_ok x = .ok true
  /-- 62, the cut form -/
  pinned : BeamcCore.CertCheck.mach_verify.cert.pinned_safe_cut x = .ok true
  /-- 63 -/
  jump : mach_verify.cert.jump_distance_ok (alloc.vec.Vec.deref mf.ops)
    (alloc.vec.Vec.deref x.label_at) = .ok true
  /-- 66 -/
  classes : mach_verify.cert.register_class_ok x = .ok true

/-- `frame_parity_ok` (reason 55): no frame, or an aligned one. -/
theorem frame_parity_ok_true {frame push : U64}
    (h : BeamcCore.CertCheck.mach_verify.cert.frame_parity_ok frame push = ok true) :
    frame.val = 0 ∨ (frame.val + push.val) % 16 = 0 := by
  unfold BeamcCore.CertCheck.mach_verify.cert.frame_parity_ok at h
  rcases ite_eq_iff.mp h with ⟨c, -⟩ | ⟨_, h⟩
  · left; rw [c]; rfl
  · right
    obtain ⟨i, hi, h⟩ := bind_ok_iff.mp h
    obtain ⟨j, hj, h⟩ := bind_ok_iff.mp h
    have hj0 : j = 0#u64 := by simpa using Result.ok_injective h
    rw [← (uadd_val hi).1, ← urem16 hj, hj0]
    rfl

/-- `csr_mask_ok` (reason 65). -/
theorem csr_mask_ok_true {x : RFx} (hn : (alloc.vec.Vec.len x.a.csrs).val < 32)
    (h : BeamcCore.CertCheck.mach_verify.cert.csr_mask_ok x = ok true) :
    x.mf.saved_csr_mask.val / 2 ^ (alloc.vec.Vec.len x.a.csrs).val = 0 ∧
      (x.frame.val = 0 → x.mf.saved_csr_mask.val = 0) := by
  unfold BeamcCore.CertCheck.mach_verify.cert.csr_mask_ok at h
  simp only [lift, bind_ok] at h
  obtain ⟨i, hi, h⟩ := bind_ok_iff.mp h
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨hz, h⟩
  · simp at h
  refine csr_mask_of hn hi hz (fun hf => ?_)
  rcases ite_eq_iff.mp h with ⟨c, _⟩ | ⟨_, h⟩
  · exact absurd hf (by simpa using c)
  · have e : x.mf.saved_csr_mask = 0#u8 := by simpa using Result.ok_injective h
    rw [e]; simp

/-- `classes_ok_cut` (reason 66). -/
theorem classes_ok_cut_true {x : RFx}
    (h : BeamcCore.CertCheck.mach_verify.cert.classes_ok_cut x = ok true) :
    BeamcCore.CertCheck.mach_verify.cert.register_class_ok x = ok true := by
  unfold BeamcCore.CertCheck.mach_verify.cert.classes_ok_cut at h
  obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
  rcases ite_eq_iff.mp h with ⟨hbt, _⟩ | ⟨_, h⟩
  · rw [hbt] at hb; exact hb
  · simp at h

/-- **`check_func_struct` accepting** gives `StructAcc`, and the cut-only checks (102 to 116) of the same
record. -/
theorem structShape_of_ok {prog : BeamcCore.Mach.lower_rt.LowProgram} {fi : Usize}
    {target : Target} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (h : BeamcCore.CertCheck.mach_verify.cert.check_func_struct prog fi target mf = .ok (.Ok ())) :
    ∃ x : RFx, StructAcc target mf x ∧
      BeamcCore.CertCheck.mach_verify.cert.cut_shape_why target (alloc.vec.Vec.len prog.functions)
        x = ok 0#u16 := by
  unfold BeamcCore.CertCheck.mach_verify.cert.check_func_struct at h
  dsimp only at h
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
  · simp at h
  obtain ⟨lf, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
  · simp at h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
  · simp at h
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
  · simp at h
  obtain ⟨a, ha, h⟩ := bind_ok_iff.mp h
  rw [StructSlice.arch_of_eq] at ha
  have ar := arch_of_ok ha
  have hncsr : (alloc.vec.Vec.len a.csrs).val < 32 := by
    have hl := congrArg List.length ar.csrs
    simp only [List.length_map] at hl
    have e : (alloc.vec.Vec.len a.csrs).val = a.csrs.val.length := by simp [alloc.vec.Vec.len]
    rw [e]
    cases target <;> simp [archOfTarget, Arch.x86, Arch.a64] at hl <;> omega
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
  · simp at h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
  swap
  · simp at h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
  swap
  · simp at h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
  swap
  · simp at h
  obtain ⟨⟨block_row, rows_ok⟩, -, h⟩ := bind_ok_iff.mp h
  try dsimp only at h
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
  swap
  · simp at h
  rw [StructSlice.NONE_eq] at h
  simp only [lift, bind_ok] at h
  obtain ⟨i5, hi5, h⟩ := bind_ok_iff.mp h
  have hi5v := (usub_val hi5).2
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨hops, h⟩
  · simp at h
  have hsmall : mf.ops.val.length + 3 ≤ NONE := by
    have hc : (UScalar.cast .Usize mach_verify.cert.NONE).val = NONE := by
      rw [U32.cast_Usize_val_eq, none_val]
    have := hops
    simp only [gt_iff_lt, not_lt] at this
    have hle := (UScalar.le_equiv _ _).mp this
    simp only [alloc.vec.Vec.len] at hle
    rw [hi5v, hc] at hle
    simp [NONE] at hle ⊢
    omega
  obtain ⟨la0, hla0, h⟩ := bind_ok_iff.mp h
  have hla0v : la0.val =
      ([] : List U32).resize (UScalar.cast .Usize mf.num_labels).val mach_verify.cert.NONE := by
    obtain ⟨v, hv, hvp⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
      (alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new U32)
        (UScalar.cast .Usize mf.num_labels) mach_verify.cert.NONE rfl)
    rw [hv] at hla0
    cases Result.ok_injective hla0
    simpa [alloc.vec.Vec.new] using hvp
  have hla0len : la0.val.length = mf.num_labels.val := by
    rw [hla0v]; simp [List.resize, U32.cast_Usize_val_eq]
  have hla0none : ∀ w ∈ la0.val, w.val = NONE := by
    intro w hw
    rw [hla0v] at hw
    simp [List.resize] at hw
    rw [hw.2, none_val]
  obtain ⟨⟨la, labels_ok⟩, hst, h⟩ := bind_ok_iff.mp h
  try dsimp only at h
  rcases ite_eq_iff.mp h with ⟨hlok, h⟩ | ⟨_, h⟩
  swap
  · simp at h
  have l1 := func_loop1_ok hsmall _ la0 0#usize true _ rfl (by simp) (labelInv_zero hla0none)
    (StructSlice.label_loop_ok hst) hlok
  have hlabels : LabelsOf mf.ops.val (la.val.map (·.val)) := labelsOf_of_inv l1.2.1
  clear hst
  obtain ⟨bp, hbp, h⟩ := bind_ok_iff.mp h
  rcases ite_eq_iff.mp h with ⟨hbpt, h⟩ | ⟨_, h⟩
  swap
  · simp at h
  have hpar : mf.frame_size.val = 0 ∨
      (mf.frame_size.val + (archOfTarget target).raPush) % 16 = 0 := by
    rw [hbpt] at hbp
    have q := frame_parity_ok_true hbp
    rw [← ar.raPush]
    simpa [U32.cast_U64_val_eq] using q
  obtain ⟨sv, hsv, h⟩ := bind_ok_iff.mp h
  obtain ⟨sf, hsf, h⟩ := bind_ok_iff.mp h
  rw [StructSlice.clone_function] at hsf
  cases Result.ok_injective hsf
  obtain ⟨pmf, hpmf, h⟩ := bind_ok_iff.mp h
  rw [StructSlice.clone_physfn] at hpmf
  cases Result.ok_injective hpmf
  obtain ⟨b5, hb5, h⟩ := bind_ok_iff.mp h
  rcases ite_eq_iff.mp h with ⟨hb5t, h⟩ | ⟨_, h⟩
  swap
  · simp at h
  obtain ⟨bm, hbm, h⟩ := bind_ok_iff.mp h
  rcases ite_eq_iff.mp h with ⟨hbmt, h⟩ | ⟨_, h⟩
  swap
  · simp at h
  obtain ⟨b6, hb6, h⟩ := bind_ok_iff.mp h
  rcases ite_eq_iff.mp h with ⟨hb6t, h⟩ | ⟨_, h⟩
  swap
  · simp at h
  obtain ⟨b7, hb7, h⟩ := bind_ok_iff.mp h
  rcases ite_eq_iff.mp h with ⟨hb7t, h⟩ | ⟨_, h⟩
  swap
  · simp at h
  obtain ⟨b8, hb8, h⟩ := bind_ok_iff.mp h
  rcases ite_eq_iff.mp h with ⟨hb8t, h⟩ | ⟨_, h⟩
  swap
  · simp at h
  obtain ⟨b9, hb9, h⟩ := bind_ok_iff.mp h
  rcases ite_eq_iff.mp h with ⟨hb9t, h⟩ | ⟨_, h⟩
  swap
  · simp at h
  obtain ⟨b10, hb10, h⟩ := bind_ok_iff.mp h
  rcases ite_eq_iff.mp h with ⟨hb10t, h⟩ | ⟨_, h⟩
  swap
  · simp at h
  obtain ⟨b11, hb11, h⟩ := bind_ok_iff.mp h
  rcases ite_eq_iff.mp h with ⟨hb11t, h⟩ | ⟨_, h⟩
  swap
  · simp at h
  obtain ⟨b12, hb12, h⟩ := bind_ok_iff.mp h
  rcases ite_eq_iff.mp h with ⟨hb12t, h⟩ | ⟨_, h⟩
  swap
  · simp at h
  obtain ⟨why, hwhy, h⟩ := bind_ok_iff.mp h
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨hw, _⟩
  · simp at h
  have hw0 : why = 0#u16 := UScalar.eq_of_val_eq (by simpa using hw)
  subst hb5t hbmt hb6t hb7t hb8t hb10t hb11t hb12t hw0
  have hcsr := csr_mask_ok_true hncsr hbm
  rw [StructSlice.frame_fits_eq] at hb5
  exact ⟨_, {
    hmf := rfl
    ar := ar
    frame := U32.cast_U64_val_eq _
    save := StructSlice.save_bytes_ok hsv
    labels := hlabels
    nlabels := by rw [l1.2.2, hla0len]
    small := hsmall
    parity := hpar
    fits := hb5
    mask := by simpa [alloc.vec.Vec.len, U32.cast_U64_val_eq] using hcsr
    roots := StructSlice.roots_in_frame_ok hb6
    csr := StructSlice.csr_mask_roots_ok_ok hb7
    depth := StructSlice.frame_depth_ok_ok hb8
    pinned := hb10
    jump := StructSlice.jump_distance_ok_ok hb11
    classes := StructSlice.register_class_ok_ok (classes_ok_cut_true hb12) }, hwhy⟩

theorem structAcc_of_ok {prog : BeamcCore.Mach.lower_rt.LowProgram} {fi : Usize}
    {target : Target} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (h : BeamcCore.CertCheck.mach_verify.cert.check_func_struct prog fi target mf = .ok (.Ok ())) :
    ∃ x : RFx, StructAcc target mf x :=
  let ⟨x, acc, _⟩ := structShape_of_ok h
  ⟨x, acc⟩

/-! ## The facts of one function -/

section

variable {target : Target} {mf : BeamcCore.Mach.mach.PhysMachFunction} {x : RFx} {P : Prog} {g : Nat}

theorem StructAcc.csrs_length (h : StructAcc target mf x) :
    x.a.csrs.val.length = (archOfTarget target).csrs.length := by
  have := congrArg List.length h.ar.csrs
  rwa [List.length_map] at this

/-- Check 66 (x86-64): every op passes `opClassB`. -/
theorem StructAcc.opClass (h : StructAcc target mf x) (hx : archOfTarget target = Arch.x86)
    {k : Nat} {op : mach.MachOp} (hk : mf.ops.val[k]? = some op) : opClassB op = true := by
  refine registerClassB_at (register_class_ok_absFx h.ar h.classes) (by rw [absFx_arch, hx]; rfl)
    (k := k) ?_
  rw [absFx_ops, h.hmf]; exact hk

/-- Check 65: the mask names only the CSRs, and none without a frame. -/
theorem StructAcc.csrMask (h : StructAcc target mf x) :
    mf.saved_csr_mask.val < 2 ^ (archOfTarget target).csrs.length ∧
      (mf.frame_size.val = 0 → mf.saved_csr_mask.val = 0) := by
  obtain ⟨hdiv, hz⟩ := h.mask
  rw [h.csrs_length] at hdiv
  refine ⟨?_, fun h0 => hz (by rw [h.frame]; exact h0)⟩
  rcases Nat.lt_or_ge mf.saved_csr_mask.val (2 ^ (archOfTarget target).csrs.length) with c | c
  · exact c
  · exfalso
    have : 1 ≤ mf.saved_csr_mask.val / 2 ^ (archOfTarget target).csrs.length :=
      (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by omega)
    omega

/-- Check 57 at function `g` of a program: `Prog.FrameFits`' clause. -/
theorem StructAcc.frameFits (h : StructAcc target mf x)
    (hin : MfIn (archOfTarget target).csrs P g mf) :
    P.frameSize g = 0 ∨ (saveBytes (archOfTarget target) P g ≤ P.frameSize g ∧
      P.frameSize g < 2 ^ 31) := by
  have hcsrs : x.a.csrs.val.length ≤ 8 := by
    rw [h.csrs_length]; cases target <;> simp [archOfTarget, Arch.x86, Arch.a64]
  have hsv := save_bytes_ok h.ar hcsrs hin.mask h.save
  rw [hin.frame, ← h.frame, ← hsv]
  exact frame_fits_ok h.fits

/-- Check 70 at function `g` of a program. -/
theorem StructAcc.rootsInFrame (h : StructAcc target mf x)
    (hin : MfIn (archOfTarget target).csrs P g mf) : RootsInFrame (archOfTarget target) P g := by
  have hcsrs : x.a.csrs.val.length ≤ 8 := by
    rw [h.csrs_length]; cases target <;> simp [archOfTarget, Arch.x86, Arch.a64]
  have hsv := save_bytes_ok h.ar hcsrs hin.mask h.save
  have hr := roots_in_frame_ok (arch := archOfTarget target) h.roots
  intro p rs hrs fl hfl off hoff
  have mem : rs ∈ (absFx x (archOfTarget target)).safepoints := by
    rw [absFx_safepoints, h.hmf]; exact hin.rootsFrom p rs hrs
  simp only [rootsInFrameB, List.all_eq_true] at hr
  have := hr rs mem fl hfl
  subst hoff
  simp only [decide_eq_true_eq] at this
  have e1 : (absFx x (archOfTarget target)).save = x.save.val := rfl
  have e2 : (absFx x (archOfTarget target)).frame = x.frame.val := rfl
  rw [e1, e2, hsv, h.frame, ← hin.frame] at this
  omega

/-- Checks 61 / 71: the depth table and the mask rows, for one `q`, `kc`. -/
theorem StructAcc.depthB (h : StructAcc target mf x) :
    ∃ q kc, frameDepthB (absFx x (archOfTarget target)) q kc = true ∧
      csrMaskRootsB (absFx x (archOfTarget target)) q kc = true := by
  obtain ⟨q, kc, hq, hkc, hd⟩ := frame_depth_ok_ok' (arch := archOfTarget target) h.depth
  exact ⟨q.val, kc.val, hd, csr_mask_roots_ok_ok h.csr hq hkc⟩

/-- Check 71: every StackMap row carries the function's mask. -/
theorem StructAcc.maskRows (h : StructAcc target mf x) :
    ∀ s (hs : s < mf.safepoints.val.length),
      (maskEntries mf.safepoints.val[s].roots.val).map (·.reg_or_slot.val) =
        (if mf.saved_csr_mask.val ≠ 0 then [(mf.saved_csr_mask.val : Int)] else []) := by
  have := csr_mask_rows_ok h.csr
  rw [h.hmf] at this
  exact this

/-- **`FrameOk`'s static part** at a frame op (61, 55, 57). -/
theorem StructAcc.frameOp (h : StructAcc target mf x) {k : Nat} {fr : U32}
    (hk : mf.ops.val[k]? = some (.FrameEnter fr) ∨ mf.ops.val[k]? = some (.FrameExit fr)) :
    fr.val ≠ 0 ∧ fr.val < 2 ^ 31 ∧ x.save.val ≤ fr.val ∧ fr.val = mf.frame_size.val ∧
      fr.val % 8 = 0 := by
  obtain ⟨q, kc, hd, -⟩ := h.depthB
  have hops : (absFx x (archOfTarget target)).ops = mf.ops.val := by rw [absFx_ops, h.hmf]
  have e2 : (absFx x (archOfTarget target)).frame = mf.frame_size.val := h.frame
  have ⟨hfr, hnz⟩ : fr.val = mf.frame_size.val ∧ mf.frame_size.val ≠ 0 := by
    rw [← hops] at hk
    rw [← e2]
    rcases hk with hk | hk
    · obtain ⟨e, -, h1⟩ := frameDepth_enter hd hk
      exact ⟨e, frame_of_depth h1⟩
    · obtain ⟨e, h1, -⟩ := frameDepth_exit hd hk
      exact ⟨e, frame_of_depth h1⟩
  have fits := frame_fits_ok h.fits
  rw [h.frame] at fits
  rcases fits with q | q
  · exact absurd q hnz
  rcases h.parity with p | p
  · exact absurd p hnz
  refine ⟨hfr ▸ hnz, hfr ▸ q.2, hfr ▸ q.1, hfr, ?_⟩
  rw [hfr]
  rcases archOfTarget_real target with r | r <;> rw [r] at p <;> simp [Arch.x86, Arch.a64] at p <;>
    omega

/-- Check 63: a backward jump has a non-`Label` op between its target `Label` and itself. -/
theorem StructAcc.movesJump (h : StructAcc target mf x) {k j : Nat} {l : U32}
    (hk : mf.ops.val[k]? = some (.Jmp l) ∨ ∃ c, mf.ops.val[k]? = some (.Jcc c l))
    (hj : mf.ops.val[j]? = some (.Label l)) (hjk : j < k) :
    ∃ i op', j < i ∧ i < k ∧ mf.ops.val[i]? = some op' ∧ isLabel op' = false := by
  have hjd : jumpDistanceB (absFx x (archOfTarget target)) = true := by
    have := h.jump
    rw [← h.hmf] at this
    exact jump_distance_ok_absFx this
  have hops : (absFx x (archOfTarget target)).ops = mf.ops.val := by rw [absFx_ops, h.hmf]
  have hlab : LabelsOf (absFx x (archOfTarget target)).ops (absFx x (archOfTarget target)).labels := by
    rw [absFx_labels, hops]; exact h.labels
  have hsmall : (absFx x (archOfTarget target)).ops.length + 3 ≤ NONE := by rw [hops]; exact h.small
  have hnl : (absFx x (archOfTarget target)).labels.length ≤ NONE := by
    rw [absFx_labels, List.length_map, h.nlabels]
    have := mf.num_labels.hBounds
    simp [NONE]
    scalar_tac
  rw [← hops] at hk hj ⊢
  rcases hk with hk | ⟨c, hk⟩
  · exact jumpDistance_at hjd hlab hsmall hnl hk rfl hj hjk
  · exact jumpDistance_at hjd hlab hsmall hnl hk rfl hj hjk

end

end BeamcProofs.CertCheck.StructFacts
