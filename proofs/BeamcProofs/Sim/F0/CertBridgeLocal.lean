/-
# The Bridge for `check_func_cert`'s local checks (reasons 61–63)

The extracted `frame_depth_ok`, `pinned_safe_ok` and `jump_distance_ok` returning `ok true` imply
the mirror's `frameDepthB`, `pinnedSafeB` and `jumpDistanceB` (`CertLocal.lean`) on `absFx`.
-/
import BeamcProofs.Sim.F0.CertBridgeRows
import BeamcProofs.Sim.F0.CertLocal

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0.CertBridge

open beamc_core BeamcProofs.Spec
open BeamcCore.Opt
open BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.CertCheck
open MachEv MachRel
open BeamcCore.MachVerify

variable {x : RFx} {arch : Arch}

/-! ## 62: pinned destinations -/

theorem local_dst_ok {op : mach.MachOp} {d : U8} (h : mach_verify.cert.local_dst op = .ok d) :
    (d = mach_verify.cert.NO_REG ∧ localDst op = none) ∨ localDst op = some d.val := by
  cases op <;> simp only [mach_verify.cert.local_dst, Result.ok.injEq] at h <;> subst h <;>
    simp [localDst]

theorem writes_config_ok {op : mach.MachOp} {b : Bool}
    (h : mach_verify.cert.writes_config op = .ok b) : b = writesConfig op := by
  cases op <;> simp only [mach_verify.cert.writes_config, Result.ok.injEq] at h <;> subst h <;>
    rfl

theorem pinnedB_255 (real : arch = Arch.x86 ∨ arch = Arch.a64) : pinnedB arch 255 = false := by
  rcases real with r | r <;> subst r <;> decide

theorem pinned_safe_loop (ar : ArchRel x.a arch) (real : arch = Arch.x86 ∨ arch = Arch.a64) :
    ∀ j ok1, mach_verify.cert.pinned_safe_ok_loop x j ok1 = .ok true →
      ok1 = true ∧ ∀ q, j.val ≤ q → (hq : q < x.mf.ops.val.length) →
        (!writesConfig x.mf.ops.val[q] && (match localDst x.mf.ops.val[q] with
          | some d => !pinnedB arch d
          | none => true)) = true := by
  have H := loop_all_of x.mf.ops.val.length
    (fun q => ∀ hq : q < x.mf.ops.val.length,
      (!writesConfig x.mf.ops.val[q] && (match localDst x.mf.ops.val[q] with
          | some d => !pinnedB arch d
          | none => true)) = true)
    (fun j ok1 => mach_verify.cert.pinned_safe_ok_loop x j ok1)
    (by
      intro j ok1 r hge h
      unfold mach_verify.cert.pinned_safe_ok_loop at h
      simp only [alloc.vec.Vec.len] at h
      rw [if_neg (by scalar_tac)] at h
      simpa using h.symm)
    (by
      intro j ok1 hlt h
      unfold mach_verify.cert.pinned_safe_ok_loop at h
      simp only [alloc.vec.Vec.len] at h
      rw [if_pos (by scalar_tac)] at h
      obtain ⟨mo, hmo, h⟩ := bind_ok_iff.mp h
      obtain ⟨_, hmv⟩ := vec_index_ok hmo
      obtain ⟨d, hd, h⟩ := bind_ok_iff.mp h
      obtain ⟨cfg, hcfg, h⟩ := bind_ok_iff.mp h
      obtain ⟨o2, ho2, h⟩ := bind_ok_iff.mp h
      obtain ⟨j1, hj1, h⟩ := bind_ok_iff.mp h
      refine ⟨j1, o2, add_one_ok hj1, h, fun ht => ?_⟩
      subst ht
      have hc := writes_config_ok hcfg
      have hdd := local_dst_ok hd
      refine ⟨?_, fun hq => ?_⟩
      · cases cfg
        · simp only [Bool.false_eq_true, if_false] at ho2
          split at ho2
          · obtain ⟨b, hb, ho2⟩ := bind_ok_iff.mp ho2
            cases b
            · simp only [Bool.false_eq_true, if_false, Result.ok.injEq] at ho2
              exact ho2
            · simp at ho2
          · simpa using ho2.symm
        · simp at ho2
      · rw [← hmv, ← hc]
        cases cfg
        · simp only [Bool.false_eq_true, if_false] at ho2
          simp only [Bool.not_false, Bool.true_and]
          split at ho2
          · rename_i hne
            obtain ⟨b, hb, ho2⟩ := bind_ok_iff.mp ho2
            have hb' := pinned_ok ar hb
            rcases hdd with ⟨e, -⟩ | hs
            · subst e; simp at hne
            · rw [hs]
              cases b
              · simp [← hb']
              · simp at ho2
          · rename_i heq
            have e : d = mach_verify.cert.NO_REG := by
              have : d.val = (mach_verify.cert.NO_REG).val := by simpa using heq
              exact UScalar.eq_of_val_eq this
            rcases hdd with ⟨-, hn⟩ | hs
            · rw [hn]
            · rw [hs, e, no_reg_val]; simp only [pinnedB_255 real]; rfl
        · simp at ho2)
  intro j ok1 h
  obtain ⟨h1, h2⟩ := H j ok1 h
  exact ⟨h1, fun q hq hq' => h2 q hq hq' hq'⟩

theorem pinned_safe_ok_ok (ar : ArchRel x.a arch) (real : arch = Arch.x86 ∨ arch = Arch.a64)
    (h : mach_verify.cert.pinned_safe_ok x = .ok true) : pinnedSafeB (absFx x arch) = true := by
  unfold mach_verify.cert.pinned_safe_ok at h
  have hl := (pinned_safe_loop ar real 0#usize true h).2
  simp only [pinnedSafeB, List.all_eq_true, List.mem_range, absFx_ops, absFx_arch]
  intro k hk
  rw [List.getElem?_eq_getElem hk]
  exact hl k (Nat.zero_le _) hk

/-! ## 63: jump distances -/

theorem is_label_ok {op : mach.MachOp} {b : Bool} (h : mach_verify.cert.is_label op = .ok b) :
    b = isLabel op := by
  cases op <;> simp only [mach_verify.cert.is_label, Result.ok.injEq] at h <;> subst h <;> rfl

theorem jump_label_ok {op : mach.MachOp} {l : U32} (h : mach_verify.cert.jump_label op = .ok l) :
    jumpLabel op = some l.val ∨ (jumpLabel op = none ∧ l = mach_verify.cert.NONE) := by
  cases op <;> simp only [mach_verify.cert.jump_label, Result.ok.injEq] at h <;> subst h <;>
    simp [jumpLabel]

theorem slice_lt {α} {s : Slice α} {k : Usize} (h : k.val < s.val.length) : k < Slice.len s := by
  show k.val < (Slice.len s).val
  rw [Slice.len_val]; exact h

theorem slice_not_lt {α} {s : Slice α} {k : Usize} (h : ¬ k.val < s.val.length) :
    ¬ k < Slice.len s := by
  intro c
  apply h
  have : k.val < (Slice.len s).val := c
  rwa [Slice.len_val] at this

theorem jd_loop0 {ops : Slice mach.MachOp} :
    ∀ n (nl : alloc.vec.Vec U32) (k : Usize) (c : U32) r, ops.val.length - k.val = n →
      k.val ≤ ops.val.length →
      nl.val.map (·.val) = (List.range (k.val + 1)).map (nonLabels ops.val) →
      c.val = nonLabels ops.val k.val →
      mach_verify.cert.jump_distance_ok_loop0 ops nl k c = .ok r →
      r.val.map (·.val) = (List.range (ops.val.length + 1)).map (nonLabels ops.val) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro nl k c r hn hk hnl hc h
  unfold mach_verify.cert.jump_distance_ok_loop0 at h
  dsimp only at h
  by_cases hlt : k.val < ops.val.length
  · rw [if_pos (slice_lt hlt)] at h
    obtain ⟨mo, hmo, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, hmv⟩ := slice_index_ok' hmo
    obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
    have hb' := is_label_ok hb
    rw [hmv] at hb'
    obtain ⟨c1, hc1, h⟩ := bind_ok_iff.mp h
    have hc1v : c1.val = nonLabels ops.val (k.val + 1) := by
      rw [nonLabels_succ hlt, ← hc, ← hb']
      cases b
      · simp only [Bool.false_eq_true, if_false] at hc1 ⊢
        have := UScalar.add_equiv c 1#u32
        rw [hc1] at this
        simp at this
        omega
      · simp only [if_true, Result.ok.injEq] at hc1 ⊢
        subst hc1; simp
    obtain ⟨nl1, hnl1, h⟩ := bind_ok_iff.mp h
    have hnl1v := BeamcProofs.Lift.AtomTable.vec_push_ok hnl1
    obtain ⟨k1, hk1, h⟩ := bind_ok_iff.mp h
    have hk1v := add_one_ok hk1
    refine ih _ (by omega) nl1 k1 c1 r rfl (by omega) ?_ (by rw [hk1v]; exact hc1v) h
    rw [hnl1v, hk1v, List.map_append, hnl, List.range_succ (n := k.val + 1), List.map_append]
    simp [hc1v]
  · rw [if_neg (slice_not_lt hlt)] at h
    have := Result.ok_injective h
    subst this
    have hke : k.val = ops.val.length := by omega
    rw [hnl, hke]

theorem jd_loop1 {ops : Slice mach.MachOp} {labs : Slice U32} {nl : alloc.vec.Vec U32}
    (hnl : nl.val.map (·.val) = (List.range (ops.val.length + 1)).map (nonLabels ops.val)) :
    ∀ j ok1, mach_verify.cert.jump_distance_ok_loop1 ops labs nl j ok1 = .ok true →
      ok1 = true ∧ ∀ q, j.val ≤ q → (hq : q < ops.val.length) →
        (match jumpLabel ops.val[q] with
          | some l => decide (l = NONE) || decide (labelPos (labs.val.map (·.val)) l = NONE) ||
              decide (q ≤ labelPos (labs.val.map (·.val)) l) ||
              decide (nonLabels ops.val (labelPos (labs.val.map (·.val)) l + 1) <
                nonLabels ops.val q)
          | none => true) = true := by
  have hnlv : ∀ i (hi : i ≤ ops.val.length), ∃ hi' : i < nl.val.length,
      (nl.val[i]'hi').val = nonLabels ops.val i := by
    intro i hi
    have hlen : nl.val.length = ops.val.length + 1 := by
      have := congrArg List.length hnl; simpa using this
    refine ⟨by omega, ?_⟩
    have := congrArg (fun l => l[i]?) hnl
    simp only [List.getElem?_map] at this
    rw [List.getElem?_eq_getElem (by omega : i < nl.val.length),
      List.getElem?_range (by omega)] at this
    simpa using this
  have H := loop_all_of ops.val.length
    (fun q => ∀ hq : q < ops.val.length,
        (match jumpLabel ops.val[q] with
          | some l => decide (l = NONE) || decide (labelPos (labs.val.map (·.val)) l = NONE) ||
              decide (q ≤ labelPos (labs.val.map (·.val)) l) ||
              decide (nonLabels ops.val (labelPos (labs.val.map (·.val)) l + 1) <
                nonLabels ops.val q)
          | none => true) = true)
    (fun j ok1 => mach_verify.cert.jump_distance_ok_loop1 ops labs nl j ok1)
    (by
      intro j ok1 r hge h
      unfold mach_verify.cert.jump_distance_ok_loop1 at h
      dsimp only at h
      rw [if_neg (slice_not_lt (by omega))] at h
      simpa using h.symm)
    (by
      intro k ok1 hlt h
      unfold mach_verify.cert.jump_distance_ok_loop1 at h
      dsimp only at h
      rw [if_pos (slice_lt hlt)] at h
      obtain ⟨mo, hmo, h⟩ := bind_ok_iff.mp h
      obtain ⟨_, hmv⟩ := slice_index_ok' hmo
      obtain ⟨l, hl, h⟩ := bind_ok_iff.mp h
      have hl' := jump_label_ok hl
      rw [hmv] at hl'
      obtain ⟨o2, ho2, h⟩ := bind_ok_iff.mp h
      obtain ⟨k1, hk1, h⟩ := bind_ok_iff.mp h
      refine ⟨k1, o2, add_one_ok hk1, h, fun ht => ?_⟩
      subst ht
      have hnone := none_val
      by_cases hlN : l = mach_verify.cert.NONE
      · rw [if_neg (by simp [hlN])] at ho2
        have := Result.ok_injective ho2; subst this
        refine ⟨rfl, fun _ => ?_⟩
        rcases hl' with e | ⟨e, -⟩ <;> rw [e]
        simp [hlN, hnone]
      rw [if_pos (by simpa using hlN)] at ho2
      have hlv : l.val ≠ NONE := fun c => hlN (UScalar.eq_of_val_eq (by rw [c, hnone]))
      have hjl : jumpLabel ops.val[k.val] = some l.val := by
        rcases hl' with e | ⟨-, e⟩
        · exact e
        · exact absurd e hlN
      try simp only [lift, bind_ok] at ho2
      have hcl : (UScalar.cast .Usize l : Usize).val = l.val := u32_usize l
      by_cases hin : l.val < labs.val.length
      · have hin' : (UScalar.cast .Usize l : Usize) < Slice.len labs := by
          show (UScalar.cast .Usize l : Usize).val < (Slice.len labs).val
          rw [hcl, Slice.len_val]; exact hin
        rw [if_pos hin'] at ho2
        obtain ⟨jj, hjj, ho2⟩ := bind_ok_iff.mp ho2
        obtain ⟨_, hjjv⟩ := slice_index_ok' hjj
        have hpos : labelPos (labs.val.map (·.val)) l.val = jj.val := by
          unfold labelPos
          rw [List.getElem?_map, List.getElem?_eq_getElem hin]
          simp [hjjv, hcl]
        by_cases hjN : jj = mach_verify.cert.NONE
        · rw [if_neg (by simp [hjN])] at ho2
          have := Result.ok_injective ho2; subst this
          refine ⟨rfl, fun _ => ?_⟩
          rw [hjl]
          simp [hpos, hjN, hnone]
        rw [if_pos (by simpa using hjN)] at ho2
        try simp only [lift, bind_ok] at ho2
        have hjv : (UScalar.cast .Usize jj : Usize).val = jj.val := u32_usize jj
        by_cases hjk : jj.val < k.val
        · have hjk' : (UScalar.cast .Usize jj : Usize) < k := by
            show (UScalar.cast .Usize jj : Usize).val < k.val
            rw [hjv]; exact hjk
          rw [if_pos hjk'] at ho2
          obtain ⟨i5, hi5, ho2⟩ := bind_ok_iff.mp ho2
          obtain ⟨i7, hi7, ho2⟩ := bind_ok_iff.mp ho2
          obtain ⟨i8, hi8, ho2⟩ := bind_ok_iff.mp ho2
          obtain ⟨_, hi5v⟩ := vec_index_ok hi5
          obtain ⟨_, hi8v⟩ := vec_index_ok hi8
          have hi7v := add_one_ok hi7
          rw [hjv] at hi7v
          obtain ⟨_, n5⟩ := hnlv k.val (by omega)
          obtain ⟨_, n8⟩ := hnlv (jj.val + 1) (by omega)
          split at ho2
          · simp at ho2
          rename_i hgt
          have := Result.ok_injective ho2; subst this
          refine ⟨rfl, fun _ => ?_⟩
          rw [hjl]
          have hgt' : ¬ i5.val ≤ i8.val := hgt
          rw [hi5v, hi8v] at hgt'
          simp only [hi7v] at hgt'
          rw [n5] at hgt'
          have n8' := n8
          simp only [Bool.or_eq_true, decide_eq_true_eq, hpos]
          right
          rw [← n8']
          omega
        · have hjk' : ¬ (UScalar.cast .Usize jj : Usize) < k := by
            intro c
            have : (UScalar.cast .Usize jj : Usize).val < k.val := c
            rw [hjv] at this; exact hjk this
          rw [if_neg hjk'] at ho2
          have := Result.ok_injective ho2; subst this
          refine ⟨rfl, fun _ => ?_⟩
          rw [hjl]
          simp only [Bool.or_eq_true, decide_eq_true_eq, hpos]
          left; right; omega
      · have hin' : ¬ (UScalar.cast .Usize l : Usize) < Slice.len labs := by
          intro c
          have : (UScalar.cast .Usize l : Usize).val < (Slice.len labs).val := c
          rw [hcl, Slice.len_val] at this; exact hin this
        rw [if_neg hin'] at ho2
        have := Result.ok_injective ho2; subst this
        refine ⟨rfl, fun _ => ?_⟩
        rw [hjl]
        have : labelPos (labs.val.map (·.val)) l.val = NONE := by
          unfold labelPos
          rw [List.getElem?_eq_none (by simpa using hin)]; rfl
        simp [this])
  intro j ok1 h
  obtain ⟨h1, h2⟩ := H j ok1 h
  exact ⟨h1, fun q hq hq' => h2 q hq hq' hq'⟩

theorem jump_distance_ok_ok {ops : Slice mach.MachOp} {labs : Slice U32}
    (h : mach_verify.cert.jump_distance_ok ops labs = .ok true) :
    ∀ q (hq : q < ops.val.length),
        (match jumpLabel ops.val[q] with
          | some l => decide (l = NONE) || decide (labelPos (labs.val.map (·.val)) l = NONE) ||
              decide (q ≤ labelPos (labs.val.map (·.val)) l) ||
              decide (nonLabels ops.val (labelPos (labs.val.map (·.val)) l + 1) <
                nonLabels ops.val q)
          | none => true) = true := by
  unfold mach_verify.cert.jump_distance_ok at h
  obtain ⟨nl, hnl, h⟩ := bind_ok_iff.mp h
  obtain ⟨nl1, hnl1, h⟩ := bind_ok_iff.mp h
  have h0 := BeamcProofs.Lift.AtomTable.vec_push_ok hnl
  have hm := jd_loop0 _ nl 0#usize 0#u32 nl1 rfl (Nat.zero_le _)
    (by rw [h0]; simp [nonLabels]) (by simp [nonLabels]) hnl1
  intro q hq
  exact (jd_loop1 hm 0#usize true h).2 q (Nat.zero_le _) hq

/-! ## 61: the frame-depth table -/

theorem depth_keeping_ok {op : mach.MachOp} {b : Bool}
    (h : mach_verify.cert.depth_keeping op = .ok b) : b = depthKeepingB op := by
  unfold mach_verify.cert.depth_keeping at h
  cases op <;> simp at h <;> simp [depthKeepingB, ← h]

theorem same_ok {a b c : Bool} (h : mach_verify.cert.same a b = .ok c) : c = (a == b) := by
  unfold mach_verify.cert.same at h
  simp only [Result.ok.injEq] at h
  subst h
  cases a <;> cases b <;> rfl

theorem u32_u64 (a : U32) : (UScalar.cast .U64 a : U64).val = a.val :=
  UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)

theorem depth_here_ok {op : mach.MachOp} {frame : U64} {d d1 r : Bool}
    (h : mach_verify.cert.depth_here op frame d d1 = .ok r) :
    r = depthHereB op frame.val d d1 := by
  unfold mach_verify.cert.depth_here at h
  cases op with
  | FrameEnter f =>
    try simp only [lift, bind_ok] at h
    have e : ((UScalar.cast .U64 f : U64) = frame) ↔ f.val = frame.val := by
      rw [u64_eq_iff_val, u32_u64]
    by_cases c : (UScalar.cast .U64 f : U64) = frame
    · rw [if_pos c] at h
      have ef := e.mp c
      cases d
      · simp only [Bool.false_eq_true, if_false] at h
        have := Result.ok_injective h; subst this
        simp [depthHereB, ef]
      · simp only [if_true] at h
        have := Result.ok_injective h; subst this
        simp [depthHereB]
    · rw [if_neg c] at h
      have := Result.ok_injective h; subst this
      simp [depthHereB, mt e.mpr c]
  | FrameExit f =>
    try simp only [lift, bind_ok] at h
    have e : ((UScalar.cast .U64 f : U64) = frame) ↔ f.val = frame.val := by
      rw [u64_eq_iff_val, u32_u64]
    by_cases c : (UScalar.cast .U64 f : U64) = frame
    · rw [if_pos c] at h
      have ef := e.mp c
      cases d
      · simp only [Bool.false_eq_true, if_false] at h
        have := Result.ok_injective h; subst this
        simp [depthHereB]
      · simp only [if_true] at h
        have := Result.ok_injective h; subst this
        simp [depthHereB, ef]
    · rw [if_neg c] at h
      have := Result.ok_injective h; subst this
      simp [depthHereB, mt e.mpr c]
  | _ => all_goals (have := Result.ok_injective h; subst this; simp [depthHereB])

theorem depth_ok {q kc : U32} {k : Usize} {b : Bool}
    (h : mach_verify.cert.depth x q kc k = .ok b) :
    b = depthB (absFx x arch) q.val kc.val k.val := by
  unfold mach_verify.cert.depth at h
  obtain ⟨ae, hae, h⟩ := bind_ok_iff.mp h
  have hae' : ae = (decide (0 < k.val) && (match x.mf.ops.val[k.val - 1]? with
      | some op => isFrameExit op
      | none => false)) := by
    by_cases hk : k > 0#usize
    · rw [if_pos hk] at hae
      have hk' : 0 < k.val := hk
      obtain ⟨i, hi, hae⟩ := bind_ok_iff.mp hae
      have hiv : i.val = k.val - 1 := by
        have := UScalar.sub_equiv k 1#usize
        rw [hi] at this
        simp at this
        omega
      obtain ⟨o, ho, hae⟩ := bind_ok_iff.mp hae
      have ho' := op_ok ho
      rw [hiv] at ho'
      subst ho'
      simp only [hk', decide_true, Bool.true_and]
      split at hae
      · rename_i hn
        simp at hae; rw [← hae, hn]
      · rename_i mo hmo
        rw [hmo]
        cases mo <;> simp at hae <;> simp [isFrameExit, ← hae]
    · rw [if_neg hk] at hae
      have hk' : ¬ 0 < k.val := hk
      simp at hae
      simp [hk', ← hae]
  obtain ⟨ig, hig, h⟩ := bind_ok_iff.mp h
  have hcv : (UScalar.cast .Usize kc : Usize).val = kc.val := u32_usize kc
  have hig' : ig = decide (kc.val ≠ NONE ∧ kc.val ≤ k.val ∧ k.val < kc.val + 3) := by
    by_cases hn : kc = mach_verify.cert.NONE
    · rw [if_neg (by simp [hn])] at hig
      simp at hig
      have : kc.val = NONE := by rw [hn, none_val]
      simp [← hig, this]
    · rw [if_pos (by simpa using hn)] at hig
      have hnv : kc.val ≠ NONE := fun c => hn (UScalar.eq_of_val_eq (by rw [c, none_val]))
      try simp only [lift, bind_ok] at hig
      by_cases hge : k ≥ (UScalar.cast .Usize kc : Usize)
      · rw [if_pos hge] at hig
        have hge' : kc.val ≤ k.val := by have : (UScalar.cast .Usize kc : Usize).val ≤ k.val := hge; omega
        obtain ⟨i2, hi2, hig⟩ := bind_ok_iff.mp hig
        have := UScalar.add_equiv (UScalar.cast .Usize kc : Usize) 3#usize
        rw [hi2] at this
        simp at this
        simp only [Result.ok.injEq] at hig
        subst hig
        have e : (k < i2) ↔ k.val < kc.val + 3 := by
          show k.val < i2.val ↔ _
          omega
        simp [hnv, hge', e]
      · rw [if_neg hge] at hig
        have hge' : ¬ kc.val ≤ k.val := by
          intro c; apply hge; show (UScalar.cast .Usize kc : Usize).val ≤ k.val; omega
        simp at hig
        simp [← hig, hge']
  have hb : b = (decide (x.frame.val ≠ 0) && decide (q.val ≠ NONE) && decide (q.val < k.val) &&
      !ig && !ae) := by
    by_cases hf : x.frame != 0#u64
    · rw [if_pos hf] at h
      have hf' : x.frame.val ≠ 0 := by
        intro c
        have : x.frame = 0#u64 := UScalar.eq_of_val_eq (by rw [c]; rfl)
        simp [this] at hf
      by_cases hq : q != mach_verify.cert.NONE
      · rw [if_pos hq] at h
        have hq' : q.val ≠ NONE := by
          intro c
          have : q = mach_verify.cert.NONE := UScalar.eq_of_val_eq (by rw [c, none_val])
          simp [this] at hq
        try simp only [lift, bind_ok] at h
        have hqv : (UScalar.cast .Usize q : Usize).val = q.val := u32_usize q
        by_cases hk : k > (UScalar.cast .Usize q : Usize)
        · rw [if_pos hk] at h
          have hk' : q.val < k.val := by
            have : (UScalar.cast .Usize q : Usize).val < k.val := hk; omega
          cases ig
          · simp only [Bool.false_eq_true, if_false] at h
            have := Result.ok_injective h; subst this
            simp [hf', hq', hk']
          · simp only [if_true] at h
            have := Result.ok_injective h; subst this
            simp
        · rw [if_neg hk] at h
          have hk' : ¬ q.val < k.val := by
            intro c; apply hk; show (UScalar.cast .Usize q : Usize).val < k.val; omega
          have := Result.ok_injective h; subst this
          simp [hk']
      · rw [if_neg hq] at h
        have hq' : q.val = NONE := by
          have h' : q.val = (mach_verify.cert.NONE).val := by simpa using hq
          rw [h', none_val]
        have := Result.ok_injective h; subst this
        simp [hq']
    · rw [if_neg hf] at h
      have hf' : x.frame.val = 0 := by simpa using hf
      have := Result.ok_injective h; subst this
      simp [hf']
  rw [hb, hae', hig']
  rfl

theorem frame_depth_loop (q kc : U32) :
    ∀ j ok1, mach_verify.cert.frame_depth_ok_loop x.a x.f x.mf.id x.mf.mod_atom x.mf.fun_atom
      x.mf.arity x.mf.nparams x.mf.nrets x.mf.frame_size x.mf.saved_csr_mask x.mf.num_labels
      x.mf.ops x.mf.jump_tables x.mf.safepoints x.mf.regalloc x.mf.regalloc_source x.mf.prims
      x.frame x.save x.label_at x.block_row x.cert q kc j ok1 = .ok true →
      ok1 = true ∧ ∀ p, j.val ≤ p → (hp : p < x.mf.ops.val.length) →
        frameDepthAt (absFx x arch) q.val kc.val p x.mf.ops.val[p] = true := by
  have H := loop_all_of x.mf.ops.val.length
    (fun p => ∀ hp : p < x.mf.ops.val.length,
      frameDepthAt (absFx x arch) q.val kc.val p x.mf.ops.val[p] = true)
    (fun j ok1 => mach_verify.cert.frame_depth_ok_loop x.a x.f x.mf.id x.mf.mod_atom x.mf.fun_atom
      x.mf.arity x.mf.nparams x.mf.nrets x.mf.frame_size x.mf.saved_csr_mask x.mf.num_labels
      x.mf.ops x.mf.jump_tables x.mf.safepoints x.mf.regalloc x.mf.regalloc_source x.mf.prims
      x.frame x.save x.label_at x.block_row x.cert q kc j ok1)
    (by
      intro j ok1 r hge h
      unfold mach_verify.cert.frame_depth_ok_loop at h
      simp only [alloc.vec.Vec.len] at h
      rw [if_neg (by scalar_tac)] at h
      simpa using h.symm)
    (by
      intro k ok1 hlt h
      unfold mach_verify.cert.frame_depth_ok_loop at h
      simp only [alloc.vec.Vec.len] at h
      rw [if_pos (by scalar_tac)] at h
      obtain ⟨d, hd, h⟩ := bind_ok_iff.mp h
      have hd' : d = depthB (absFx x arch) q.val kc.val k.val := depth_ok (x := x) hd
      obtain ⟨k1, hk1, h⟩ := bind_ok_iff.mp h
      have hk1v := add_one_ok hk1
      obtain ⟨d1, hd1, h⟩ := bind_ok_iff.mp h
      have hd1' : d1 = depthB (absFx x arch) q.val kc.val (k.val + 1) := by
        rw [← hk1v]; exact depth_ok (x := x) hd1
      obtain ⟨mo, hmo, h⟩ := bind_ok_iff.mp h
      obtain ⟨_, hmv⟩ := vec_index_ok hmo
      obtain ⟨here, hhere, h⟩ := bind_ok_iff.mp h
      have hhere' := depth_here_ok hhere
      obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
      have hb' := depth_keeping_ok hb
      obtain ⟨keep, hkeep, h⟩ := bind_ok_iff.mp h
      have hkeep' : keep = (!depthKeepingB mo || d1 == d) := by
        rw [← hb']
        cases b
        · simp at hkeep; simp [← hkeep]
        · simp only [if_true] at hkeep; rw [same_ok hkeep]; simp
      obtain ⟨l, hl, h⟩ := bind_ok_iff.mp h
      have hl' := jump_label_ok hl
      obtain ⟨jj, hjj, h⟩ := bind_ok_iff.mp h
      obtain ⟨tg, htg, h⟩ := bind_ok_iff.mp h
      have htg' : tg = (match jumpLabel mo with
          | some l => decide (l = NONE) || decide (labelPos (absFx x arch).labels l = NONE) ||
              depthB (absFx x arch) q.val kc.val (labelPos (absFx x arch).labels l) == d
          | none => true) := by
        by_cases hlN : l = mach_verify.cert.NONE
        · rw [if_pos hlN] at hjj
          have := Result.ok_injective hjj; subst this
          rw [if_pos rfl] at htg
          have := Result.ok_injective htg; subst this
          rcases hl' with e | ⟨e, -⟩ <;> rw [e]
          simp [hlN, none_val]
        · rw [if_neg hlN] at hjj
          have hlv : l.val ≠ NONE := fun c => hlN (UScalar.eq_of_val_eq (by rw [c, none_val]))
          have hjl : jumpLabel mo = some l.val := by
            rcases hl' with e | ⟨-, e⟩
            · exact e
            · exact absurd e hlN
          rw [hjl]
          have hjjv := label_pos_ok (x := x) (arch := arch) hjj
          by_cases hjN : jj = mach_verify.cert.NONE
          · rw [if_pos hjN] at htg
            have := Result.ok_injective htg; subst this
            have : labelPos (absFx x arch).labels l.val = NONE := by rw [← hjjv, hjN, none_val]
            simp [this]
          · rw [if_neg hjN] at htg
            have hjv : jj.val ≠ NONE := fun c => hjN (UScalar.eq_of_val_eq (by rw [c, none_val]))
            try simp only [lift, bind_ok] at htg
            obtain ⟨b1, hb1, htg⟩ := bind_ok_iff.mp htg
            have hb1' := depth_ok (x := x) (arch := arch) hb1
            rw [u32_usize] at hb1'
            rw [same_ok htg, hb1', hjjv]
            simp [hlv, ← hjjv, hjv]
      obtain ⟨o2, ho2, h⟩ := bind_ok_iff.mp h
      refine ⟨k1, o2, hk1v, h, fun ht => ?_⟩
      subst ht
      have hall : here = true ∧ keep = true ∧ tg = true ∧ ok1 = true := by
        cases here <;> cases keep <;> cases tg <;> simp at ho2 <;>
          first | exact ⟨rfl, rfl, rfl, ho2⟩ | exact ⟨rfl, rfl, rfl, ho2.symm⟩
      obtain ⟨h1, h2, h3, h4⟩ := hall
      refine ⟨h4, fun hp => ?_⟩
      rw [← hmv]
      unfold frameDepthAt
      have hfr : (absFx x arch).frame = x.frame.val := rfl
      rw [hfr, ← hd', ← hd1', ← hhere', h1, ← hkeep', h2]
      rw [htg'] at h3
      simp only [Bool.true_and]
      exact h3)
  intro j ok1 h
  obtain ⟨h1, h2⟩ := H j ok1 h
  exact ⟨h1, fun p hp hp' => h2 p hp hp' hp'⟩

theorem frame_depth_ok_ok (h : mach_verify.cert.frame_depth_ok x = .ok true) :
    ∃ q kc, frameDepthB (absFx x arch) q kc = true := by
  unfold mach_verify.cert.frame_depth_ok at h
  obtain ⟨q, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨kc, -, h⟩ := bind_ok_iff.mp h
  have hl := (frame_depth_loop (x := x) (arch := arch) q kc 0#usize true h).2
  refine ⟨q.val, kc.val, ?_⟩
  simp only [frameDepthB, List.all_eq_true, List.mem_range, absFx_ops]
  intro p hp
  rw [List.getElem?_eq_getElem hp]
  exact hl p (Nat.zero_le _) hp

/-- 61 with the checker's `q`, `kc` named (`first_frame_enter`, `grow_label`: shared with 71). -/
theorem frame_depth_ok_ok' (h : mach_verify.cert.frame_depth_ok x = .ok true) :
    ∃ q kc, mach_verify.cert.first_frame_enter (alloc.vec.Vec.deref x.mf.ops) = .ok q ∧
      mach_verify.cert.grow_label x = .ok kc ∧ frameDepthB (absFx x arch) q.val kc.val = true := by
  unfold mach_verify.cert.frame_depth_ok at h
  obtain ⟨q, hq, h⟩ := bind_ok_iff.mp h
  obtain ⟨kc, hkc, h⟩ := bind_ok_iff.mp h
  have hl := (frame_depth_loop (x := x) (arch := arch) q kc 0#usize true h).2
  refine ⟨q, kc, hq, hkc, ?_⟩
  simp only [frameDepthB, List.all_eq_true, List.mem_range, absFx_ops]
  intro p hp
  rw [List.getElem?_eq_getElem hp]
  exact hl p (Nat.zero_le _) hp

theorem jump_distance_ok_absFx
    (h : mach_verify.cert.jump_distance_ok (alloc.vec.Vec.deref x.mf.ops)
      (alloc.vec.Vec.deref x.label_at) = .ok true) :
    jumpDistanceB (absFx x arch) = true := by
  have hall := jump_distance_ok_ok h
  have hd1 : (alloc.vec.Vec.deref x.mf.ops).val = x.mf.ops.val := by simp [alloc.vec.Vec.deref]
  have hd2 : (alloc.vec.Vec.deref x.label_at).val = x.label_at.val := by
    simp [alloc.vec.Vec.deref]
  simp only [hd1, hd2] at hall
  simp only [jumpDistanceB, List.all_eq_true, List.mem_range, absFx_ops]
  intro p hp
  rw [List.getElem?_eq_getElem hp]
  exact hall p hp

/-! ## 71: calls naming a StackMap row with a mask -/

theorem no_safepoint_val : mach.NO_SAFEPOINT.val = NONE := by
  unfold mach.NO_SAFEPOINT; first | rfl | (unfold core.num.U32.MAX; rfl) | decide

theorem csr_mask_loop (q kc : U32) :
    ∀ k ok1, mach_verify.cert.csr_mask_roots_ok_loop1 x.a x.f x.mf.id x.mf.mod_atom
      x.mf.fun_atom x.mf.arity x.mf.nparams x.mf.nrets x.mf.frame_size x.mf.saved_csr_mask
      x.mf.num_labels x.mf.ops x.mf.jump_tables x.mf.safepoints x.mf.regalloc
      x.mf.regalloc_source x.mf.prims x.frame x.save x.label_at x.block_row x.cert ok1 q kc k
        = .ok true →
      ok1 = true ∧ ∀ p, k.val ≤ p → (hp : p < x.mf.ops.val.length) →
        (match callSafepoint x.mf.ops.val[p] with
          | some sp => decide (sp = NONE) || depthB (absFx x arch) q.val kc.val p
          | none => true) = true := by
  have H := loop_all_of x.mf.ops.val.length
    (fun p => ∀ hp : p < x.mf.ops.val.length,
      (match callSafepoint x.mf.ops.val[p] with
        | some sp => decide (sp = NONE) || depthB (absFx x arch) q.val kc.val p
        | none => true) = true)
    (fun k ok1 => mach_verify.cert.csr_mask_roots_ok_loop1 x.a x.f x.mf.id x.mf.mod_atom
      x.mf.fun_atom x.mf.arity x.mf.nparams x.mf.nrets x.mf.frame_size x.mf.saved_csr_mask
      x.mf.num_labels x.mf.ops x.mf.jump_tables x.mf.safepoints x.mf.regalloc
      x.mf.regalloc_source x.mf.prims x.frame x.save x.label_at x.block_row x.cert ok1 q kc k)
    (by
      intro j ok1 r hge h
      unfold mach_verify.cert.csr_mask_roots_ok_loop1 at h
      simp only [alloc.vec.Vec.len] at h
      rw [if_neg (by scalar_tac)] at h
      simpa using h.symm)
    (by
      intro k ok1 hlt h
      unfold mach_verify.cert.csr_mask_roots_ok_loop1 at h
      simp only [alloc.vec.Vec.len] at h
      rw [if_pos (by scalar_tac)] at h
      obtain ⟨mo, hmo, h⟩ := bind_ok_iff.mp h
      obtain ⟨_, hmv⟩ := vec_index_ok hmo
      obtain ⟨sp, hsp, h⟩ := bind_ok_iff.mp h
      have hsp' : callSafepoint mo = some sp.val ∨
          (callSafepoint mo = none ∧ sp = mach.NO_SAFEPOINT) := by
        cases mo <;> simp_all [callSafepoint]
      obtain ⟨o2, ho2, h⟩ := bind_ok_iff.mp h
      obtain ⟨k1, hk1, h⟩ := bind_ok_iff.mp h
      refine ⟨k1, o2, add_one_ok hk1, h, fun ht => ?_⟩
      subst ht
      by_cases hn : sp = mach.NO_SAFEPOINT
      · rw [if_neg (by simp [hn])] at ho2
        have := Result.ok_injective ho2
        refine ⟨this, fun hp => ?_⟩
        rw [← hmv]
        rcases hsp' with e | ⟨e, -⟩ <;> rw [e]
        simp [hn, no_safepoint_val]
      · rw [if_pos (by simpa using hn)] at ho2
        obtain ⟨b, hb, ho2⟩ := bind_ok_iff.mp ho2
        have hb' : b = depthB (absFx x arch) q.val kc.val k.val := depth_ok (x := x) hb
        cases b
        · simp at ho2
        · simp only [if_true] at ho2
          have := Result.ok_injective ho2
          refine ⟨this, fun hp => ?_⟩
          rw [← hmv]
          rcases hsp' with e | ⟨-, e⟩
          · rw [e]; simp [← hb']
          · exact absurd e hn)
  intro k ok1 h
  obtain ⟨h1, h2⟩ := H k ok1 h
  exact ⟨h1, fun p hp hp' => h2 p hp hp' hp'⟩

/-- **71 in the mirror**: an accepted function's calls naming a StackMap row run with the frame
up when it saves CSRs, for the checker's `q`, `kc` (those of 61). -/
theorem csr_mask_roots_ok_ok (h : mach_verify.cert.csr_mask_roots_ok x = .ok true) {q kc : U32}
    (hq : mach_verify.cert.first_frame_enter (alloc.vec.Vec.deref x.mf.ops) = .ok q)
    (hkc : mach_verify.cert.grow_label x = .ok kc) :
    csrMaskRootsB (absFx x arch) q.val kc.val = true := by
  unfold mach_verify.cert.csr_mask_roots_ok at h
  obtain ⟨ok1, -, h⟩ := bind_ok_iff.mp h
  simp only [csrMaskRootsB, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    absFx_ops]
  by_cases hm : x.mf.saved_csr_mask = 0#u8
  · exact .inl (by show x.mf.saved_csr_mask.val = 0; rw [hm]; rfl)
  · right
    rw [if_pos (by simpa using hm)] at h
    obtain ⟨q', hq', h⟩ := bind_ok_iff.mp h
    obtain ⟨kc', hkc', h⟩ := bind_ok_iff.mp h
    rw [hq] at hq'; obtain rfl := Result.ok_injective hq'
    rw [hkc] at hkc'; obtain rfl := Result.ok_injective hkc'
    have hl := (csr_mask_loop (x := x) (arch := arch) q kc 0#usize ok1 h).2
    intro p hp
    rw [List.getElem?_eq_getElem hp]
    exact hl p (Nat.zero_le _) hp

/-! ## 71: the saved-CSR mask of every StackMap row -/

/-- A `SavedCsrMask` root (`GcLocKind` has no `DecidableEq`). -/
def isCsrMask (r : beamc_core.abi.StackMapRoot) : Bool :=
  match r.loc_kind with
  | .SavedCsrMask => true
  | _ => false

/-- A row's `SavedCsrMask` entries. -/
def maskEntries (rs : List beamc_core.abi.StackMapRoot) : List beamc_core.abi.StackMapRoot :=
  rs.filter isCsrMask

theorem u8_hcast_i16 (m : U8) : (UScalar.hcast .I16 m).val = m.val := by
  rw [UScalar.hcast_val_eq]
  have := m.hBounds
  show Int.bmod (m.val : Int) (2 ^ 16) = m.val
  apply Int.bmod_eq_of_le <;> scalar_tac

/-- `csr_mask_roots_ok`'s inner loop over one row from `j`: it counts the row's `SavedCsrMask`
entries, and when it keeps `ok` every one of them carries `mask`. -/
theorem mask_inner_loop {mask : U8} {rs : alloc.vec.Vec beamc_core.abi.StackMapRoot} :
    ∀ k (j : Usize) (ok1 : Bool) (n : I32) (okF : Bool) (nF : I32), rs.val.length - j.val = k →
      mach_verify.cert.csr_mask_roots_ok_loop0_loop0 mask ok1 rs n j = .ok (okF, nF) →
      nF.val = n.val + (maskEntries (rs.val.drop j.val)).length ∧
      (okF = true → ok1 = true ∧ ∀ r ∈ maskEntries (rs.val.drop j.val),
        r.reg_or_slot.val = mask.val) := by
  intro k
  induction k with
  | zero =>
    intro j ok1 n okF nF hk h
    unfold mach_verify.cert.csr_mask_roots_ok_loop0_loop0 at h
    simp only [alloc.vec.Vec.len] at h
    rw [if_neg (by scalar_tac)] at h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have : rs.val.drop j.val = [] := List.drop_eq_nil_of_le (by omega)
    simp [this, maskEntries]
  | succ k ih =>
    intro j ok1 n okF nF hk h
    unfold mach_verify.cert.csr_mask_roots_ok_loop0_loop0 at h
    simp only [alloc.vec.Vec.len] at h
    rw [if_pos (by scalar_tac)] at h
    obtain ⟨smr, hsmr, h⟩ := bind_ok_iff.mp h
    obtain ⟨hj, hsv⟩ := vec_index_ok hsmr
    obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
    have hb' := gc_kind_eq_ok hb
    obtain ⟨pr, hpr, h⟩ := bind_ok_iff.mp h
    obtain ⟨j1, hj1, h⟩ := bind_ok_iff.mp h
    have hj1v := add_one_ok hj1
    obtain ⟨ok2, n1⟩ := pr
    obtain ⟨hn, hok⟩ := ih j1 ok2 n1 okF nF (by omega) h
    have drop_eq : rs.val.drop j.val = smr :: rs.val.drop j1.val := by
      rw [hj1v, hsv]; exact List.drop_eq_getElem_cons hj
    rw [drop_eq]
    cases b with
    | false =>
      have hk' : smr.loc_kind ≠ .SavedCsrMask := by simpa using hb'
      have hm : (match smr.loc_kind with | .SavedCsrMask => true | _ => false) = false := by
        cases hlk : smr.loc_kind <;> simp_all
      simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hpr
      obtain ⟨rfl, rfl⟩ := hpr
      refine ⟨by simpa [maskEntries, isCsrMask, List.filter_cons, hm] using hn, fun hf => ?_⟩
      obtain ⟨h1, h2⟩ := hok hf
      exact ⟨h1, by simpa [maskEntries, isCsrMask, List.filter_cons, hm] using h2⟩
    | true =>
      have hk' : smr.loc_kind = .SavedCsrMask := by simpa using hb'
      have hm : (match smr.loc_kind with | .SavedCsrMask => true | _ => false) = true := by
        rw [hk']
      simp only [↓reduceIte, lift, bind_ok] at hpr
      obtain ⟨ok3, hok3, hpr⟩ := bind_ok_iff.mp hpr
      obtain ⟨n2, hn2, hpr⟩ := bind_ok_iff.mp hpr
      simp only [Result.ok.injEq, Prod.mk.injEq] at hpr
      obtain ⟨rfl, rfl⟩ := hpr
      have hn2v : n2.val = n.val + 1 := by
        have plus := IScalar.add_equiv n 1#i32
        rw [hn2] at plus
        simp at plus
        omega
      have hok3' : ok3 = true → ok1 = true ∧ smr.reg_or_slot.val = mask.val := by
        intro t
        subst t
        cases hc : (smr.reg_or_slot != UScalar.hcast .I16 mask) with
        | true => simp [hc] at hok3
        | false =>
          have hne : smr.reg_or_slot = UScalar.hcast .I16 mask := by simpa using hc
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at hok3
          obtain ⟨b1, -, hok3⟩ := bind_ok_iff.mp hok3
          cases b1 with
          | true => simp at hok3
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hok3
            exact ⟨hok3, by rw [hne, u8_hcast_i16]⟩
      refine ⟨by simp [maskEntries, isCsrMask, List.filter_cons, hm] at hn ⊢; rw [hn, hn2v]; omega, fun hf => ?_⟩
      obtain ⟨h1, h2⟩ := hok hf
      obtain ⟨g1, g2⟩ := hok3' h1
      refine ⟨g1, ?_⟩
      simp only [maskEntries, isCsrMask, List.filter_cons, hm, ↓reduceIte, List.mem_cons] at h2 ⊢
      rintro r (rfl | hr)
      · exact g2
      · exact h2 r hr

/-- **71, every row carries the function's mask** (the half the collector reads, `R-GC-CSR` (c)):
an accepted function's every StackMap row has exactly the `SavedCsrMask` entries `[mask]` when its
saved-CSR mask is nonzero and none when it is zero. -/
theorem csr_mask_rows_ok (h : mach_verify.cert.csr_mask_roots_ok x = .ok true) :
    ∀ s (hs : s < x.mf.safepoints.val.length),
      (maskEntries x.mf.safepoints.val[s].roots.val).map (·.reg_or_slot.val) =
        (if x.mf.saved_csr_mask.val ≠ 0 then [(x.mf.saved_csr_mask.val : Int)] else []) := by
  unfold mach_verify.cert.csr_mask_roots_ok at h
  obtain ⟨ok1, h0, h⟩ := bind_ok_iff.mp h
  have hok1 : ok1 = true := by
    split at h
    · -- the depth loop keeps `ok1` only if it was set
      obtain ⟨q, -, h⟩ := bind_ok_iff.mp h
      obtain ⟨kc, -, h⟩ := bind_ok_iff.mp h
      exact (csr_mask_loop (x := x) (arch := Arch.x86) q kc 0#usize ok1 h).1
    · simpa using h.symm
  subst hok1
  have H := loop_all_of x.mf.safepoints.val.length
    (fun s => ∀ hs : s < x.mf.safepoints.val.length,
      (maskEntries x.mf.safepoints.val[s].roots.val).length =
          (if x.mf.saved_csr_mask.val ≠ 0 then 1 else 0) ∧
        ∀ r ∈ maskEntries x.mf.safepoints.val[s].roots.val,
          r.reg_or_slot.val = x.mf.saved_csr_mask.val)
    (fun s ok1 => mach_verify.cert.csr_mask_roots_ok_loop0 x.mf.safepoints x.mf.saved_csr_mask s ok1)
    (by
      intro j ok1 r hge h
      unfold mach_verify.cert.csr_mask_roots_ok_loop0 at h
      simp only [alloc.vec.Vec.len] at h
      rw [if_neg (by scalar_tac)] at h
      simpa using h.symm)
    (by
      intro j ok1 hlt h
      unfold mach_verify.cert.csr_mask_roots_ok_loop0 at h
      simp only [alloc.vec.Vec.len] at h
      rw [if_pos (by scalar_tac)] at h
      obtain ⟨ms, hms, h⟩ := bind_ok_iff.mp h
      obtain ⟨_, hmv⟩ := vec_index_ok hms
      obtain ⟨pr, hpr, h⟩ := bind_ok_iff.mp h
      obtain ⟨ok2, n⟩ := pr
      obtain ⟨hcount, hall⟩ := mask_inner_loop _ 0#usize ok1 0#i32 ok2 n rfl hpr
      obtain ⟨i1, hi1, h⟩ := bind_ok_iff.mp h
      obtain ⟨ok3, hok3, h⟩ := bind_ok_iff.mp h
      obtain ⟨j1, hj1, h⟩ := bind_ok_iff.mp h
      refine ⟨j1, ok3, add_one_ok hj1, h, fun ht => ?_⟩
      subst ht
      have hi1v : i1.val = if x.mf.saved_csr_mask.val ≠ 0 then 1 else 0 := by
        split at hi1 <;> rename_i hm <;> simp at hi1 <;> subst hi1 <;>
          simp_all [UScalar.neq_to_neq_val]
      cases hc : (n != i1) with
      | true => simp [hc] at hok3
      | false =>
        have hne : n = i1 := by simpa using hc
        simp only [hc, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hok3
        subst hok3
        obtain ⟨g1, g2⟩ := hall rfl
        refine ⟨g1, fun hs => ?_⟩
        rw [← hmv]
        have d0 : (0#usize : Usize).val = 0 := rfl
        rw [d0, List.drop_zero] at hcount g2
        refine ⟨?_, g2⟩
        have e1 : (n.val : Int) = ((maskEntries ms.roots.val).length : Int) := by
          rw [hcount]; simp
        have e2 : (n.val : Int) = i1.val := by rw [hne]
        rw [hi1v] at e2
        split
        · rename_i hm; rw [if_pos hm] at e2; omega
        · rename_i hm; rw [if_neg hm] at e2; omega)
  obtain ⟨-, rows⟩ := H 0#usize true h0
  intro s hs
  obtain ⟨hlen, hall⟩ := rows s (Nat.zero_le _) hs hs
  have hmap : (maskEntries x.mf.safepoints.val[s].roots.val).map (·.reg_or_slot.val) =
      List.replicate (maskEntries x.mf.safepoints.val[s].roots.val).length
        (x.mf.saved_csr_mask.val : Int) :=
    List.eq_replicate_iff.mpr ⟨by simp, fun b hb => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
      exact hall r hr⟩
  rw [hmap, hlen]
  split <;> rfl

end BeamcProofs.Sim.F0.CertBridge
