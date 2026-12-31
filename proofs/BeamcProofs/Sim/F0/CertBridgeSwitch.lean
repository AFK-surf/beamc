/-
# The Bridge: `switch_row`

The extracted `switch_row` returning `ok (Ok ())` implies the mirror's `switchRow` on `absFx`
(`switch_row_ok`). The chain loop is related to `chainRow` by induction on the cases left; an
edge (`arm_row`) is checked as `jump_row` checks its own, through two runs of moves.
-/
import BeamcProofs.Sim.F0.CertBridgeRows
import BeamcProofs.Spec.ValueAbi

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0.CertBridge

open beamc_core BeamcProofs.Spec
open BeamcCore.Opt
open BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.CertCheck
open MachEv MachRel
open BeamcCore.MachVerify
open Classical

noncomputable section

variable {x : RFx} {arch : Arch}

private theorem and_true_intro {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]; rfl

/-! ## The comparison of one case -/

theorem switch_key_word_ok {key : ssa.SwitchKey} {w : U64}
    (h : mach_verify.cert.switch_key_word key = .ok (some w)) : switchWord key = some w.bv := by
  cases key with
  | Small n =>
    simp only [mach_verify.cert.switch_key_word] at h
    change beamc_core.abi.encode_small n = _ at h
    by_cases hfx : IsFixnum n.val
    · obtain ⟨t, ht, htv⟩ := BeamcProofs.Spec.encodeSmall_eq_abi n hfx
      rw [ht] at h
      have e : t = w := by simpa using h
      subst e
      have hfx' : fixMin ≤ n.val ∧ n.val ≤ fixMax := hfx
      simp only [switchWord]
      rw [ite_eq_left hfx', (bv_ofNat_iff t _).mpr
        (by rw [Nat.mod_eq_of_lt (UInt64.toNat_lt _), htv])]
    · have hs := BeamcProofs.Abi.encode_small_spec n
      rw [ite_eq_right (by simpa [IsFixnum, fixMin, fixMax, BeamcProofs.Abi.smallMin,
        BeamcProofs.Abi.smallMax] using hfx)] at hs
      rw [hs] at h
      simp at h
  | Atom a =>
    simp only [mach_verify.cert.switch_key_word] at h
    obtain ⟨t, ht, h⟩ := bind_ok_iff.mp h
    change beamc_core.abi.encode_atom a = _ at ht
    obtain ⟨t', ht', htv⟩ := BeamcProofs.Spec.encodeAtom_eq_abi a
    rw [ht'] at ht
    have e : t' = t := by simpa using ht
    have e' : t = w := by simpa using h
    subst e e'
    simp only [switchWord]
    rw [(bv_ofNat_iff t' _).mpr (by rw [Nat.mod_eq_of_lt (UInt64.toNat_lt _), htv])]

theorem compares_ok {op : mach.MachOp} {key : U8} {w : U64}
    (h : mach_verify.cert.compares op key w = .ok true) :
    ∃ a imm, op = .CmpRI a imm ∧ a.val = key.val ∧ imm.bv.signExtend 64 = w.bv := by
  unfold mach_verify.cert.compares at h
  cases op with
  | CmpRI a imm =>
    simp only at h
    by_cases ha : a = key
    · rw [ite_eq_left ha] at h
      obtain ⟨s, hs, h⟩ := bind_ok_iff.mp h
      have hsv := sext_bv hs
      have e : s = w := by simpa using h
      exact ⟨a, imm, rfl, by rw [ha], by rw [← hsv, e]⟩
    · rw [ite_eq_right ha] at h
      simp at h
  | _ => simp at h

theorem switch_cmp_ok {p eq ne : Usize} {key : U8} {w : U64}
    (h : mach_verify.cert.switch_cmp x p key w = .ok (some (eq, ne))) :
    switchCmp x.mf.ops.val (absFx x arch).labels p.val key.val w.bv = some (eq.val, ne.val) := by
  unfold mach_verify.cert.switch_cmp at h
  obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
  have ho' := op_ok ho
  obtain ⟨cmp, hcmp, h⟩ := bind_ok_iff.mp h
  cases cmp
  · rw [ite_eq_right Bool.false_ne_true] at h; simp at h
  rw [ite_eq_left rfl] at h
  obtain ⟨a, imm, hop0, ha, himm⟩ : ∃ a imm, x.mf.ops.val[p.val]? = some (.CmpRI a imm) ∧
      a.val = key.val ∧ imm.bv.signExtend 64 = w.bv := by
    cases o with
    | none => simp at hcmp
    | some op =>
      obtain ⟨a, imm, rfl, ha, himm⟩ := compares_ok hcmp
      exact ⟨a, imm, ho'.symm, ha, himm⟩
  obtain ⟨p1, hp1, h⟩ := bind_ok_iff.mp h
  have hp1v := add_one_ok hp1
  obtain ⟨o1, ho1, h⟩ := bind_ok_iff.mp h
  have ho1' := op_ok ho1
  rw [hp1v] at ho1'
  cases o1 with
  | none => simp at h
  | some mo =>
  cases mo with
  | Jcc cond label =>
    simp only at h
    obtain ⟨q, hq, h⟩ := bind_ok_iff.mp h
    have hq' := label_pos_ok (arch := arch) hq
    by_cases hqn : q = mach_verify.cert.NONE
    · rw [ite_eq_left hqn] at h; simp at h
    rw [ite_eq_right hqn] at h
    have hqn' : labelPos (absFx x arch).labels label.val ≠ NONE := by
      rw [← hq']; exact fun e => hqn (UScalar.eq_of_val_eq (by rw [e, none_val]))
    obtain ⟨q1, hq1, h⟩ := bind_ok_iff.mp h
    have hq1v : q1.val = q.val := by rw [lift_ok hq1, u32_usize]
    obtain ⟨o2, ho2, h⟩ := bind_ok_iff.mp h
    have ho2' := op_ok ho2
    rw [hq1v, hq'] at ho2'
    obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
    cases b
    · rw [ite_eq_right Bool.false_ne_true] at h; simp at h
    rw [ite_eq_left rfl] at h
    obtain ⟨l2, hl2⟩ : ∃ l2, o2 = some (.Label l2) := by
      cases o2 with
      | none => simp at hb
      | some mo1 =>
        cases mo1 with
        | Label l2 => exact ⟨l2, rfl⟩
        | _ => simp at hb
    rw [hl2] at ho2'
    unfold switchCmp
    rw [hop0]
    dsimp only
    rw [ite_eq_left ⟨ha, himm⟩, ← ho1']
    dsimp only
    rw [ite_eq_left hqn', ← ho2']
    dsimp only
    cases cond with
    | Eq =>
      simp only at h
      obtain ⟨q2, hq2, h⟩ := bind_ok_iff.mp h
      have hq2v : q2.val = q.val := by rw [lift_ok hq2, u32_usize]
      obtain ⟨e, he, h⟩ := bind_ok_iff.mp h
      have hev := add_one_ok he
      obtain ⟨n, hn, h⟩ := bind_ok_iff.mp h
      have hnv : n.val = p.val + 2 := by simpa using (uadd_val hn).1
      obtain ⟨rfl, rfl⟩ : e = eq ∧ n = ne := by simpa using h
      rw [hev, hnv, hq2v, hq']
    | Ne =>
      simp only at h
      obtain ⟨n, hn, h⟩ := bind_ok_iff.mp h
      have hnv : n.val = p.val + 2 := by simpa using (uadd_val hn).1
      obtain ⟨q2, hq2, h⟩ := bind_ok_iff.mp h
      have hq2v : q2.val = q.val := by rw [lift_ok hq2, u32_usize]
      obtain ⟨e, he, h⟩ := bind_ok_iff.mp h
      have hev := add_one_ok he
      obtain ⟨rfl, rfl⟩ : n = eq ∧ e = ne := by simpa using h
      rw [hev, hnv, hq2v, hq']
    | _ => simp at h
  | _ => simp at h

/-! ## One edge -/

theorem arm_loc_ok_ok (ar : ArchRel x.a arch) (asc : RowsAscending x) {i target k c s m : Usize}
    {args : Slice ssa.ValId} {e : RLoc} {sb : ssa.SsaBlock}
    (hsb : x.f.blocks.val[target.val]? = some sb)
    (hsmall : sb.params.val.length < 4294967295)
    (h : mach_verify.cert.arm_loc_ok x i target (k, c) (s, m) args e = .ok true) :
    armLocOk (absFx x arch) i.val k.val c.val s.val m.val sb.params.val args.val (locAbs e) =
      true := by
  unfold mach_verify.cert.arm_loc_ok at h
  dsimp only at h
  obtain ⟨l2, hl2, h⟩ := bind_ok_iff.mp h
  have hl2' := src_of_vloc_ok hl2
  obtain ⟨l1, hl1, h⟩ := bind_ok_iff.mp h
  have hl1' := msrc_ok (arch := arch) ar hl1
  obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
  have hb' := src_ok_ok hb
  cases b
  · rw [ite_eq_right Bool.false_ne_true] at h; simp at h
  rw [ite_eq_left rfl] at h
  obtain ⟨b1, hb1, h⟩ := bind_ok_iff.mp h
  have hb1' := src_ok_ok hb1
  cases b1
  · rw [ite_eq_right Bool.false_ne_true] at h; simp at h
  rw [ite_eq_left rfl] at h
  obtain ⟨src, hsrc, h⟩ := bind_ok_iff.mp h
  have hsrc' := msrc_ok (arch := arch) ar hsrc
  obtain ⟨sb', hsb', h⟩ := bind_ok_iff.mp h
  obtain ⟨_, hsbv⟩ := vec_index_ok hsb'
  obtain ⟨_, hsbe⟩ := getElem?_some hsb
  have hsbq : sb' = sb := hsbv.trans hsbe
  subst hsbq
  obtain ⟨at', hat, h⟩ := bind_ok_iff.mp h
  have hat' : opt at'.val = indexOf sb'.params.val e.id := by
    simpa [alloc.vec.Vec.deref] using index_of_ok (vs := alloc.vec.Vec.deref sb'.params)
      (by simpa [alloc.vec.Vec.deref] using hsmall) hat
  unfold armLocOk
  rw [show (locAbs e).loc = vlocAbs e.loc from rfl, show (locAbs e).id = e.id from rfl, ← hl2',
    ← hl1', ← hsrc', absFx_frame, absFx_save, ← hb', ← hb1']
  refine and_true_intro rfl ?_
  by_cases hnone : at' = mach_verify.cert.NONE
  · rw [ite_eq_left hnone] at h
    have hidx : indexOf sb'.params.val e.id = none := by
      rw [← hat', hnone]; simp [opt, mach_verify.cert.NONE, NONE]; try rfl
    rw [hidx]
    dsimp only
    obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
    rw [← loc_ok' (arch := arch) asc ho]
    cases o with
    | none => simp at h
    | some l =>
      simp only at h
      obtain ⟨s2, hs2, h⟩ := bind_ok_iff.mp h
      have e1 : src = s2 := by simpa using src_eq_ok h
      simp only [Option.map_some, decide_eq_true_eq]
      rw [← src_of_vloc_ok hs2, e1]
  · rw [ite_eq_right hnone] at h
    have hidx : indexOf sb'.params.val e.id = some at'.val := by
      rw [← hat']; simp [opt]; intro hc; apply hnone
      apply (UScalar.eq_equiv _ _).mpr; simp [mach_verify.cert.NONE]
      simpa [NONE, U32.rMax] using hc
    obtain ⟨i1, hi1, h⟩ := bind_ok_iff.mp h
    split at h
    swap
    · simp at h
    obtain ⟨i3, hi3, h⟩ := bind_ok_iff.mp h
    have hi3v : i3.val = at'.val := by rw [lift_ok hi3, u32_usize]
    obtain ⟨vi, hvi, h⟩ := bind_ok_iff.mp h
    obtain ⟨hvl, hvv⟩ := slice_index_ok' hvi
    have hget : args.val[at'.val]? = some vi := by
      rw [← hi3v, List.getElem?_eq_getElem hvl, hvv]
    rw [hidx]
    dsimp only
    rw [hget]
    dsimp only
    obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
    rw [← loc_ok' (arch := arch) asc ho]
    cases o with
    | none => simp at h
    | some l =>
      simp only at h
      obtain ⟨s2, hs2, h⟩ := bind_ok_iff.mp h
      have e1 : src = s2 := by simpa using src_eq_ok h
      simp only [Option.map_some, decide_eq_true_eq]
      rw [← src_of_vloc_ok hs2, e1]

/-- `arm_row`'s typed-argument loop. -/
theorem arm_typed_loop {target : Usize} {args : Slice ssa.ValId} {sb : ssa.SsaBlock}
    (hsb : x.f.blocks.val[target.val]? = some sb) :
    ∀ j typed, mach_verify.cert.arm_row_loop0 x.a x.f.id x.f.mod_atom x.f.fun_atom x.f.arity
      x.f.conv x.f.param_types x.f.ret_types x.f.blocks x.f.val_types x.mf x.frame x.save
      x.label_at x.block_row x.cert target args j typed = .ok true →
      typed = true ∧ ∀ k, j.val ≤ k → k < args.val.length →
        (match args.val[k]? with
          | some a => argTyped (absFx x arch) sb.params.val k a
          | none => false) = true := by
  apply loop_all_of args.val.length _ (fun j typed => mach_verify.cert.arm_row_loop0 x.a x.f.id
      x.f.mod_atom x.f.fun_atom x.f.arity x.f.conv x.f.param_types x.f.ret_types x.f.blocks
      x.f.val_types x.mf x.frame x.save x.label_at x.block_row x.cert target args j typed)
  · intro j ok1 r hge h
    unfold mach_verify.cert.arm_row_loop0 at h
    simp only [Slice.len] at h
    rw [ite_eq_right (by scalar_tac)] at h
    simpa using h.symm
  · intro j ok1 hlt h
    unfold mach_verify.cert.arm_row_loop0 at h
    simp only [Slice.len] at h
    rw [ite_eq_left (by scalar_tac)] at h
    obtain ⟨vi, hvi, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, hvv⟩ := slice_index_ok' hvi
    obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
    have hb' := arg_typed_ok (arch := arch) hsb hb
    obtain ⟨t1, ht1, h⟩ := bind_ok_iff.mp h
    obtain ⟨j1, hj1, h⟩ := bind_ok_iff.mp h
    refine ⟨j1, t1, add_one_ok hj1, h, fun ht => ?_⟩
    have hbt : b = true ∧ ok1 = true := by
      cases b
      · simp at ht1; subst ht1; simp at ht
      · simp at ht1; subst ht1; exact ⟨rfl, ht⟩
    refine ⟨hbt.2, ?_⟩
    rw [List.getElem?_eq_getElem (by scalar_tac), ← hvv]
    simp only
    rw [← hb', hbt.1]

/-- `arm_row`'s location loop. -/
theorem arm_locs_loop (ar : ArchRel x.a arch) (asc : RowsAscending x)
    {i target k c s m : Usize} {args : Slice ssa.ValId} {sb : ssa.SsaBlock} {r2 : RRow}
    (hsb : x.f.blocks.val[target.val]? = some sb) (hsmall : sb.params.val.length < 4294967295) :
    ∀ j ok1, mach_verify.cert.arm_row_loop1 x.a x.f.id x.f.mod_atom x.f.fun_atom x.f.arity
      x.f.conv x.f.param_types x.f.ret_types x.f.blocks x.f.val_types x.mf.id x.mf.mod_atom
      x.mf.fun_atom x.mf.arity x.mf.nparams x.mf.nrets x.mf.frame_size x.mf.saved_csr_mask
      x.mf.num_labels x.mf.ops x.mf.jump_tables x.mf.safepoints x.mf.regalloc
      x.mf.regalloc_source x.mf.prims x.frame x.save x.label_at x.block_row x.cert i target args
      k c s m r2 j ok1 = .ok true →
      ok1 = true ∧ ∀ q, j.val ≤ q → (hq : q < r2.loc.val.length) →
        armLocOk (absFx x arch) i.val k.val c.val s.val m.val sb.params.val args.val
          (locAbs r2.loc.val[q]) = true := by
  have H := loop_all_of r2.loc.val.length
    (fun q => ∀ hq : q < r2.loc.val.length, armLocOk (absFx x arch) i.val k.val c.val s.val m.val
      sb.params.val args.val (locAbs r2.loc.val[q]) = true)
    (fun j ok1 => mach_verify.cert.arm_row_loop1 x.a x.f.id x.f.mod_atom x.f.fun_atom x.f.arity
      x.f.conv x.f.param_types x.f.ret_types x.f.blocks x.f.val_types x.mf.id x.mf.mod_atom
      x.mf.fun_atom x.mf.arity x.mf.nparams x.mf.nrets x.mf.frame_size x.mf.saved_csr_mask
      x.mf.num_labels x.mf.ops x.mf.jump_tables x.mf.safepoints x.mf.regalloc
      x.mf.regalloc_source x.mf.prims x.frame x.save x.label_at x.block_row x.cert i target args
      k c s m r2 j ok1)
    (by
      intro j ok1 r hge h
      unfold mach_verify.cert.arm_row_loop1 at h
      simp only [alloc.vec.Vec.len] at h
      rw [ite_eq_right (by scalar_tac)] at h
      simpa using h.symm)
    (by
      intro j ok1 hlt h
      unfold mach_verify.cert.arm_row_loop1 at h
      simp only [alloc.vec.Vec.len] at h
      rw [ite_eq_left (by scalar_tac)] at h
      obtain ⟨le, hle, h⟩ := bind_ok_iff.mp h
      obtain ⟨_, hlv⟩ := vec_index_ok hle
      obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
      obtain ⟨o2, ho2, h⟩ := bind_ok_iff.mp h
      obtain ⟨j1, hj1, h⟩ := bind_ok_iff.mp h
      refine ⟨j1, o2, add_one_ok hj1, h, fun ht => ?_⟩
      have hbt : b = true ∧ ok1 = true := by
        cases b
        · simp at ho2; subst ho2; simp at ht
        · simp at ho2; subst ho2; exact ⟨rfl, ht⟩
      obtain ⟨hbt, hok⟩ := hbt
      subst hbt
      refine ⟨hok, fun hq => ?_⟩
      rw [← hlv]
      exact arm_loc_ok_ok (x := x) ar asc hsb hsmall hb)
  intro j ok1 h
  obtain ⟨h1, h2⟩ := H j ok1 h
  exact ⟨h1, fun q hq hq' => h2 q hq hq' hq'⟩

/-- **`arm_row` accepting** gives the mirror's `armRow`. -/
theorem arm_row_ok (ar : ArchRel x.a arch) (asc : RowsAscending x) {i k c s target : Usize}
    {tid : ssa.BlockId} (htid : target.val = tid.val) {args : Slice ssa.ValId}
    (h : mach_verify.cert.arm_row x i (k, c) s target args = .ok (.Ok ())) :
    armRow (absFx x arch) i.val k.val c.val s.val tid args.val = true := by
  unfold mach_verify.cert.arm_row at h
  dsimp only at h
  replace h : (if target ≥ alloc.vec.Vec.len x.f.blocks then _ else _) = _ := h
  by_cases htlt : target ≥ alloc.vec.Vec.len x.f.blocks
  · rw [ite_eq_left htlt] at h; simp at h
  rw [ite_eq_right htlt] at h
  obtain ⟨sb, hsb, h⟩ := bind_ok_iff.mp h
  obtain ⟨htl, hsbv⟩ := vec_index_ok hsb
  have hsbo : x.f.blocks.val[target.val]? = some sb := by rw [hsbv]; simp
  simp only [alloc.vec.Vec.len, Slice.len] at h
  split at h
  · simp at h
  rename_i hlen
  simp only [lift, bind_ok] at h
  split at h
  · simp at h
  rename_i hnone
  have hcast : (UScalar.cast .Usize mach_verify.cert.NONE : Usize).val = 4294967295 := by
    rw [u32_usize, none_val]; rfl
  have hsm : sb.params.val.length < 4294967295 := by
    have := hnone
    simp only [ge_iff_le, not_le, UScalar.lt_equiv, hcast] at this
    simpa using this
  obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
  have hb' := nodup_ok hb
  split at h
  swap
  · simp at h
  rename_i hbt
  obtain ⟨typed, htyped, h⟩ := bind_ok_iff.mp h
  split at h
  swap
  · simp at h
  rename_i htt
  subst htt
  have htyp := (arm_typed_loop (arch := arch) hsbo 0#usize true htyped).2
  obtain ⟨i6, hi6, h⟩ := bind_ok_iff.mp h
  obtain ⟨hbr, hi6v⟩ := vec_index_ok hi6
  try simp only [lift, bind_ok] at h
  obtain ⟨kt, hkt, h⟩ := bind_ok_iff.mp h
  have hkt' := op_at_ok (arch := arch) hkt
  rw [u32_usize] at hkt'
  by_cases hktn : kt = mach_verify.cert.NONE
  · rw [ite_eq_left hktn] at h; simp at h
  rw [ite_eq_right hktn] at h
  try simp only [lift, bind_ok] at h
  obtain ⟨s3, hs3, h⟩ := bind_ok_iff.mp h
  have hs3' : s3.val = skipLabels x.mf.ops.val s.val := by
    simpa [alloc.vec.Vec.deref] using skip_labels_ok hs3
  obtain ⟨mend, hmend, h⟩ := bind_ok_iff.mp h
  have hmend' : mend.val = movesEnd x.mf.ops.val s3.val := by
    simpa [alloc.vec.Vec.deref] using moves_end_ok hmend
  obtain ⟨m, hm, h⟩ := bind_ok_iff.mp h
  obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
  have ho' := edge_ops_ok (arch := arch) ho
  have hkt1 : (UScalar.cast .Usize kt : Usize).val = (absFx x arch).opAtR i6.val := by
    rw [u32_usize]; exact hkt'
  have hmv : m.val = armM (absFx x arch) s3.val ((absFx x arch).opAtR i6.val) := by
    unfold armM
    rw [absFx_ops, ← hmend', ← hkt1]
    split at hm
    · rename_i h1
      split at hm
      · rename_i h2
        rw [ite_eq_left ⟨by scalar_tac, by scalar_tac⟩, Result.ok_injective hm]
      · rename_i h2
        rw [ite_eq_right (fun e => h2 (by scalar_tac)), Result.ok_injective hm]
    · rename_i h1
      rw [ite_eq_right (fun e => h1 (by scalar_tac)), Result.ok_injective hm]
  rw [hmv, hkt1] at ho'
  cases o with
  | none => simp [core.option.Option.is_none] at h
  | some ed =>
  rw [ite_eq_right (by simp [core.option.Option.is_none])] at h
  obtain ⟨b1, hb1, h⟩ := bind_ok_iff.mp h
  have hb1' := moves_ok_ok ar hb1
  cases b1
  · rw [ite_eq_right Bool.false_ne_true] at h; simp at h
  rw [ite_eq_left rfl] at h
  obtain ⟨o1, ho1, h⟩ := bind_ok_iff.mp h
  have hrow := row_ok (arch := arch) ho1
  rw [u32_usize] at hrow
  cases o1 with
  | none => simp at h
  | some r =>
  simp only at h
  obtain ⟨ok1, hok1, h⟩ := bind_ok_iff.mp h
  cases ok1
  · rw [ite_eq_right Bool.false_ne_true] at h; simp at h
  have hl := (arm_locs_loop (arch := arch) ar asc hsbo hsm 0#usize true hok1).2
  have hlen' : sb.params.val.length = args.val.length := by
    simp at hlen; scalar_tac
  have hnd : nodupB sb.params.val = true := by
    rw [hbt] at hb'; simpa [alloc.vec.Vec.deref] using hb'.symm
  have hall : (List.range args.val.length).all (fun j => match args.val[j]? with
      | some a => argTyped (absFx x arch) sb.params.val j a
      | none => false) = true := by
    simp only [List.all_eq_true, List.mem_range]
    intro j hj
    exact htyp j (Nat.zero_le _) hj
  have hktn' : (absFx x arch).opAtR i6.val ≠ NONE := by
    rw [← hkt']; exact fun e => hktn (UScalar.eq_of_val_eq (by rw [e, none_val]))
  have hbrow : (absFx x arch).blockRow[target.val]? = some i6.val := by
    simp [hi6v, List.getElem?_eq_getElem hbr]
  unfold armRow
  rw [absFx_f, ← htid, hsbo, hbrow, absFx_ops, ← hs3']
  dsimp only
  refine and_true_intro (and_true_intro (and_true_intro (and_true_intro (and_true_intro
    (and_true_intro hnd (decide_eq_true hlen')) hall) (decide_eq_true hktn')) ?_) ?_) ?_
  · rw [← ho']; rfl
  · rw [← hmv]; exact hb1'.symm
  · rw [← hrow, ← hmv]
    simp only [Option.map_some, rowAbs, List.all_map]
    rw [List.all_eq_true]
    intro e he
    simp only [Function.comp_apply]
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem he
    exact hl q (Nat.zero_le _) hq

/-- A refusal of `arm_row` has a reason: `switch_row`'s loop reads `0` as "accepted". -/
theorem arm_row_err {i s target : Usize} {kc : Usize × Usize} {args : Slice ssa.ValId}
    (h : mach_verify.cert.arm_row x i kc s target args = .ok (.Err 0#u16)) : False := by
  unfold mach_verify.cert.arm_row at h
  obtain ⟨k, c⟩ := kc
  dsimp only at h
  replace h : (if target ≥ alloc.vec.Vec.len x.f.blocks then _ else _) = _ := h
  split at h
  · simp at h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  split at h
  · simp at h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  split at h
  · simp at h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  split at h
  swap
  · simp at h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  split at h
  swap
  · simp at h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  split at h
  · simp at h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  split at h
  · simp at h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  split at h
  swap
  · simp at h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  split at h
  · simp at h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  split at h <;> simp at h

/-! ## The chain -/

theorem switch_case_ok (ar : ArchRel x.a arch) (asc : RowsAscending x) {i k c p p2 : Usize}
    {key : U8} {cs : ssa.SwitchCase}
    (h : mach_verify.cert.switch_case x i (k, c) key p cs = .ok (p2, 0#u16)) :
    ∃ w eq, switchWord cs.key = some w ∧
      switchCmp (absFx x arch).ops (absFx x arch).labels p.val key.val w = some (eq, p2.val) ∧
      armRow (absFx x arch) i.val k.val c.val eq cs.target cs.args.val = true := by
  unfold mach_verify.cert.switch_case at h
  obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
  cases o with
  | none => simp at h
  | some w =>
  simp only at h
  obtain ⟨o1, ho1, h⟩ := bind_ok_iff.mp h
  cases o1 with
  | none => simp at h
  | some en =>
  obtain ⟨eq, ne⟩ := en
  simp only at h
  obtain ⟨t, ht, h⟩ := bind_ok_iff.mp h
  have htv : t.val = cs.target.val := by rw [lift_ok ht, u32_usize]
  obtain ⟨r, hr, h⟩ := bind_ok_iff.mp h
  cases r with
  | Ok u =>
    obtain rfl : ne = p2 := by simpa using h
    exact ⟨w.bv, eq.val, switch_key_word_ok ho, switch_cmp_ok ho1, by
      have := arm_row_ok ar asc htv hr
      rwa [BeamcProofs.Ssa.deref_val] at this⟩
  | Err why =>
    obtain ⟨-, rfl⟩ : p = p2 ∧ why = 0#u16 := by simpa using h
    exact (arm_row_err hr).elim

theorem switch_loop_ok (ar : ArchRel x.a arch) (asc : RowsAscending x) {i k c : Usize} {key : U8}
    {cases : Slice ssa.SwitchCase} {d : ssa.BlockId} {da : List ssa.ValId} {q : Usize} :
    ∀ n (p : Usize) (why : U16) (j : Usize), cases.val.length - j.val = n →
      mach_verify.cert.switch_row_loop x.a x.f x.mf.id x.mf.mod_atom x.mf.fun_atom x.mf.arity
        x.mf.nparams x.mf.nrets x.mf.frame_size x.mf.saved_csr_mask x.mf.num_labels x.mf.ops
        x.mf.jump_tables x.mf.safepoints x.mf.regalloc x.mf.regalloc_source x.mf.prims x.frame
        x.save x.label_at x.block_row x.cert i cases k c key p why j = .ok (q, 0#u16) →
      why = 0#u16 ∧ (armRow (absFx x arch) i.val k.val c.val q.val d da = true →
        chainRow (absFx x arch) i.val k.val c.val key.val d da (cases.val.drop j.val) p.val =
          true) := by
  intro n
  induction n with
  | zero =>
    intro p why j hn h
    unfold mach_verify.cert.switch_row_loop at h
    simp only [Slice.len] at h
    rw [ite_eq_right (by scalar_tac)] at h
    obtain ⟨rfl, rfl⟩ : p = q ∧ why = 0#u16 := by simpa using h
    exact ⟨rfl, fun a => by rw [List.drop_eq_nil_of_le (by omega)]; exact a⟩
  | succ n ih =>
    intro p why j hn h
    unfold mach_verify.cert.switch_row_loop at h
    simp only [Slice.len] at h
    rw [ite_eq_left (by scalar_tac)] at h
    by_cases hw : why = 0#u16
    swap
    · rw [ite_eq_right hw] at h
      exact absurd (by simpa using h : p = q ∧ why = 0#u16).2 hw
    rw [ite_eq_left hw] at h
    obtain ⟨sc, hsc, h⟩ := bind_ok_iff.mp h
    obtain ⟨hlt, hscv⟩ := slice_index_ok' hsc
    obtain ⟨⟨p2, w⟩, hcase, h⟩ := bind_ok_iff.mp h
    obtain ⟨j1, hj1, h⟩ := bind_ok_iff.mp h
    have hj1v := add_one_ok hj1
    obtain ⟨rfl, hrest⟩ := ih p2 w j1 (by omega) h
    obtain ⟨wd, eq, hwd, hcmp, harm⟩ := switch_case_ok (x := x) ar asc hcase
    refine ⟨hw, fun a => ?_⟩
    rw [List.drop_eq_getElem_cons hlt, ← hscv]
    unfold chainRow
    rw [hwd]
    dsimp only
    rw [hcmp]
    dsimp only
    refine and_true_intro harm ?_
    rw [← hj1v]
    exact hrest a

/-- **`switch_row` accepting** gives the mirror's `switchRow`. -/
theorem switch_row_ok (ar : ArchRel x.a arch) (asc : RowsAscending x) {i : Usize}
    {val : ssa.ValId} {kind : ssa.SwitchKind} {cases : Slice ssa.SwitchCase} {d : ssa.BlockId}
    {da : Slice ssa.ValId}
    (h : mach_verify.cert.switch_row x i val kind cases d da = .ok (.Ok ())) :
    switchRow (absFx x arch) i.val val kind cases.val d da.val = true := by
  unfold mach_verify.cert.switch_row at h
  obtain ⟨ex, hex, h⟩ := bind_ok_iff.mp h
  cases kind with
  | TupleArity =>
    obtain rfl : false = ex := by simpa using hex
    rw [ite_eq_right Bool.false_ne_true] at h; simp at h
  | Exact =>
  obtain rfl : true = ex := by simpa using hex
  rw [ite_eq_left rfl] at h
  obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
  have hb' := ty_is_ok (arch := arch) hb
  cases b
  · rw [ite_eq_right Bool.false_ne_true] at h; simp at h
  rw [ite_eq_left rfl] at h
  obtain ⟨em, hem, h⟩ := bind_ok_iff.mp h
  have hemv : em = decide (cases.length = 0) := by
    simpa [core.slice.Slice.is_empty] using hem.symm
  split at h
  · simp at h
  rename_i hne
  have hne' : (!cases.val.isEmpty) = true := by
    cases hc : cases.val with
    | nil => exact (hne (by rw [hemv]; simp [Slice.length, hc])).elim
    | cons _ _ => rfl
  obtain ⟨i2, hi2, h⟩ := bind_ok_iff.mp h
  obtain ⟨k, hk, h⟩ := bind_ok_iff.mp h
  have hkv : k.val = (absFx x arch).opAtR i.val := by
    rw [lift_ok hk, u32_usize]; exact op_at_ok (arch := arch) hi2
  obtain ⟨c, hc, h⟩ := bind_ok_iff.mp h
  have hcv : c.val = movesEnd x.mf.ops.val k.val := by
    simpa [alloc.vec.Vec.deref] using moves_end_ok hc
  obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
  have ho' := op_ok ho
  cases o with
  | none => simp at h
  | some mo =>
  cases mo with
  | CmpRI key imm =>
    simp only at h
    obtain ⟨o1, ho1, h⟩ := bind_ok_iff.mp h
    have ho1' := loc_ok' (arch := arch) asc ho1
    obtain ⟨held, hheld, h⟩ := bind_ok_iff.mp h
    cases held
    · rw [ite_eq_right Bool.false_ne_true] at h; simp at h
    rw [ite_eq_left rfl] at h
    obtain ⟨b1, hb1, h⟩ := bind_ok_iff.mp h
    have hb1' := is_gpr_ok hb1
    cases b1
    · rw [ite_eq_right Bool.false_ne_true] at h; simp at h
    rw [ite_eq_left rfl] at h
    obtain ⟨b2, hb2, h⟩ := bind_ok_iff.mp h
    have hb2' := moves_ok_ok ar hb2
    cases b2
    · rw [ite_eq_right Bool.false_ne_true] at h; simp at h
    rw [ite_eq_left rfl] at h
    obtain ⟨⟨p, why⟩, hloop, h⟩ := bind_ok_iff.mp h
    replace h : (if (why != 0#u16) = true then _ else _) = _ := h
    by_cases hw : why = 0#u16
    swap
    · rw [ite_eq_left (by simpa using hw)] at h; simp at h
    subst hw
    rw [ite_eq_right (by simp)] at h
    obtain ⟨t, ht, h⟩ := bind_ok_iff.mp h
    have harm := arm_row_ok ar asc (tid := d) (by rw [lift_ok ht, u32_usize]) h
    have hchain := (switch_loop_ok ar asc _ c 0#u16 0#usize rfl hloop).2 harm
    unfold switchRow
    rw [← hb', absFx_ops, ← hkv, ← hcv, ← ho']
    dsimp only
    refine and_true_intro (and_true_intro rfl hne') (and_true_intro (and_true_intro
      (and_true_intro ?_ hb1'.symm) hb2'.symm) (by simpa using hchain))
    rw [← ho1']
    cases o1 with
    | none => simp at hheld
    | some l =>
      simp only at hheld
      obtain ⟨s1, hs1, hheld⟩ := bind_ok_iff.mp hheld
      obtain ⟨s2, hs2, hheld⟩ := bind_ok_iff.mp hheld
      have e1 : s1 = s2 := by simpa using src_eq_ok hheld
      simp only [Option.map_some, decide_eq_true_eq]
      rw [← src_of_vloc_ok hs2, ← e1, msrc_ok (arch := arch) ar hs1]
      rfl
  | _ => simp at h

/-! ## The arguments of the cases -/

theorem cases_located_loop_ok (asc : RowsAscending x) {i : Usize} {cases : Slice ssa.SwitchCase} :
    ∀ n (j : Usize) (ok1 b : Bool), cases.val.length - j.val = n →
      mach_verify.cert.cases_located_loop x i cases j ok1 = .ok b →
      b = (ok1 && (cases.val.drop j.val).all
        (fun c => allLocated (absFx x arch) i.val c.args.val)) := by
  intro n
  induction n with
  | zero =>
    intro j ok1 b hn h
    unfold mach_verify.cert.cases_located_loop at h
    simp only [Slice.len] at h
    rw [ite_eq_right (by scalar_tac)] at h
    rw [← Result.ok_injective h, List.drop_eq_nil_of_le (by omega)]
    simp
  | succ n ih =>
    intro j ok1 b hn h
    unfold mach_verify.cert.cases_located_loop at h
    simp only [Slice.len] at h
    rw [ite_eq_left (by scalar_tac)] at h
    obtain ⟨sc, hsc, h⟩ := bind_ok_iff.mp h
    obtain ⟨hlt, hscv⟩ := slice_index_ok' hsc
    obtain ⟨l, hl, h⟩ := bind_ok_iff.mp h
    have hl' := all_located_ok (arch := arch) asc hl
    rw [BeamcProofs.Ssa.deref_val] at hl'
    obtain ⟨j1, hj1, h⟩ := bind_ok_iff.mp h
    have hj1v := add_one_ok hj1
    rw [ih j1 _ b (by omega) h, List.drop_eq_getElem_cons hlt, ← hscv, List.all_cons, ← hl',
      hj1v, Bool.and_assoc]

theorem cases_located_ok (asc : RowsAscending x) {i : Usize} {cases : Slice ssa.SwitchCase}
    {b : Bool} (h : mach_verify.cert.cases_located x i cases = .ok b) :
    b = cases.val.all (fun c => allLocated (absFx x arch) i.val c.args.val) := by
  have := cases_located_loop_ok (arch := arch) asc _ 0#usize true b rfl h
  simpa using this

end

end BeamcProofs.Sim.F0.CertBridge
