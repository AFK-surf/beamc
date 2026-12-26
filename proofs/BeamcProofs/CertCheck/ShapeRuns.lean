import BeamcProofs.CertCheck.ShapeOps

/-!
# CUT-STRUCT-UNCHECKED: the frame and the resolver's shape (reasons 102, 105, 112, V1b)

* 102 (`ShapeAcc.frameless`, `ShapeAcc.callRt_up`): a function with no frame has no op that needs one;
  in a function with a frame every runtime call has it up (`depthB`, the table of 61).
* 105 (`ShapeAcc.callInd`, `ShapeAcc.tailInd`): an indirect call ends the packed resolver's call
  `CallFunc ApplyMfaPacked; CmpRI cret, 0; Jcc Eq _`, an indirect jump that or `CallRt ApplyMfa`'s.
* 112 (`ShapeAcc.spStore`): a store off SP has the frame up and lies in it.
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.CertCheck.ShapeOps

open beamc_core BeamcProofs.Spec
open BeamcCore.Opt
open BeamcProofs.Sim BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.CertCheck BeamcProofs.Sim.F0.CertBridge
open MachEv MachRel
open BeamcCore.MachVerify
open Result ControlFlow
open BeamcProofs.CertCheck.StructFacts

/-! ## 105 -/

/-- Ops `j`, `j + 1`, `j + 2` are a resolver's call (`CallFunc` on the packed thunk, `CallRt ApplyMfa`), the test of
its answer and the branch on a raise. -/
structure ResolverAt (ops : List mach.MachOp) (cret : U8) (j : Nat) : Prop where
  call : (∃ f n, ops[j]? = some (.CallFunc f n) ∧ f.val = 2 ^ 32 - 4) ∨ ∃ n, ops[j]? = some (.CallRt .ApplyMfa n)
  cmp : ops[j + 1]? = some (.CmpRI cret 0#i32)
  jcc : ∃ l, ops[j + 2]? = some (.Jcc .Eq l)

theorem packed_ok {op : mach.MachOp}
    (h : BeamcCore.CertCheck.mach_verify.cert.is_packed_call op = ok true) :
    ∃ f n, op = .CallFunc f n ∧ f.val = 2 ^ 32 - 4 := by
  cases op with
  | CallFunc f n =>
    unfold BeamcCore.CertCheck.mach_verify.cert.is_packed_call at h
    dsimp only at h
    rw [id_applyMfaPacked, bind_ok] at h
    have e : f = 4294967292#u32 := of_decide_eq_true (Result.ok_injective h)
    exact ⟨f, n, rfl, by rw [e]; rfl⟩
  | _ => cases Result.ok_injective h

theorem resolver_ok {op : mach.MachOp}
    (h : BeamcCore.CertCheck.mach_verify.cert.is_resolver_call op = ok true) :
    (∃ f n, op = .CallFunc f n ∧ f.val = 2 ^ 32 - 4) ∨ ∃ n, op = .CallRt .ApplyMfa n := by
  cases op with
  | CallRt sym n =>
    refine .inr ⟨n, ?_⟩
    unfold BeamcCore.CertCheck.mach_verify.cert.is_resolver_call
      BeamcCore.CertCheck.mach.RtSym.Insts.CoreCmpPartialEqRtSym.eq at h
    cases sym <;> first
      | rfl
      | (exfalso
         revert h
         simp (config := { decide := true }) [read_discriminant, beamc_core.mach.RtSym.read_discriminant])
  | _ => exact .inl (packed_ok h)

theorem cmp_zero_ok {op : mach.MachOp} {r : U8}
    (h : BeamcCore.CertCheck.mach_verify.cert.is_cmp_zero op r = ok true) : op = .CmpRI r 0#i32 := by
  cases op with
  | CmpRI a imm =>
    unfold BeamcCore.CertCheck.mach_verify.cert.is_cmp_zero at h
    dsimp only at h
    rcases ite_eq_iff.mp h with ⟨rfl, h'⟩ | ⟨_, h⟩
    · have e : imm = 0#i32 := of_decide_eq_true (Result.ok_injective h')
      rw [e]
    · simp at h
  | _ => cases Result.ok_injective h

theorem cond_eq_true {c : beamc_core.mach.Cond}
    (h : BeamcCore.CertCheck.mach.Cond.Insts.CoreCmpPartialEqCond.eq c .Eq = ok true) : c = .Eq := by
  unfold BeamcCore.CertCheck.mach.Cond.Insts.CoreCmpPartialEqCond.eq at h
  have e := of_decide_eq_true (Result.ok_injective h)
  cases c
  all_goals first
    | rfl
    | (exfalso
       have e' := congrArg IScalar.val e
       simp [read_discriminant, beamc_core.mach.Cond.read_discriminant] at e')
    | (exfalso
       have e' := congrArg IScalar.val e
       simp [read_discriminant, beamc_core.mach.Cond.read_discriminant] at e'
       omega)

theorem jcc_eq_ok {op : mach.MachOp}
    (h : BeamcCore.CertCheck.mach_verify.cert.is_jcc_eq op = ok true) : ∃ l, op = .Jcc .Eq l := by
  cases op with
  | Jcc c l =>
    rw [cond_eq_true h]; exact ⟨l, rfl⟩
  | _ => cases Result.ok_injective h

theorem frame_exit_ok {op : mach.MachOp}
    (h : BeamcCore.CertCheck.mach_verify.cert.is_frame_exit op = ok true) : ∃ fr, op = .FrameExit fr := by
  cases op with
  | FrameExit fr => exact ⟨fr, rfl⟩
  | _ => cases Result.ok_injective h

theorem at_of_sidx {xs : List mach.MachOp} {i : Usize} {n : Nat} {mo : mach.MachOp}
    (h : ∃ h : i.val < xs.length, mo = xs[i.val]) (e : i.val = n) : xs[n]? = some mo := by
  obtain ⟨hlt, rfl⟩ := h
  subst e
  exact List.getElem?_eq_getElem hlt

theorem resolver_head_ok {ops : Slice mach.MachOp} {cret : U8} {k : Usize}
    (h : BeamcCore.CertCheck.mach_verify.cert.resolver_head ops cret k = ok true) :
    ResolverAt ops.val cret k.val := by
  unfold BeamcCore.CertCheck.mach_verify.cert.resolver_head at h
  obtain ⟨i, hi, h⟩ := bind_ok_iff.mp h
  have hiv : i.val = k.val + 2 := by simpa using (uadd_val hi).1
  dsimp only at h
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
  · simp at h
  obtain ⟨mo, hmo, h⟩ := bind_ok_iff.mp h
  obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
  cases b
  · simp at h
  rw [if_pos rfl] at h
  obtain ⟨i2, hi2, h⟩ := bind_ok_iff.mp h
  have hi2v := add_one_ok hi2
  obtain ⟨mo1, hmo1, h⟩ := bind_ok_iff.mp h
  obtain ⟨b1, hb1, h⟩ := bind_ok_iff.mp h
  cases b1
  · simp at h
  rw [if_pos rfl] at h
  obtain ⟨mo2, hmo2, h⟩ := bind_ok_iff.mp h
  have a0 := at_of_sidx (BeamcProofs.Ssa.sidx_ok _ _ _ hmo) rfl
  have a1 := at_of_sidx (BeamcProofs.Ssa.sidx_ok _ _ _ hmo1) hi2v
  have a2 := at_of_sidx (BeamcProofs.Ssa.sidx_ok _ _ _ hmo2) hiv
  obtain ⟨l, rfl⟩ := jcc_eq_ok h
  obtain rfl := cmp_zero_ok hb1
  refine ⟨?_, a1, ⟨l, a2⟩⟩
  rcases resolver_ok hb with ⟨f, n, rfl, hf⟩ | ⟨n, rfl⟩
  · exact .inl ⟨f, n, a0, hf⟩
  · exact .inr ⟨n, a0⟩

theorem usub_eq {k i c : Usize} (h : k - c = ok i) : i.val + c.val = k.val := by
  have := UScalar.sub_equiv k c
  rw [h] at this
  simp at this
  omega

/-- 105 at every op. -/
theorem ShapeAcc.indAt {target : Target} {nfuncs : Usize} {x : RFx} (a : ShapeAcc target nfuncs x) :
    ∀ q, q < x.mf.ops.val.length → ∃ k : Usize, k.val = q ∧
      BeamcCore.CertCheck.mach_verify.cert.ind_jump_ok (alloc.vec.Vec.deref x.mf.ops) x.a.ret k =
        ok true := by
  refine scan ?_ ?_ a.ind
  · intro q ok1 q' ok' hs
    replace hs : BeamcCore.CertCheck.mach_verify.cert.ind_jumps_ok_loop.body x q ok1 =
      ok (cont (q', ok')) := hs
    unfold BeamcCore.CertCheck.mach_verify.cert.ind_jumps_ok_loop.body at hs
    dsimp only at hs
    rcases ite_eq_iff.mp hs with ⟨_, hs⟩ | ⟨_, hs⟩
    swap
    · cases Result.ok_injective hs
    obtain ⟨b, hfb, hs⟩ := bind_ok_iff.mp hs
    obtain ⟨ok2, ho, hs⟩ := bind_ok_iff.mp hs
    obtain ⟨k1, hk1, hs⟩ := bind_ok_iff.mp hs
    cases Result.ok_injective hs
    refine ⟨add_one_ok hk1, fun ht => ?_⟩
    obtain ⟨rfl, h1⟩ := gate ho ht
    exact ⟨h1, q, rfl, hfb⟩
  · intro q ok1 r hd
    replace hd : BeamcCore.CertCheck.mach_verify.cert.ind_jumps_ok_loop.body x q ok1 = ok (done r) := hd
    unfold BeamcCore.CertCheck.mach_verify.cert.ind_jumps_ok_loop.body at hd
    dsimp only at hd
    rcases ite_eq_iff.mp hd with ⟨_, hd⟩ | ⟨hge, hd⟩
    · exfalso
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      cases Result.ok_injective hd
    · cases Result.ok_injective hd
      exact ⟨rfl, by simpa [alloc.vec.Vec.len] using hge⟩

/-- 105: a `CallInd` ends a packed resolver's call. -/
theorem ShapeAcc.callInd {target : Target} {nfuncs : Usize} {x : RFx} (a : ShapeAcc target nfuncs x)
    {q : Nat} {r : U8} {n : U32} (hk : x.mf.ops.val[q]? = some (.CallInd r n)) :
    r = x.a.ret ∧ ∃ j, q = j + 3 ∧ ResolverAt x.mf.ops.val x.a.ret j ∧
      ∃ f n, x.mf.ops.val[j]? = some (.CallFunc f n) ∧ f.val = 2 ^ 32 - 4 := by
  obtain ⟨k, rfl, h⟩ := a.indAt q (List.getElem?_eq_some_iff.mp hk).1
  unfold BeamcCore.CertCheck.mach_verify.cert.ind_jump_ok at h
  obtain ⟨mo, hmo, h⟩ := bind_ok_iff.mp h
  have hat := at_of_sidx (BeamcProofs.Ssa.sidx_ok _ _ _ hmo) rfl
  rw [BeamcProofs.Ssa.deref_val] at hat
  rw [hk] at hat
  cases Option.some.inj hat
  dsimp only at h
  rcases ite_eq_iff.mp h with ⟨hr, h⟩ | ⟨_, h⟩
  swap
  · simp at h
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
  swap
  · simp at h
  obtain ⟨i, hi, h⟩ := bind_ok_iff.mp h
  have hiv : i.val + 3 = k.val := by simpa using usub_eq hi
  obtain ⟨mo1, hmo1, h⟩ := bind_ok_iff.mp h
  obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
  cases b
  · simp at h
  rw [if_pos rfl] at h
  have rv := resolver_head_ok h
  obtain ⟨f, m, rfl, hf⟩ := packed_ok hb
  have pk := at_of_sidx (BeamcProofs.Ssa.sidx_ok _ _ _ hmo1) rfl
  rw [BeamcProofs.Ssa.deref_val] at rv pk
  exact ⟨hr, i.val, hiv.symm, rv, f, m, pk, hf⟩

/-- 105: a `TailJmpInd` ends a resolver's call, right after the frame's exit. -/
theorem ShapeAcc.tailInd {target : Target} {nfuncs : Usize} {x : RFx} (a : ShapeAcc target nfuncs x)
    {q : Nat} {r : U8} (hk : x.mf.ops.val[q]? = some (.TailJmpInd r)) :
    r = x.a.ret ∧ ∃ j, q = j + 4 ∧ (∃ fr, x.mf.ops.val[j + 3]? = some (.FrameExit fr)) ∧
      ResolverAt x.mf.ops.val x.a.ret j := by
  obtain ⟨k, rfl, h⟩ := a.indAt q (List.getElem?_eq_some_iff.mp hk).1
  unfold BeamcCore.CertCheck.mach_verify.cert.ind_jump_ok at h
  obtain ⟨mo, hmo, h⟩ := bind_ok_iff.mp h
  have hat := at_of_sidx (BeamcProofs.Ssa.sidx_ok _ _ _ hmo) rfl
  rw [BeamcProofs.Ssa.deref_val] at hat
  rw [hk] at hat
  cases Option.some.inj hat
  dsimp only at h
  rcases ite_eq_iff.mp h with ⟨hr, h⟩ | ⟨_, h⟩
  swap
  · simp at h
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
  swap
  · simp at h
  obtain ⟨i, hi, h⟩ := bind_ok_iff.mp h
  have hiv : i.val + 1 = k.val := by simpa using usub_eq hi
  obtain ⟨mo1, hmo1, h⟩ := bind_ok_iff.mp h
  obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
  cases b
  · simp at h
  rw [if_pos rfl] at h
  obtain ⟨i1, hi1, h⟩ := bind_ok_iff.mp h
  have hi1v : i1.val + 4 = k.val := by simpa using usub_eq hi1
  have rv := resolver_head_ok h
  obtain ⟨fr, rfl⟩ := frame_exit_ok hb
  have fe := at_of_sidx (n := i1.val + 3) (BeamcProofs.Ssa.sidx_ok _ _ _ hmo1) (by omega)
  rw [BeamcProofs.Ssa.deref_val] at rv fe
  exact ⟨hr, i1.val, hi1v.symm, ⟨fr, fe⟩, rv⟩

/-! ## 102 -/

/-- An op that may run at the entry stack pointer of a function with no frame (x86-64). -/
def NoFrameOp : mach.MachOp → Prop
  | .CallFunc _ _ | .CallInd _ _ | .GrowStack _ => False
  | .CallRt sym _ => Arch.x86.callAlign (.rt sym) = 8
  | _ => True

theorem needs_frame_ok {op : mach.MachOp}
    (h : BeamcCore.CertCheck.mach.op_needs_frame .LinuxX86_64 op = ok false) : NoFrameOp op := by
  cases op with
  | CallRt sym n =>
    cases sym <;> first | rfl | (exfalso; revert h
                                 unfold BeamcCore.CertCheck.mach.op_needs_frame
                                   BeamcCore.CertCheck.mach.x64_rt_allows_zero_frame
                                 simp)
  | CallFunc _ _ | CallInd _ _ | GrowStack _ => cases Result.ok_injective h
  | _ => trivial

/-- 102 at every op, with the table `depthB` of 61 (its first `FrameEnter` `q` and `cold_grow` label
`kc`). -/
theorem ShapeAcc.frameAt {nfuncs : Usize} {x : RFx} {arch : Arch}
    (a : ShapeAcc .LinuxX86_64 nfuncs x) :
    ∃ qf kc : U32,
      mach_verify.cert.first_frame_enter (alloc.vec.Vec.deref x.mf.ops) = ok qf ∧
      mach_verify.cert.grow_label x = ok kc ∧
      ∀ q, q < x.mf.ops.val.length → ∀ op, x.mf.ops.val[q]? = some op →
        (x.frame.val = 0 → NoFrameOp op) ∧
        (x.frame.val ≠ 0 → ∀ sym n, op = .CallRt sym n → depthB (absFx x arch) qf.val kc.val q = true) := by
  have h := a.frames
  unfold BeamcCore.CertCheck.mach_verify.cert.call_frames_ok at h
  dsimp only at h
  obtain ⟨qf, hqf, h⟩ := bind_ok_iff.mp h
  obtain ⟨kc, hkc, h⟩ := bind_ok_iff.mp h
  rw [StructSlice.grow_label_eq] at hkc
  refine ⟨qf, kc, StructSlice.first_frame_enter_ok hqf, hkc, ?_⟩
  unfold BeamcCore.CertCheck.mach_verify.cert.call_frames_ok_loop at h
  refine scan ?_ ?_ h
  · intro q ok1 q' ok' hs
    dsimp only at hs
    unfold BeamcCore.CertCheck.mach_verify.cert.call_frames_ok_loop.body at hs
    rw [StructSlice.depth_eq] at hs
    dsimp only at hs
    rcases ite_eq_iff.mp hs with ⟨_, hs⟩ | ⟨_, hs⟩
    swap
    · cases Result.ok_injective hs
    obtain ⟨here, hh, hs⟩ := bind_ok_iff.mp hs
    obtain ⟨ok2, ho, hs⟩ := bind_ok_iff.mp hs
    obtain ⟨k1, hk1, hs⟩ := bind_ok_iff.mp hs
    cases Result.ok_injective hs
    refine ⟨add_one_ok hk1, fun ht => ?_⟩
    obtain ⟨rfl, h1⟩ := gate ho ht
    refine ⟨h1, fun op hop => ?_⟩
    rcases ite_eq_iff.mp hh with ⟨h0, hh⟩ | ⟨h0, hh⟩
    · obtain ⟨mo, hmo, hh⟩ := bind_ok_iff.mp hh
      obtain ⟨hq, hv⟩ := vec_index_ok hmo
      rw [List.getElem?_eq_getElem hq, ← hv] at hop
      cases Option.some.inj hop
      obtain ⟨b, hb, hh⟩ := bind_ok_iff.mp hh
      have hbf : b = false := by cases b <;> simp_all
      subst hbf
      exact ⟨fun _ => needs_frame_ok hb, fun hne => absurd (by rw [h0]; rfl) hne⟩
    · obtain ⟨mo, hmo, hh⟩ := bind_ok_iff.mp hh
      obtain ⟨hq, hv⟩ := vec_index_ok hmo
      rw [List.getElem?_eq_getElem hq, ← hv] at hop
      cases Option.some.inj hop
      refine ⟨fun e => absurd (UScalar.eq_of_val_eq (by rw [e]; rfl)) h0, fun _ sym n he => ?_⟩
      subst he
      obtain ⟨b, hb, hh⟩ := bind_ok_iff.mp hh
      obtain rfl : true = b := Result.ok_injective hb
      rw [if_pos rfl] at hh
      exact (depth_ok (x := x) (arch := arch) hh).symm
  · intro q ok1 r hd
    dsimp only at hd
    unfold BeamcCore.CertCheck.mach_verify.cert.call_frames_ok_loop.body at hd
    dsimp only at hd
    rcases ite_eq_iff.mp hd with ⟨_, hd⟩ | ⟨hge, hd⟩
    · exfalso
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      cases Result.ok_injective hd
    · cases Result.ok_injective hd
      exact ⟨rfl, by simpa [alloc.vec.Vec.len] using hge⟩

/-! ## 112 -/

/-- 112: a store off SP has the frame up (the table of 61) and lies in the frame. -/
theorem ShapeAcc.spStore {target : Target} {nfuncs : Usize} {x : RFx} {arch : Arch}
    (a : ShapeAcc target nfuncs x) :
    ∃ qf kc : U32,
      mach_verify.cert.first_frame_enter (alloc.vec.Vec.deref x.mf.ops) = ok qf ∧
      mach_verify.cert.grow_label x = ok kc ∧
      ∀ q, q < x.mf.ops.val.length → ∀ r b off, x.mf.ops.val[q]? = some (.Store r b off) → b = x.a.sp →
        depthB (absFx x arch) qf.val kc.val q = true ∧ 0 ≤ off.val ∧ off.val + 8 ≤ (x.frame.val : Int) := by
  have h := a.spStores
  unfold BeamcCore.CertCheck.mach_verify.cert.sp_stores_ok at h
  dsimp only at h
  obtain ⟨qf, hqf, h⟩ := bind_ok_iff.mp h
  obtain ⟨kc, hkc, h⟩ := bind_ok_iff.mp h
  rw [StructSlice.grow_label_eq] at hkc
  refine ⟨qf, kc, StructSlice.first_frame_enter_ok hqf, hkc, ?_⟩
  unfold BeamcCore.CertCheck.mach_verify.cert.sp_stores_ok_loop at h
  refine scan ?_ ?_ h
  · intro q ok1 q' ok' hs
    dsimp only at hs
    unfold BeamcCore.CertCheck.mach_verify.cert.sp_stores_ok_loop.body at hs
    rw [StructSlice.depth_eq] at hs
    dsimp only at hs
    rcases ite_eq_iff.mp hs with ⟨_, hs⟩ | ⟨_, hs⟩
    swap
    · cases Result.ok_injective hs
    obtain ⟨mo, hmo, hs⟩ := bind_ok_iff.mp hs
    obtain ⟨hq, hv⟩ := vec_index_ok hmo
    obtain ⟨o, ho, hs⟩ := bind_ok_iff.mp hs
    obtain ⟨ok2, ho2, hs⟩ := bind_ok_iff.mp hs
    obtain ⟨k1, hk1, hs⟩ := bind_ok_iff.mp hs
    cases Result.ok_injective hs
    refine ⟨add_one_ok hk1, fun ht => ?_⟩
    subst ht
    cases o with
    | none =>
      refine ⟨Result.ok_injective ho2, fun r b off hop hb => ?_⟩
      exfalso
      rw [List.getElem?_eq_getElem hq, ← hv] at hop
      cases Option.some.inj hop
      unfold BeamcCore.CertCheck.mach_verify.cert.sp_store_off at ho
      dsimp only at ho
      rw [if_pos hb] at ho
      cases Result.ok_injective ho
    | some off0 =>
      dsimp only at ho2
      obtain ⟨d, hd, ho2⟩ := bind_ok_iff.mp ho2
      cases d
      · simp at ho2
      rw [if_pos rfl] at ho2
      rcases ite_eq_iff.mp ho2 with ⟨_, ho2⟩ | ⟨hnn, ho2⟩
      · simp at ho2
      simp only [lift, bind_ok] at ho2
      obtain ⟨i12, hi12, ho2⟩ := bind_ok_iff.mp ho2
      rcases ite_eq_iff.mp ho2 with ⟨_, ho2⟩ | ⟨hle, ho2⟩
      · simp at ho2
      refine ⟨Result.ok_injective ho2, fun r b off hop hb => ?_⟩
      rw [List.getElem?_eq_getElem hq, ← hv] at hop
      cases Option.some.inj hop
      unfold BeamcCore.CertCheck.mach_verify.cert.sp_store_off at ho
      dsimp only at ho
      rw [if_pos hb] at ho
      cases Result.ok_injective ho
      have hnn' : 0 ≤ off0.val := by
        have : ¬ off0.val < (0#i32 : I32).val := hnn
        simpa using this
      have hcv : (IScalar.hcast .U64 off0 : U64).val = off0.val.toNat := by
        rw [IScalar.hcast_val_eq, UScalarTy.U64_numBits_eq]
        have hb := off0.hmax
        simp only [IScalarTy.I32_numBits_eq] at hb
        rw [Int.emod_eq_of_lt hnn' (by omega)]
      have h12 := (uadd_val hi12).1
      rw [hcv] at h12
      have hle' : i12.val ≤ x.frame.val := by
        have : ¬ x.frame.val < i12.val := hle
        omega
      have h8 : ((8#u64 : U64)).val = 8 := rfl
      refine ⟨(depth_ok (x := x) (arch := arch) hd).symm, hnn', ?_⟩
      omega
  · intro q ok1 r hd
    dsimp only at hd
    unfold BeamcCore.CertCheck.mach_verify.cert.sp_stores_ok_loop.body at hd
    dsimp only at hd
    rcases ite_eq_iff.mp hd with ⟨_, hd⟩ | ⟨hge, hd⟩
    · exfalso
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      cases Result.ok_injective hd
    · cases Result.ok_injective hd
      exact ⟨rfl, by simpa [alloc.vec.Vec.len] using hge⟩

end BeamcProofs.CertCheck.ShapeOps
