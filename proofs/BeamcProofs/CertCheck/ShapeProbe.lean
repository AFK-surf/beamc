import BeamcProofs.CertCheck.ShapeRuns
import BeamcProofs.CertCheck.ShapeFlags
import BeamcProofs.Sim.F0.CertBridgeProbe

/-!
# CUT-STRUCT-UNCHECKED: the stack check (reason 114, V1b)

`stack_checked` accepting: in a function that calls a compiled function (`PushesFrame`), every
`FrameEnter` follows the stack check `CheckAt`: `Lea s0, [SP + off]; Load s1, [ctx + 16]; CmpRR s0, s1;
Jcc Ult lg; Label lb`, with the growth `GrowStack; Jmp lb` the only way into `lb` by a jump
(`ShapeAcc.probe_at`; K2's `RunProbe.Shape`).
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

/-- An op that pushes the frame of a compiled function. -/
def PushesFrame : mach.MachOp → Prop
  | .CallFunc f _ => (BeamcProofs.Top.reservedThunk f.val) = none
  | .CallInd _ _ => True
  | _ => False

theorem pushes_frame_ok {op : mach.MachOp} {b : Bool}
    (h : BeamcCore.CertCheck.mach_verify.cert.pushes_frame op = ok b) (hp : PushesFrame op) :
    b = true := by
  cases op with
  | CallFunc f n =>
    unfold BeamcCore.CertCheck.mach_verify.cert.pushes_frame at h
    dsimp only at h
    obtain ⟨c, hc, h⟩ := bind_ok_iff.mp h
    have e := is_call_thunk_ok hc
    have hp' : BeamcProofs.Top.reservedThunk f.val = none := hp
    rw [hp'] at e
    have e' : c = false := by simpa using e
    subst e'
    simpa using (Result.ok_injective h).symm
  | CallInd _ _ => exact (Result.ok_injective h).symm
  | _ => exact hp.elim

/-- The stack check that ends right before op `q`, and the growth at `c`. -/
structure CheckAt (ops : List mach.MachOp) (sp ctx : U8) (frame q c : Nat) (s0 s1 : U8) (off offL : I32)
    (lg lb fr' : U32) : Prop where
  far : 5 ≤ q
  lea : ops[q - 5]? = some (.Lea s0 sp off)
  load : ops[q - 4]? = some (.Load s1 ctx offL)
  cmp : ops[q - 3]? = some (.CmpRR s0 s1)
  jcc : ops[q - 2]? = some (.Jcc .Ult lg)
  label : ops[q - 1]? = some (.Label lb)
  grow : ops[c]? = some (.GrowStack fr')
  back : ops[c + 1]? = some (.Jmp lb)
  /-- The only jump to `lb` is the growth's. -/
  sole : ∀ k, (ops[k]? = some (.Jmp lb) ∨ ∃ d, ops[k]? = some (.Jcc d lb)) → k = c + 1
  /-- The only jump to `lg` is the check's. (That `lg` is bound right before the growth, and that the op
  before it does not fall through, is checked too, but not stated here.) -/
  soleGrow : ∀ k, (ops[k]? = some (.Jmp lg) ∨ ∃ d, ops[k]? = some (.Jcc d lg)) → k = q - 2
  limit : offL.val = 16
  room : off.val ≤ -((frame : Int) + 8)
  grows : frame ≤ fr'.val
  apart : s0 ≠ s1

theorem cond_ult_true {c : beamc_core.mach.Cond}
    (h : BeamcCore.CertCheck.mach.Cond.Insts.CoreCmpPartialEqCond.eq c .Ult = ok true) : c = .Ult := by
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

theorem cmp_regs_ok {op : mach.MachOp} {x y : U8}
    (h : BeamcCore.CertCheck.mach_verify.cert.is_cmp_regs op x y = ok true) : op = .CmpRR x y := by
  cases op with
  | CmpRR a b =>
    unfold BeamcCore.CertCheck.mach_verify.cert.is_cmp_regs at h
    dsimp only at h
    rcases ite_eq_iff.mp h with ⟨ha, h'⟩ | ⟨_, h'⟩
    · have e : b = y := of_decide_eq_true (Result.ok_injective h')
      rw [ha, e]
    · simp at h'
  | _ => cases Result.ok_injective h

/-- `only_jump_at`: every jump to `l` is op `at_`. -/
theorem only_jump_ok {ops : alloc.vec.Vec mach.MachOp} {l : U32} {at_ : Usize}
    (h : BeamcCore.CertCheck.mach_verify.cert.only_jump_at (alloc.vec.Vec.deref ops) l at_ = ok true) :
    ∀ k, (ops.val[k]? = some (.Jmp l) ∨ ∃ d, ops.val[k]? = some (.Jcc d l)) → k = at_.val := by
  have hall := scan (n := ops.val.length)
    (Good := fun q => ∀ op, ops.val[q]? = some op →
      BeamcCore.CertCheck.mach_verify.cert.jump_label op = ok l → q = at_.val) ?_ ?_ h
  · intro k hk
    rcases hk with e | ⟨d, e⟩
    · exact hall k (List.getElem?_eq_some_iff.mp e).1 _ e rfl
    · exact hall k (List.getElem?_eq_some_iff.mp e).1 _ e rfl
  · intro q ok1 q' ok' hs
    replace hs : BeamcCore.CertCheck.mach_verify.cert.only_jump_at_loop.body (alloc.vec.Vec.deref ops) l
      at_ q ok1 = ok (cont (q', ok')) := hs
    unfold BeamcCore.CertCheck.mach_verify.cert.only_jump_at_loop.body at hs
    dsimp only at hs
    rcases ite_eq_iff.mp hs with ⟨_, hs⟩ | ⟨_, hs⟩
    swap
    · cases Result.ok_injective hs
    obtain ⟨mo, hmo, hs⟩ := bind_ok_iff.mp hs
    have hat := at_of_sidx (BeamcProofs.Ssa.sidx_ok _ _ _ hmo) rfl
    rw [BeamcProofs.Ssa.deref_val] at hat
    obtain ⟨j, hj, hs⟩ := bind_ok_iff.mp hs
    obtain ⟨ok2, ho, hs⟩ := bind_ok_iff.mp hs
    obtain ⟨k1, hk1, hs⟩ := bind_ok_iff.mp hs
    cases Result.ok_injective hs
    refine ⟨add_one_ok hk1, fun ht => ?_⟩
    subst ht
    rcases ite_eq_iff.mp ho with ⟨_, ho'⟩ | ⟨hne, ho'⟩
    · rcases ite_eq_iff.mp ho' with ⟨_, ho''⟩ | ⟨heq, ho''⟩
      · simp at ho''
      · refine ⟨Result.ok_injective ho'', fun _ _ _ => ?_⟩
        have e : q = at_ := UScalar.eq_of_val_eq (by simpa using heq)
        rw [e]
    · refine ⟨Result.ok_injective ho', fun op hop hl => absurd ?_ hne⟩
      rw [hat] at hop
      rw [← Option.some.inj hop, hj] at hl
      exact Result.ok_injective hl
  · intro q ok1 r hd
    replace hd : BeamcCore.CertCheck.mach_verify.cert.only_jump_at_loop.body (alloc.vec.Vec.deref ops) l
      at_ q ok1 = ok (done r) := hd
    unfold BeamcCore.CertCheck.mach_verify.cert.only_jump_at_loop.body at hd
    dsimp only at hd
    rcases ite_eq_iff.mp hd with ⟨_, hd⟩ | ⟨hge, hd⟩
    · exfalso
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      cases Result.ok_injective hd
    · cases Result.ok_injective hd
      have : ¬ q.val < (Slice.len (alloc.vec.Vec.deref ops)).val := hge
      rw [slice_len_eq, BeamcProofs.Ssa.deref_val] at this
      exact ⟨rfl, by omega⟩

theorem vat {v : alloc.vec.Vec mach.MachOp} {i : Usize} {n : Nat} {mo : mach.MachOp}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice mach.MachOp) v i = ok mo)
    (e : i.val = n) : v.val[n]? = some mo := at_of_sidx (vec_index_ok h) e

/-- The growth side (`grow_side_ok`): at `c`, `GrowStack; Jmp lb`. -/
theorem grow_side_ok_true {x : RFx} {lg lb : U32} {jcc : Usize}
    (h : BeamcCore.CertCheck.mach_verify.cert.grow_side_ok x lg lb jcc = ok true) :
    ∃ (c : Nat) (fr' : U32), x.mf.ops.val[c]? = some (.GrowStack fr') ∧
      x.mf.ops.val[c + 1]? = some (.Jmp lb) ∧ x.frame.val ≤ fr'.val ∧
      (∀ k, (x.mf.ops.val[k]? = some (.Jmp lb) ∨ ∃ d, x.mf.ops.val[k]? = some (.Jcc d lb)) → k = c + 1) ∧
      ∀ k, (x.mf.ops.val[k]? = some (.Jmp lg) ∨ ∃ d, x.mf.ops.val[k]? = some (.Jcc d lg)) → k = jcc.val := by
  unfold BeamcCore.CertCheck.mach_verify.cert.grow_side_ok at h
  obtain ⟨kc, _, h⟩ := bind_ok_iff.mp h
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
  · simp at h
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
  · simp at h
  obtain ⟨g, _, h⟩ := bind_ok_iff.mp h
  obtain ⟨i, hi, h⟩ := bind_ok_iff.mp h
  have hiv : i.val = g.val + 2 := by simpa using (uadd_val hi).1
  dsimp only at h
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
  · simp at h
  obtain ⟨i2, hi2, h⟩ := bind_ok_iff.mp h
  have hi2v := add_one_ok hi2
  obtain ⟨mo, hmo, h⟩ := bind_ok_iff.mp h
  obtain ⟨grows, hgr, h⟩ := bind_ok_iff.mp h
  obtain ⟨mo1, hmo1, h⟩ := bind_ok_iff.mp h
  obtain ⟨back, hbk, h⟩ := bind_ok_iff.mp h
  cases grows
  · simp at h
  rw [if_pos rfl] at h
  cases back
  · simp at h
  rw [if_pos rfl] at h
  obtain ⟨i3, _, h⟩ := bind_ok_iff.mp h
  obtain ⟨mo2, _, h⟩ := bind_ok_iff.mp h
  obtain ⟨b, _, h⟩ := bind_ok_iff.mp h
  cases b
  · simp at h
  rw [if_pos rfl] at h
  obtain ⟨b1, hb1, h⟩ := bind_ok_iff.mp h
  cases b1
  · simp at h
  rw [if_pos rfl] at h
  have a1 := vat hmo hi2v
  have a2 := vat hmo1 (show i.val = g.val + 1 + 1 by omega)
  have sole := only_jump_ok h
  obtain ⟨fr', rfl, hle⟩ : ∃ fr', mo = .GrowStack fr' ∧ x.frame.val ≤ fr'.val := by
    cases mo with
    | GrowStack fr' =>
      refine ⟨fr', rfl, ?_⟩
      simp only [lift, bind_ok] at hgr
      have hl : x.frame ≤ UScalar.cast .U64 fr' := by simpa using Result.ok_injective hgr
      have := (UScalar.le_equiv _ _).mp hl
      rwa [U32.cast_U64_val_eq] at this
    | _ => cases Result.ok_injective hgr
  obtain rfl : mo1 = .Jmp lb := by
    cases mo1 with
    | Jmp l =>
      have e : l = lb := of_decide_eq_true (Result.ok_injective hbk)
      rw [e]
    | _ => cases Result.ok_injective hbk
  refine ⟨g.val + 1, fr', a1, a2, hle, ?_, only_jump_ok hb1⟩
  intro k hk
  rw [sole k hk]; omega

/-- **`stack_check_at` accepting**: the check right before op `q`. -/
theorem stack_check_at_true {x : RFx} {q : Usize}
    (h : BeamcCore.CertCheck.mach_verify.cert.stack_check_at x q = ok true) :
    ∃ c s0 s1 off offL lg lb fr',
      CheckAt x.mf.ops.val x.a.sp x.a.ctx x.frame.val q.val c s0 s1 off offL lg lb fr' ∧
      mach_verify.cert.pinned x.a s0 = ok false ∧ mach_verify.cert.pinned x.a s1 = ok false := by
  unfold BeamcCore.CertCheck.mach_verify.cert.stack_check_at at h
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨h5, h⟩
  · simp at h
  have h5' : 5 ≤ q.val := by
    have : ¬ q.val < (5#usize : Usize).val := h5
    simpa using this
  obtain ⟨i, hi, h⟩ := bind_ok_iff.mp h
  have hiv : i.val + 5 = q.val := by simpa using usub_eq hi
  obtain ⟨mo, hmo, h⟩ := bind_ok_iff.mp h
  have a0 := vat hmo (show i.val = q.val - 5 by omega)
  cases mo <;> try (cases Result.ok_injective h; done)
  rename_i s0 base off
  dsimp only at h
  rcases ite_eq_iff.mp h with ⟨hbase, h⟩ | ⟨_, h⟩
  swap
  · simp at h
  obtain ⟨i1, hi1, h⟩ := bind_ok_iff.mp h
  have hi1v : i1.val + 4 = q.val := by simpa using usub_eq hi1
  obtain ⟨mo1, hmo1, h⟩ := bind_ok_iff.mp h
  have a1 := vat hmo1 (show i1.val = q.val - 4 by omega)
  cases mo1 <;> try (cases Result.ok_injective h; done)
  rename_i s1 base1 offL
  dsimp only at h
  rcases ite_eq_iff.mp h with ⟨hbase1, h⟩ | ⟨_, h⟩
  swap
  · simp at h
  rcases ite_eq_iff.mp h with ⟨hoffL, h⟩ | ⟨_, h⟩
  swap
  · simp at h
  obtain ⟨i2, hi2, h⟩ := bind_ok_iff.mp h
  have hi2v : i2.val + 2 = q.val := by simpa using usub_eq hi2
  obtain ⟨mo2, hmo2, h⟩ := bind_ok_iff.mp h
  have a2 := vat hmo2 (show i2.val = q.val - 2 by omega)
  cases mo2 <;> try (cases Result.ok_injective h; done)
  rename_i cond lg
  dsimp only at h
  obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
  cases b
  · simp at h
  rw [if_pos rfl] at h
  have hcond := cond_ult_true hb
  obtain ⟨i3, hi3, h⟩ := bind_ok_iff.mp h
  have hi3v : i3.val + 1 = q.val := by simpa using usub_eq hi3
  obtain ⟨mo3, hmo3, h⟩ := bind_ok_iff.mp h
  have a3 := vat hmo3 (show i3.val = q.val - 1 by omega)
  obtain ⟨lb, hlb, h⟩ := bind_ok_iff.mp h
  obtain ⟨i4, hi4, h⟩ := bind_ok_iff.mp h
  have hi4v : i4.val = off.val := by
    rw [lift_ok hi4]
    show (IScalar.cast .I64 off).bv.toInt = off.bv.toInt
    rw [IScalar.cast_bv_eq, BitVec.toInt_signExtend_of_le (by decide)]
  obtain ⟨nn, hnn, h⟩ := bind_ok_iff.mp h
  have hnnv := neg_ok hnn
  obtain ⟨i5, hi5, h⟩ := bind_ok_iff.mp h
  have hi5v : i5.val + 3 = q.val := by simpa using usub_eq hi5
  obtain ⟨mo4, hmo4, h⟩ := bind_ok_iff.mp h
  have a4 := vat hmo4 (show i5.val = q.val - 3 by omega)
  obtain ⟨b1, hb1, h⟩ := bind_ok_iff.mp h
  cases b1
  · simp at h
  rw [if_pos rfl] at h
  have hcmp := cmp_regs_ok hb1
  rcases ite_eq_iff.mp h with ⟨hlbn, h⟩ | ⟨_, h⟩
  swap
  · simp at h
  have hlab : mo3 = .Label lb := by
    rcases label_of_ok hlb with e | ⟨_, e⟩
    · exact e
    · rw [e] at hlbn; simp at hlbn
  rcases ite_eq_iff.mp h with ⟨hn, h⟩ | ⟨_, h⟩
  swap
  · simp at h
  have hn0 : 0 ≤ nn.val := by have := (IScalar.le_equiv _ _).mp hn; simpa using this
  obtain ⟨i6, hi6, h⟩ := bind_ok_iff.mp h
  have hi6v : i6.val = nn.val.toNat := by rw [lift_ok hi6]; exact hcast_nonneg hn0
  obtain ⟨i7, hi7, h⟩ := bind_ok_iff.mp h
  have hi7v : i7.val = x.frame.val + 8 := by simpa using (uadd_val hi7).1
  rcases ite_eq_iff.mp h with ⟨hroom, h⟩ | ⟨_, h⟩
  swap
  · simp at h
  have hroom' : i7.val ≤ i6.val := (UScalar.le_equiv _ _).mp hroom
  rcases ite_eq_iff.mp h with ⟨hd, h⟩ | ⟨_, h⟩
  swap
  · simp at h
  obtain ⟨b2, _, h⟩ := bind_ok_iff.mp h
  cases b2
  · simp at h
  rw [if_pos rfl] at h
  obtain ⟨b3, _, h⟩ := bind_ok_iff.mp h
  cases b3
  · simp at h
  rw [if_pos rfl] at h
  obtain ⟨b4, hb4, h⟩ := bind_ok_iff.mp h
  cases b4
  swap
  · simp at h
  rw [if_neg (by decide)] at h
  obtain ⟨b5, hb5, h⟩ := bind_ok_iff.mp h
  cases b5
  swap
  · simp at h
  rw [if_neg (by decide)] at h
  obtain ⟨c, fr', g1, g2, g3, g4, g5⟩ := grow_side_ok_true h
  rw [StructSlice.pinned_eq] at hb4 hb5
  refine ⟨c, s0, s1, off, offL, lg, lb, fr', ⟨h5', ?_, ?_, ?_, ?_, ?_, g1, g2, g4, ?_, ?_, ?_, g3, ?_⟩,
    hb4, hb5⟩
  · rw [a0, hbase]
  · rw [a1, hbase1]
  · rw [a4, hcmp]
  · rw [a2, hcond]
  · rw [a3, hlab]
  · intro k hk
    rw [g5 k hk]; omega
  · rw [hoffL]
    unfold BeamcCore.CertCheck.abi.CTX_OFF_STACK_LIMIT
    rfl
  · omega
  · intro e; rw [e] at hd; simp at hd

/-- **114**: a function that calls a compiled function has the check before every `FrameEnter`. -/
theorem ShapeAcc.probe_at {target : Target} {nfuncs : Usize} {x : RFx} (a : ShapeAcc target nfuncs x)
    {k : Nat} {op : mach.MachOp} (hk : x.mf.ops.val[k]? = some op) (hp : PushesFrame op)
    {q : Nat} {fr : U32} (hq : x.mf.ops.val[q]? = some (.FrameEnter fr)) :
    ∃ c s0 s1 off offL lg lb fr',
      CheckAt x.mf.ops.val x.a.sp x.a.ctx x.frame.val q c s0 s1 off offL lg lb fr' ∧
      mach_verify.cert.pinned x.a s0 = ok false ∧ mach_verify.cert.pinned x.a s1 = ok false := by
  have h := a.probe
  unfold BeamcCore.CertCheck.mach_verify.cert.stack_checked at h
  obtain ⟨⟨fr0, calls, checked⟩, hl, h⟩ := bind_ok_iff.mp h
  unfold BeamcCore.CertCheck.mach_verify.cert.stack_checked_loop at hl
  have key := BeamcProofs.Opt.Escape.loop_success _
    (fun s : Bool × Bool × Usize =>
      (∀ j o, j < s.2.2.val → x.mf.ops.val[j]? = some o → PushesFrame o → s.1 = true) ∧
      (s.2.1 = true → ∀ (j : Nat) (f : U32), j < s.2.2.val → x.mf.ops.val[j]? = some (.FrameEnter f) →
        ∃ i : Usize, i.val = j ∧ BeamcCore.CertCheck.mach_verify.cert.stack_check_at x i = ok true))
    (fun r => (∀ (j : Nat) (o : mach.MachOp), x.mf.ops.val[j]? = some o → PushesFrame o → r.2.1 = true) ∧
      (r.2.2 = true → ∀ (j : Nat) (f : U32), x.mf.ops.val[j]? = some (.FrameEnter f) →
        ∃ i : Usize, i.val = j ∧ BeamcCore.CertCheck.mach_verify.cert.stack_check_at x i = ok true))
    ?_ ?_ (false, true, 0#usize) (fr0, calls, checked)
    ⟨fun _ _ hj => absurd hj (by simp), fun _ _ _ hj => absurd hj (by simp)⟩ hl
  · obtain ⟨k1, k2⟩ := key
    have hc : calls = true := k1 k op hk hp
    subst hc
    have h' : (ok checked : Result Bool) = ok true := h
    have hch : checked = true := Result.ok_injective h'
    obtain ⟨i, rfl, hi⟩ := k2 hch q fr hq
    exact stack_check_at_true hi
  · rintro ⟨ca, ch, j⟩ ⟨ca', ch', j'⟩ ⟨I1, I2⟩ hs
    dsimp only at I1 I2 ⊢
    replace hs : BeamcCore.CertCheck.mach_verify.cert.stack_checked_loop.body x ca ch j =
      ok (cont (ca', ch', j')) := hs
    unfold BeamcCore.CertCheck.mach_verify.cert.stack_checked_loop.body at hs
    dsimp only at hs
    rcases ite_eq_iff.mp hs with ⟨_, hs⟩ | ⟨_, hs⟩
    swap
    · cases Result.ok_injective hs
    obtain ⟨mo, hmo, hs⟩ := bind_ok_iff.mp hs
    have hat := vat hmo rfl
    obtain ⟨b, hb, hs⟩ := bind_ok_iff.mp hs
    obtain ⟨c1, hc1, hs⟩ := bind_ok_iff.mp hs
    obtain ⟨b1, hb1, hs⟩ := bind_ok_iff.mp hs
    obtain ⟨c2, hc2, hs⟩ := bind_ok_iff.mp hs
    obtain ⟨j1, hj1, hs⟩ := bind_ok_iff.mp hs
    have hj1v := add_one_ok hj1
    obtain ⟨rfl, rfl, rfl⟩ : c1 = ca' ∧ c2 = ch' ∧ j1 = j' := by
      have := Result.ok_injective hs
      simpa using this
    rw [hj1v]
    constructor
    · intro i o hi ho hpo
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt | rfl
      · have hca := I1 i o lt ho hpo
        subst hca
        cases b <;> simpa using hc1.symm
      · rw [hat] at ho
        rw [← Option.some.inj ho] at hpo
        have hbt := pushes_frame_ok hb hpo
        subst hbt
        simpa using hc1.symm
    · intro ht i f hi hf
      subst ht
      have hch : ch = true ∧ (b1 = true →
          BeamcCore.CertCheck.mach_verify.cert.stack_check_at x j = ok true) := by
        cases b1
        · exact ⟨by simpa using hc2, fun e => by cases e⟩
        · rw [if_pos rfl] at hc2
          obtain ⟨b2, hb2, hc2⟩ := bind_ok_iff.mp hc2
          cases b2
          · simp at hc2
          · exact ⟨by simpa using hc2, fun _ => hb2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt | e
      · exact I2 hch.1 i f lt hf
      · subst e
        rw [hat] at hf
        have hm := Option.some.inj hf
        subst hm
        exact ⟨j, rfl, hch.2 (Result.ok_injective hb1).symm⟩
  · rintro ⟨ca, ch, j⟩ r ⟨I1, I2⟩ hd
    dsimp only at I1 I2
    replace hd : BeamcCore.CertCheck.mach_verify.cert.stack_checked_loop.body x ca ch j =
      ok (done r) := hd
    unfold BeamcCore.CertCheck.mach_verify.cert.stack_checked_loop.body at hd
    dsimp only at hd
    rcases ite_eq_iff.mp hd with ⟨_, hd⟩ | ⟨hge, hd⟩
    · exfalso
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      cases Result.ok_injective hd
    · cases Result.ok_injective hd
      have hle : x.mf.ops.val.length ≤ j.val := by simpa [alloc.vec.Vec.len] using hge
      refine ⟨fun i o ho hpo => I1 i o ?_ ho hpo, fun hc i f hf => I2 hc i f ?_ hf⟩
      · have := (List.getElem?_eq_some_iff.mp ho).1; omega
      · have := (List.getElem?_eq_some_iff.mp hf).1; omega

end BeamcProofs.CertCheck.ShapeOps
