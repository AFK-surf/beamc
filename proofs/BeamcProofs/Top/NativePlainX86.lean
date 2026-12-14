import BeamcProofs.Top.NativeMovesEncX86
import BeamcProofs.Sim.MachToIsa.VerifyNoRelocX86
import BeamcProofs.Sim.MachToIsa.X86FirstHop

/-!
# The plain body of a local op on x86-64 (LV, for K2's `nativeMachEv_x86`'s `plain` input)

A local op (one with a `MachStep`) other than a `Label` or `LeaSym` occupies `[encAddr k,
encAddr (k + 1))` (`MOVES-ENC`: a nonempty range, so `localEnd = encAddr (k + 1)`). The plain body
(K2's `X86PlainBody`) asks of it: it lies in `.text`, and at each of its pcs no reduction site, no
external branch that ends inside it and no relocated instruction that ends inside it. All three
reloc-side facts follow from one byte fact, **no relocation window holds a byte of the op**:

* an op without fields (every local op but `PrimDesc`, `Jmp`, `Jcc`): its expectation has no field
  (`expect_x86_local`: its `OP` rule is `emit_op`, which records no fixup for it), so clause 5
  (`layout_code_noreloc`) covers every byte;
* `PrimDesc`'s immediate and a branch's displacement are fields: the named premise `fieldNoReloc`
  (LV, discharged at the nativeMachEv_x86 assembly from Front B's #1454, which covers these fields as code).

The reduction-site part (`costs`) is the named premise `costsIn` (L1's E7 site rows with V1b's
disjoint function ranges).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Top.PlainX86

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Sim
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.VerifyX86 (uadd_val from_residual_err)
open BeamcProofs.Sim.MachEv
open BeamcProofs.Top.MovesEncX86

/-- The ops whose `emit_op` records nothing in the emitter state (no fixup, no label, no
safepoint). -/
def PlainOp : mach.MachOp → Prop
  | .MovRR _ _ | .MovRI _ _ | .Load _ _ _ | .Store _ _ _ | .Lea _ _ _ | .AluRR _ _ _
  | .AluRI _ _ _ | .MulOvf _ _ | .Shift _ _ _ | .CmpRR _ _ | .CmpRI _ _ | .SetCC _ _
  | .DivRem _ | .LoadIdx _ _ _ _ | .Bswap _ _ | .RorRI _ _ | .FloatBin _ _ _ _
  | .FloatSqrt _ _ | .FloatNeg _ _ | .IntToFloat _ _ | .FloatToInt _ _ | .FloatCmp _ _ => True
  | _ => False

set_option maxHeartbeats 1600000 in
theorem emit_op_st {e e' : encode.x86_64.X86Emitter} {st st' : encode.x86_64.OpsState}
    {ops : Slice mach.MachOp} {i : Std.Usize} {pb : Std.U32} {n : Std.Usize} {op : mach.MachOp}
    (hop : ops.val[i.val]? = some op) (hp : PlainOp op)
    (h : encode.x86_64.emit_op e st ops i pb = ok (n, e', st')) : st' = st := by
  unfold encode.x86_64.emit_op at h
  rw [slice_index_ok' ops i op hop, bind_ok] at h
  cases op <;> (try exact hp.elim) <;> (try dsimp only at h) <;>
    (repeat' (first | (bpeel h) | (split at h))) <;>
    (have hh := Result.ok_injective h
     simp only [Prod.mk.injEq] at hh
     exact hh.2.2.symm)

set_option maxHeartbeats 3000000 in
/-- **`expect_x86` on an `OP` step over a plain op** (no stack shift): no field. -/
theorem expect_x86_local {prog : mach.PhysMachProgram} {f : mach.PhysMachFunction}
    {s : encode.verify.Step} {sites sites' : encode.native.cold_copies.Sites}
    {relocs relocs' : alloc.vec.Vec encode.Relocation} {ex : encode.verify.Expect}
    {op : mach.MachOp}
    (hk : s.kind = encode.verify.STEP_OP) (hc : s.count = 1#u32)
    (hop : f.ops.val[s.first.val]? = some op) (hp : PlainOp op) (hnl : ∀ l, op ≠ .Label l)
    (h : encode.verify.expect_x86 prog f s sites relocs false = ok (.Ok ex, sites', relocs')) :
    ex.fields.val = [] := by
  have hmax := usize_max_ge
  have hcnt : UScalar.cast .Usize s.count = 1#usize := UScalar.eq_of_val_eq (by rw [hc]; simp)
  have hop' : (alloc.vec.Vec.deref f.ops).val[(UScalar.cast .Usize s.first).val]? = some op := by
    simpa [alloc.vec.Vec.deref] using hop
  unfold encode.verify.expect_x86 at h
  obtain ⟨first, hfirst, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨count, hcount, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective (hfirst : ok (UScalar.cast .Usize s.first) = ok first)
  cases Result.ok_injective (hcount : ok (UScalar.cast .Usize s.count) = ok count)
  rw [hcnt] at h
  rw [if_neg (by intro h0; have := congrArg UScalar.val h0; simp at this)] at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have vi := uadd_val hi
  have hlen : s.first.val < f.ops.val.length := (List.getElem?_eq_some_iff.mp hop).1
  dsimp only at h
  rw [if_neg (show ¬ (i > alloc.vec.Vec.len f.ops) from by
    intro hc; have : (alloc.vec.Vec.len f.ops).val < i.val := hc; simp at this vi; omega)] at h
  obtain ⟨e0, he0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨e1, he1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨base, hbase, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [VerifyLocalX86.label_only_nonLabel (by simpa [alloc.vec.Vec.deref] using hop) hnl] at hb
  cases Result.ok_injective hb
  rw [if_neg (by simp)] at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨scr1, hscr1, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective (hscr1 : ok (alloc.vec.Vec.new encode.Relocation) = ok scr1)
  -- the rule is `emit_op`, which leaves the state alone
  obtain ⟨⟨r, em, sites1, scr2⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  unfold encode.verify.x86_rule at hr
  rw [if_pos hk] at hr
  unfold encode.verify.x86_rule_op at hr
  simp only [lift, bind_ok, Bool.false_eq_true, ite_false] at hr
  obtain ⟨⟨u, xe, os⟩, he, hr⟩ := (bind_eq_ok _ _ _).mp hr
  have hos := emit_op_st hop' hp he
  have hr' := Result.ok_injective hr
  simp only [Prod.mk.injEq] at hr'
  obtain ⟨rfl, rfl, -, rfl⟩ := hr'
  subst hos
  branch_ok u
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  vsplit'
  vsplit'
  obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
  vsplit'
  -- no field
  obtain ⟨fl1, hfl1, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [VerifyX86.expect_loop1_nil _ _ (by rfl)] at hfl1
  cases Result.ok_injective hfl1
  obtain ⟨⟨fl2, ok1⟩, hfl2, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [VerifyX86.expect_loop2_nil _ _ _ (by rfl)] at hfl2
  have e2 := Result.ok_injective hfl2
  simp only [Prod.mk.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  simp only [↓reduceIte] at h
  obtain ⟨fl3, hfl3, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [VerifyX86.expect_loop3_nil _ _ (by rfl)] at hfl3
  cases Result.ok_injective hfl3
  obtain ⟨fl4, hfl4, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [VerifyX86.expect_loop4_nil _ _ (by rfl)] at hfl4
  cases Result.ok_injective hfl4
  obtain ⟨ok2, hok2, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [VerifyX86.expect_loop5_nil _ rfl] at hok2
  cases Result.ok_injective hok2
  rw [if_pos rfl] at h
  obtain ⟨fl5, hfl5, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [VerifyX86.expect_loop6_nil _ rfl] at hfl5
  cases Result.ok_injective hfl5
  obtain ⟨fl6, hfl6, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [VerifyX86.expect_loop7_nil _ _ (by rfl)] at hfl6
  cases Result.ok_injective hfl6
  -- the rest only reads the bytes and the safepoints
  try dsimp only at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨r1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases r1 with v | e
  rotate_left
  · branch_err e
  branch_ok v
  repeat' (first | (bpeel h) | (split at h))
  all_goals first
    | verr_fast
    | (have e3 := Result.ok_injective h
       simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e3
       obtain ⟨rfl, -, -⟩ := e3
       rfl)
    | (have e3 := Result.ok_injective h; simp at e3; done)

/-- No relocation window holds a byte of `[lo, hi)`: the body's relocation facts. -/
theorem body_of_bytes {code : List Std.U8} {relocs : List Reloc} {lo hi : Nat}
    (hb : ∀ p, lo ≤ p → p < hi → VerifyLocalX86.NoRelocAt relocs p) :
    ∀ p, lo ≤ p → p < hi →
      (p + 5 ≤ hi → ¬ X86ExternAt code relocs p) ∧ X86NoRelocBelow code relocs p hi := by
  intro p hlo hhi
  refine ⟨fun h5 ext => ?_, fun bs i _ _ hend r hr => ?_⟩
  · obtain ⟨⟨S, r, hr, hoff, -, hk, -⟩, -, -⟩ := ext
    have := hb (p + 1) (by omega) (by omega) r hr
    apply this
    refine ⟨by omega, ?_⟩
    simp [VerifyLocalX86.relocWidth, hk, relocWidth] <;> omega
  · by_contra hc
    simp only [not_or, not_le] at hc
    have hw : 0 < relocWidth r.kind := by cases r.kind <;> simp [relocWidth]
    have q := max p r.offset.val
    by_cases hq : p ≤ r.offset.val
    · exact hb r.offset.val (by omega) (by omega) r hr ⟨le_rfl, by simp [VerifyLocalX86.relocWidth]; omega⟩
    · exact hb p hlo hhi r hr ⟨by omega, by simp [VerifyLocalX86.relocWidth]; omega⟩

/-- **The plain body of a local op** (x86-64, narrow build, layout level). -/
theorem plain_of_layout {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets} {costs : Nat → Option Nat}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : VerifyLocalX86.NarrowWit prog wit)
    (hk : ∀ (i : Nat) (v : alloc.vec.Vec encode.verify.Step) (j : Nat) (st : encode.verify.Step),
      wit.steps.val[i]? = some v → v.val[j]? = some st →
      st.kind = encode.verify.STEP_OP ∨ st.kind = encode.verify.STEP_PRIM ∨
        st.kind = encode.verify.STEP_RT ∨ st.kind = encode.verify.STEP_GROW_CALL)
    (hrt : ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step) (j : Nat)
      (st : encode.verify.Step) y sp, prog.functions.val[i]? = some f → wit.steps.val[i]? = some v →
      v.val[j]? = some st → f.ops.val[st.first.val]? = some (.CallRt y sp) →
      st.kind = encode.verify.STEP_RT)
    (hgr : ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step) (j : Nat)
      (st : encode.verify.Step) fr, prog.functions.val[i]? = some f → wit.steps.val[i]? = some v →
      v.val[j]? = some st → f.ops.val[st.first.val]? = some (.GrowStack fr) →
      st.kind = encode.verify.STEP_GROW_CALL)
    (hmask : ∀ (i : Nat) (f : mach.PhysMachFunction), prog.functions.val[i]? = some f →
      f.saved_csr_mask.val < 8)
    (hfr : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (fr : Std.U32),
      prog.functions.val[i]? = some f →
      (f.ops.val[k]? = some (.FrameEnter fr) ∨ f.ops.val[k]? = some (.FrameExit fr)) →
      fr.val < 2 ^ 31)
    -- LV at the nativeMachEv_x86 assembly (Front B #1454): no relocation on `PrimDesc`'s immediate or a local branch's displacement
    (fieldNoReloc : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (op : mach.MachOp),
      prog.functions.val[i]? = some f → f.ops.val[k]? = some op →
      ((∃ d l, op = .PrimDesc d l) ∨ (∃ l, op = .Jmp l) ∨ (∃ c l, op = .Jcc c l)) →
      ∀ p, encAddr out addrs i k ≤ p → p < encAddr out addrs i (k + 1) →
        VerifyLocalX86.NoRelocAt out.relocs.val p)
    -- L1 (E7) with V1b (#1438): no reduction site inside a local op
    (costsIn : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (op : mach.MachOp),
      prog.functions.val[i]? = some f → f.ops.val[k]? = some op → PlainOp op ∨
        (∃ d l, op = .PrimDesc d l) ∨ (∃ l, op = .Jmp l) ∨ (∃ c l, op = .Jcc c l) →
      costs (encAddr out addrs i k) = none →
      ∀ p, encAddr out addrs i k ≤ p → p < encAddr out addrs i (k + 1) → costs p = none) :
    ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (op : mach.MachOp),
      prog.functions.val[i]? = some f → f.ops.val[k]? = some op →
      (PlainOp op ∨ (∃ d l, op = .PrimDesc d l) ∨ (∃ l, op = .Jmp l) ∨ (∃ c l, op = .Jcc c l)) →
      costs (encAddr out addrs i k) = none →
      localEnd (encAddr out addrs i) k ≤ out.text.val.length ∧
      ∀ p, encAddr out addrs i k ≤ p → p < localEnd (encAddr out addrs i) k →
        costs p = none ∧ (p + 5 ≤ localEnd (encAddr out addrs i) k → ¬ X86ExternAt out.text.val out.relocs.val p) ∧
        X86NoRelocBelow out.text.val out.relocs.val p (localEnd (encAddr out addrs i) k) := by
  have M := movesEnc_of_layout ht h hw hk hrt hgr hmask hfr
  obtain ⟨pre, Ws, Cs, H⟩ := VerifyLocalX86.layout_ops ht h hw
  have htext := VerifyLocalX86.layout_text_len h
  have hC5 := VerifyLocalX86.layout_code_noreloc ht h hw
  have hnk : ∀ (i : Nat) (v : alloc.vec.Vec encode.verify.Step) (j : Nat) (st : encode.verify.Step),
      wit.steps.val[i]? = some v → v.val[j]? = some st → VerifyLocalX86.NarrowKind st := by
    intro i v j st hv hst
    unfold VerifyLocalX86.NarrowKind
    rcases hk i v j st hv hst with e | e | e | e <;> rw [e]
    · left; simp [encode.verify.STEP_OP]
    · right; left; simp [encode.verify.STEP_PRIM]
    · right; right; left; simp [encode.verify.STEP_RT]
    · right; right; right; simp [encode.verify.STEP_GROW_CALL]
  have hKop := VerifyLocalX86.layout_kind_op ht h hw hnk
  intro i f k op hf hop hcls hc0
  have hnl : ∀ l, op ≠ .Label l := by
    intro l he; subst he
    rcases hcls with hp | ⟨_, _, he⟩ | ⟨_, he⟩ | ⟨_, _, he⟩ <;> first | exact hp | cases he
  have hnfr : ∀ fr, op = .FrameEnter fr ∨ op = .FrameExit fr → fr.val ≠ 0 := by
    intro fr he
    rcases he with rfl | rfl <;>
      rcases hcls with hp | ⟨_, _, he⟩ | ⟨_, he⟩ | ⟨_, _, he⟩ <;> first | exact hp.elim | cases he
  have hmv := M i f k op hf hop hnl hnfr
  have hi : i < prog.functions.val.length := (List.getElem?_eq_some_iff.mp hf).1
  obtain ⟨fi, rfl⟩ := VerifyLocalX86.fn_usize hi
  obtain ⟨-, henc, hops⟩ := H fi f hf
  have hk' : k < f.ops.val.length := (List.getElem?_eq_some_iff.mp hop).1
  obtain ⟨v, st, pf, e, len, hv, hst, hfirst, hc, -, hprep, hej, hl, hcb, hbr⟩ := hops k op hop
  have hA : ∀ j, j ≤ f.ops.val.length → encAddr out addrs fi.val j = (Cs fi.val j).cur.val :=
    fun j hj => henc j hj
  have hAk1 : encAddr out addrs fi.val (k + 1) = encAddr out addrs fi.val k + len.val := by
    rw [hA (k + 1) (by omega), hA k (by omega), hl]
  have hpos : encAddr out addrs fi.val k < encAddr out addrs fi.val (k + 1) := by
    have : len.val ≠ 0 := by intro h0; apply hmv; rw [hAk1, h0]; rfl
    omega
  have hEnd : localEnd (encAddr out addrs fi.val) k = encAddr out addrs fi.val (k + 1) := by
    unfold localEnd; omega
  rw [hEnd]
  have hop' : f.ops.val[st.first.val]? = some op := by rw [hfirst]; exact hop
  -- the op's bytes carry no relocation
  have hbytes : ∀ p, encAddr out addrs fi.val k ≤ p → p < encAddr out addrs fi.val (k + 1) →
      VerifyLocalX86.NoRelocAt out.relocs.val p := by
    rcases hcls with hp | hfield
    · cases e with
      | none =>
        obtain ⟨w0, w1, hbl⟩ := hbr rfl
        obtain ⟨f', op', hf', hop'', hrd⟩ := VerifyBranchLayoutX86.x86_branch_len_read hbl
        rw [hf, Option.some.injEq] at hf'
        subst hf'
        rw [hop', Option.some.injEq] at hop''
        subst hop''
        obtain ⟨cc, l, -, -, -, -, -, hcl, -⟩ := hrd
        cases op <;> first | exact hp.elim | simp [VerifyBranchX86.condLabel] at hcl
      | some x =>
        obtain ⟨w0, w1, hcb'⟩ := hcb x rfl
        have hn := (check_bytes_len htext hcb').1
        have hprep' := hprep
        rw [ht] at hprep'
        obtain ⟨o, s0, r0, s0', r0', ho, hstep⟩ := VerifyLocalX86.prep_step hf hprep' hv hst
        rw [hej, Option.some.injEq] at ho
        subst ho
        obtain ⟨sites1, hex⟩ := prepare_some (hw.out_none _ v k st hv hst) hstep
        have hnr : VerifyLocalX86.NotRuleOp op := by
          refine ⟨fun d l he => ?_, fun y sp he => ?_, fun fr he => ?_⟩ <;> subst he <;> exact hp.elim
        have hkop := hKop _ f v k st op hf hv hst hop' hnl hnr
        have hfl := expect_x86_local hkop (VerifyLocalX86.NarrowWit.count_one hw _ v k st hv hst)
          hop' hp hnl hex
        intro p hlo hhi
        have hq := hC5 fi pf k x hprep hej (by have h2 := (check_bytes_len htext hcb').2; omega)
          (p - encAddr out addrs fi.val k) (by rw [hAk1] at hhi; omega) (by rw [hfl]; simp)
        have hq' : VerifyLocalX86.NoRelocAt out.relocs.val
            (encAddr out addrs fi.val k + (p - encAddr out addrs fi.val k)) := hq
        rwa [show encAddr out addrs fi.val k + (p - encAddr out addrs fi.val k) = p by omega] at hq'
    · exact fieldNoReloc _ f k op hf hop hfield
  refine ⟨?_, fun p hlo hhi => ⟨costsIn _ f k op hf hop hcls hc0 p hlo hhi,
    body_of_bytes hbytes p hlo hhi⟩⟩
  -- the op ends inside `.text`
  rw [hAk1]
  cases e with
  | none =>
    obtain ⟨w0, w1, hbl⟩ := hbr rfl
    obtain ⟨f', op', -, -, cc, l, opc, dbs, disp, field, width, -, hat, -, hlen, -⟩ :=
      VerifyBranchLayoutX86.x86_branch_len_read hbl
    have := (EncInX86.bytesAt_get hat).1
    rw [hA k (by omega)]
    omega
  | some x =>
    obtain ⟨w0, w1, hcb'⟩ := hcb x rfl
    have hn := check_bytes_len htext hcb'
    rw [hA k (by omega)]
    omega

end BeamcProofs.Top.PlainX86
