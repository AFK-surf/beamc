import BeamcProofs.RouteB.Checker.EventAt
import BeamcProofs.RouteB.Checker.NtOfCallProp
import BeamcProofs.Top.CutProg

/-!
# The call checks of an accepted program (CALL-PROP-CHECK, P4)

`CallChecks.stackOk_run` asks three things of the whole program: the set `NT` of functions that raise nothing is closed
(`nt`), a call of a compiled function has its check or goes to a function of `NT` (`site`), and every `CallInd` has its
check (`ind`: `ind_checked`; the `CallInd` is a resolver's). `callNt_of` has them of `CutProg.wprog` of an accepted
`check_program_cut`, with no premise but `exists_data`'s:

* `NT` is the bits `cut_calls` computed (`CutCallProp.CallProp`);
* a check is one the producer folds (`RetSiteOf.CheckAt`), at the op after the call (`CkOf`), what
  `RetSiteOf.retSite_of` reads;
* a `CallInd` is three ops after a resolver call (reason 105, `ProgStruct.callInd`), whose check goes to a propagation
  block since `cut_calls` accepted that call too.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.CutCallNt

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk (SegCalls)
open BeamcProofs.CertCheck.StructProg (ProgStruct ProgIn)
open BeamcProofs.RouteB.Checker.CallChecks (NtSet OfResolver)
open BeamcProofs.RouteB.Checker.CheckFollows
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.NtOfCallProp
open BeamcProofs.RouteB.Checker.RetSiteOf (CheckAt)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim
open BeamcProofs.Top
open BeamcProofs.Top.CutCallProp
open BeamcProofs.Top.CutCalls
open BeamcProofs.Top.CutCtxOf
open BeamcProofs.Top.CutProg

variable {World : Type} {low : BeamcCore.Mach.lower_rt.LowProgram} {mach' : BeamcCore.Mach.mach.PhysMachProgram}
  {certs : Slice BeamcCore.Opt.certfmt.Cert} {k : Usize} {sigs : Slice (U32 × U32)} {E : CutEnv World}
  {p : BeamcCore.Opt.ssa.SsaProgram} {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
  {D : Nat → CutFnData} {W : Nat → SegCalls} {rd : RunData} {nt : Slice Bool} {cret : U8}

/-- **Op `a` of `g` starts a check the producer folds**: it follows a call at `q`. -/
def CkOf (W : Nat → SegCalls) (g a : Nat) : Prop :=
  ∃ (q : Usize) (l : U32), a = q.val + 1 ∧ CheckAt (W g).p0 (W g).mf q l

/-- `regs_of` keeps the return register. -/
theorem regsOf_cret {ri : beamc_core.mach.RegInfo} {r : mach_verify.segprod.Regs}
    (h : mach_verify.segprod.regs_of ri = ok r) : r.cret = ri.cret := by
  unfold mach_verify.segprod.regs_of at h
  obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v3, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective h
  rfl

/-- The whole program's code is the selected one's. -/
theorem codeOf (L : LinkedX86 E mach') : CodeOf (wprog E p t mach'.functions.val.length D W rd) mach' := by
  intro g pc op hop
  change E.prog.opAt g pc = some op at hop
  unfold MachEv.Prog.opAt at hop
  rw [L.funcs, List.getElem?_map] at hop
  cases hm : mach'.functions.val[g]? with
  | none =>
    rw [hm] at hop
    simp at hop
  | some mf =>
    rw [hm] at hop
    exact ⟨mf, rfl, by simpa using hop⟩

/-- `call_bif_direct`'s reserved id is its thunk. -/
theorem thunk_bifDirect {f : U32} (h : mach_verify.segprod.THUNK_CALL_BIF_DIRECT = ok f) :
    f.val = 2 ^ 32 - 5 ∧ reservedThunk f.val = some .bifDirect := by
  unfold mach_verify.segprod.THUNK_CALL_BIF_DIRECT at h
  have hv := BeamcProofs.RouteB.E2.u32_max_sub h
  have h4 : (4#u32 : U32).val = 4 := rfl
  have e : f.val = 2 ^ 32 - 5 := by omega
  refine ⟨e, ?_⟩
  rw [e]
  rfl

/-- **An accepted check after a call is one the producer folds.**
`up`: a call the frame is up at; `exc`: `v` is the call's exception. -/
theorem checkAt_of (st : ProgStruct low mach') (A : ProgData low mach' certs sigs E p t D W)
    (C : CallProp low .LinuxX86_64 mach' nt cret) {g : Nat} {lf : BeamcCore.Mach.lower_rt.LowFunction}
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {labels : alloc.vec.Vec Usize} {q : Usize} {v : U64}
    (hlf : low.functions.val[g]? = some lf) (hmf : mach'.functions.val[g]? = some mf)
    (hl : mach_verify.segprod.label_table (alloc.vec.Vec.deref mf.ops) (UScalar.cast .Usize mf.num_labels) = ok labels)
    (exc : ∀ p' : mach_verify.segprod.Prod, (∀ r n, mf.ops.val[q.val]? = some (.CallInd r n) → p'.last_callind = q) →
      mach_verify.segprod.call_exc_value p' mf q v = ok true)
    (h : mach_verify.segprod.check_follows (alloc.vec.Vec.deref mf.ops) (alloc.vec.Vec.deref labels)
      (alloc.vec.Vec.len lf.ssa.blocks) cret mf.frame_size v q = ok true) :
    (W g).mf = mf ∧ ∃ l, CheckAt (W g).p0 (W g).mf q l := by
  have hg := (List.getElem?_eq_some_iff.mp hmf).1
  have X := A.calls g hg
  have em : (W g).mf = mf := (A.mf g hg).trans (Option.some.inj ((A.acc g hg).mf.symm.trans hmf))
  have el : (D g).lf = lf := Option.some.inj ((A.acc g hg).lf.symm.trans hlf)
  subst em
  subst el
  have hc : (W g).p0.ri.cret = cret := by
    obtain ⟨ri, h1, h2⟩ := X.ri
    obtain ⟨ri', h1', h3⟩ := C.reg
    have e : ri = ri' := Result.ok_injective (h1.symm.trans h1')
    rw [regsOf_cret h2, e, h3]
  obtain ⟨x, a⟩ := st.acc_some hmf
  rw [← hc] at h
  exact ⟨rfl, checkAt_of_scan a hl X.scan X.frame exc h fun l c h1 h2 => X.high l c h1 h2⟩

/-- **A packed resolver's call has the producer's check.** -/
theorem resolver_checked (h : certcheck_mach.path_check.check_program_cut low .LinuxX86_64 mach' certs =
      ok (k, opt_verify.VALID)) (A : ProgData low mach' certs sigs E p t D W)
    (C : CallProp low .LinuxX86_64 mach' nt cret) {g : Nat} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (hmf : mach'.functions.val[g]? = some mf) {j : Nat} {f n : U32} (hop : mf.ops.val[j]? = some (.CallFunc f n))
    (hf : f.val = 2 ^ 32 - 4) :
    mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f ∧ (W g).mf = mf ∧
      ∃ (q : Usize) (l : U32), q.val = j ∧ CheckAt (W g).p0 (W g).mf q l := by
  obtain ⟨lt, -, -⟩ := CutHeader.cut_header_of_cut h rfl
  obtain ⟨lf, mf', labels, arg1, arg2, hlf, hmf', hlab, hall⟩ := C.checked g (List.getElem?_eq_some_iff.mp hmf).1
  obtain rfl : mf = mf' := Option.some.inj (hmf.symm.trans hmf')
  obtain ⟨q, rfl, hq⟩ := hall j (List.getElem?_eq_some_iff.mp hop).1
  rcases callFunc_inv hq hop with h1 | h1 | ⟨v, hv, h1⟩ | h1
  · have h2 := (List.getElem?_eq_some_iff.mp h1).1
    rw [C.ntLen] at h2
    omega
  · obtain ⟨⟨f', n', ho', hb⟩, -⟩ := returnedAsIs_inv h1
    rw [deref_val, hop] at ho'
    cases ho'
    have := (thunk_bifDirect hb).1
    omega
  · obtain ⟨em, l, hck⟩ := checkAt_of (progStruct_of_cut h) A C hlf hmf hlab (fun _ _ => excValue_call hop hv) h1
    refine ⟨?_, em, q, l, rfl, hck⟩
    unfold mach_verify.segprod.exc_value at hv
    dsimp only at hv
    obtain ⟨i, hi, -⟩ := (bind_eq_ok _ _ _).mp hv
    have e := BeamcProofs.RouteB.Checker.EventAt.packed_val hi
    rw [hi]
    exact congrArg ok (UScalar.eq_of_val_eq (by omega))
  · obtain ⟨⟨f', n', ho', hb⟩, -⟩ := ownChecked_inv h1
    rw [deref_val, hop] at ho'
    cases ho'
    rcases hb with hb | hlt
    · have := (thunk_bifDirect hb).1
      omega
    · omega

/-- **A `CallInd` has the producer's check**, against the non-value. -/
theorem ind_checked (h : certcheck_mach.path_check.check_program_cut low .LinuxX86_64 mach' certs =
      ok (k, opt_verify.VALID)) (A : ProgData low mach' certs sigs E p t D W)
    (C : CallProp low .LinuxX86_64 mach' nt cret) {g : Nat} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (hmf : mach'.functions.val[g]? = some mf) {j : Nat} {r : U8} {n : U32}
    (hop : mf.ops.val[j]? = some (.CallInd r n)) :
    (W g).mf = mf ∧ ∃ (q : Usize) (l : U32), q.val = j ∧ CheckAt (W g).p0 (W g).mf q l := by
  obtain ⟨lf, mf', labels, _, _, hlf, hmf', hlab, hall⟩ := C.checked g (List.getElem?_eq_some_iff.mp hmf).1
  obtain rfl : mf = mf' := Option.some.inj (hmf.symm.trans hmf')
  obtain ⟨q, rfl, hq⟩ := hall j (List.getElem?_eq_some_iff.mp hop).1
  obtain ⟨v, hv, h1⟩ := indirect_inv hq hop (.inl ⟨r, n, rfl⟩)
  obtain ⟨em, l, hck⟩ := checkAt_of (progStruct_of_cut h) A C hlf hmf hlab
    (fun _ last => excValue_ind hop hv (last r n hop)) h1
  exact ⟨em, q, l, rfl, hck⟩

/-- **A dynamic apply's resolver has the producer's check**, where a `CallInd` follows (`up`). -/
theorem applyMfa_checked (h : certcheck_mach.path_check.check_program_cut low .LinuxX86_64 mach' certs =
      ok (k, opt_verify.VALID)) (A : ProgData low mach' certs sigs E p t D W)
    (C : CallProp low .LinuxX86_64 mach' nt cret) {g : Nat} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (hmf : mach'.functions.val[g]? = some mf) {j : Nat} {op : beamc_core.mach.MachOp} (hop : mf.ops.val[j]? = some op)
    (hres : (∃ n, op = .CallRt .ApplyMfa n) ∨ ∃ n, op = .CallRt .ApplyFun n)
    (up : ∃ (j : Nat) (op : beamc_core.mach.MachOp), mf.ops.val[j]? = some op ∧ FrameScan.UpOp op) :
    (W g).mf = mf ∧ ∃ (q : Usize) (l : U32), q.val = j ∧ CheckAt (W g).p0 (W g).mf q l := by
  obtain ⟨lf, mf', labels, _, _, hlf, hmf', hlab, hall⟩ := C.checked g (List.getElem?_eq_some_iff.mp hmf).1
  obtain rfl : mf = mf' := Option.some.inj (hmf.symm.trans hmf')
  obtain ⟨q, rfl, hq⟩ := hall j (List.getElem?_eq_some_iff.mp hop).1
  obtain ⟨v, hv, h1⟩ := indirect_inv hq hop (.inr hres)
  obtain rfl : (0#u64 : U64) = v := by
    unfold mach_verify.segprod.exc_value at hv
    rcases hres with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact Option.some.inj (Result.ok_injective hv)
  obtain ⟨em, l, hck⟩ := checkAt_of (progStruct_of_cut h) A C hlf hmf hlab
    (fun _ _ => ResolverOp.exc_resolver hop (.inr hres)) h1
  exact ⟨em, q, l, rfl, hck⟩

/-- **`CallChecks.stackOk_run`'s premises `nt` and `site`, and `OfResolver` at every `CallInd`**, of the whole program
of an accepted `check_program_cut`. -/
theorem callNt_of (h : certcheck_mach.path_check.check_program_cut low .LinuxX86_64 mach' certs =
      ok (k, opt_verify.VALID)) (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W) :
    ∃ NT : Nat → Prop, NtSet (wprog E p t mach'.functions.val.length D W rd) NT ∧
      (∀ g pc f sf, (wprog E p t mach'.functions.val.length D W rd).prog.opAt g pc = some (.CallFunc f sf) →
        (wprog E p t mach'.functions.val.length D W rd).tbl.thunkOf f.val = none →
        CkOf W g (pc + 1) ∨ NT f.val ∨
          ∃ mf labels q, mach'.functions.val[g]? = some mf ∧
            mach_verify.segprod.label_table (alloc.vec.Vec.deref mf.ops) (UScalar.cast .Usize mf.num_labels) = ok labels ∧
            q.val = pc ∧
            ∃ cret, mach_verify.segprod.own_checked (alloc.vec.Vec.deref mf.ops) (alloc.vec.Vec.deref labels) cret q =
              ok true) ∧
      ∀ g pc r sf, (wprog E p t mach'.functions.val.length D W rd).prog.opAt g pc = some (.CallInd r sf) →
        OfResolver (wprog E p t mach'.functions.val.length D W rd) g pc := by
  obtain ⟨nt, cret, C⟩ := callProp_of_cut h
  have st := progStruct_of_cut h
  obtain ⟨lt, -, -⟩ := CutHeader.cut_header_of_cut h rfl
  obtain ⟨unpack, exportOf, htbl⟩ := L.tbl
  have thunk : ∀ f, (wprog E p t mach'.functions.val.length D W rd).tbl.thunkOf f = reservedThunk f := by
    intro f
    show E.tbl.thunkOf f = _
    rw [htbl]
    rfl
  refine ⟨NtIn nt, ntSet_of C (codeOf L) fun f hf => ?_, ?_, fun g pc r sf hop => ?_⟩
  · rw [thunk]
    exact reserved_none (by omega)
  · intro g pc f sf hop ht
    rcases site_of (Ck := CkOf W) C (codeOf L) (fun f hf => by
        rw [thunk, (thunk_bifDirect hf).2]
        exact Option.some_ne_none _)
      (fun g lf mf labels q f n v hlf hmf hl ho hv hc => by
        obtain ⟨-, l, hck⟩ := checkAt_of st A C hlf hmf hl (fun _ _ => excValue_call ho hv) hc
        exact ⟨q, l, rfl, hck⟩)
      g pc f sf hop ht with h1 | h1 | ⟨mf, labels, q, hmf, hl, hq, ho⟩
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr ⟨mf, labels, q, hmf, hl, hq, cret, ho⟩)
  · obtain ⟨mf, hmf, ho⟩ := codeOf L g pc _ hop
    obtain ⟨hr, j, rfl, R⟩ := st.callInd (progIn_of L) g mf.ops.val pc r sf (ops_of L hmf) ho
    obtain ⟨op, o0, hres, em, q, l, rfl, hb, o2, -⟩ : ∃ op, mf.ops.val[j]? = some op ∧
        BeamcProofs.RouteB.E2.ResOp op ∧ (W g).mf = mf ∧
        ∃ (q : Usize) (l : U32), q.val = j ∧ CheckAt (W g).p0 (W g).mf q l := by
      rcases R.call with ⟨f, n, o0, hf⟩ | ⟨n, o0⟩ | ⟨n, o0⟩
      · obtain ⟨hth, K⟩ := resolver_checked h A C hmf o0 hf
        exact ⟨_, o0, .inl ⟨f, n, hth, rfl⟩, K⟩
      · exact ⟨_, o0, .inr (.inl ⟨n, rfl⟩),
          applyMfa_checked h A C hmf o0 (.inl ⟨n, rfl⟩) ⟨_, _, ho, .inr ⟨r, sf, rfl⟩⟩⟩
      · exact ⟨_, o0, .inr (.inr ⟨n, rfl⟩),
          applyMfa_checked h A C hmf o0 (.inr ⟨n, rfl⟩) ⟨_, _, ho, .inr ⟨r, sf, rfl⟩⟩⟩
    have hc : (W g).p0.ri.cret = 0#u8 := UScalar.eq_of_val_eq ((A.cret g).trans rfl)
    refine ⟨q, op, rfl, hres, ?_, ?_⟩
    · show E.prog.opAt g q.val = _
      simp [MachEv.Prog.opAt, ops_of L hmf, o0]
    · obtain ⟨_, q_ind, l_ind, hq_ind, hck_ind⟩ := ind_checked h A C hmf ho
      obtain ⟨_, _, o_cmp_ind, -⟩ := hck_ind.cmp
      have o5_ind := hck_ind.jcc
      have h6_ok : q.val + 6 ≤ Usize.max := by
        have hlt5 := (List.getElem?_eq_some_iff.mp o5_ind).1
        have hmax := (W g).mf.ops.property
        omega
      have hrets_ok : ∃ r0, (W g).p0.ri.rets.val[0]? = some r0 := by
        obtain ⟨ri, hri, hregs⟩ := (A.calls g (List.getElem?_eq_some_iff.mp hmf).1).ri
        have hri_eq : ri = beamc_core.mach.X86_REGS := by
          unfold BeamcCore.CertCheck.mach.reg_info at hri
          exact (Result.ok_injective hri).symm
        subst hri_eq
        unfold mach_verify.segprod.regs_of at hregs
        obtain ⟨v, -, hregs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hregs
        obtain ⟨v1, -, hregs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hregs
        obtain ⟨v2, -, hregs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hregs
        obtain ⟨v3, h3, hregs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hregs
        have hrets : (W g).p0.ri.rets = v3 :=
          (congrArg mach_verify.segprod.Regs.rets (Result.ok_injective hregs)).symm
        obtain ⟨w, read, shape⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
          (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 beamc_core.mach.X86_REGS.rets (fun _ _ => rfl))
        cases Result.ok_injective (read.symm.trans h3)
        refine ⟨0#u8, ?_⟩
        rw [hrets, show v3.val = beamc_core.mach.X86_REGS.rets.val from congrArg Slice.val shape.symm]
        unfold beamc_core.mach.X86_REGS beamc_core.mach.X86_RETS
        rfl
      have hno_lbl : ∀ l', (W g).mf.ops.val[q.val + 4]? ≠ some (.Label l') := by
        intro l' hl'
        rw [show q.val + 4 = q_ind.val + 1 by omega] at hl'
        rw [o_cmp_ind] at hl'
        cases hl'
      refine resolver_call_of (n := sf) (l := l) hb ?_ o2 ?_ h6_ok hrets_ok hno_lbl
        ⟨op, by show (W g).mf.ops.val[q.val]? = some op; rw [em]; exact o0⟩
      · change (W g).mf.ops.val[q.val + 1]? = some (.CmpRI (W g).p0.ri.cret 0#i32)
        rw [hc, em]
        exact R.cmp
      · change (W g).mf.ops.val[q.val + 3]? = some (.CallInd (W g).p0.ri.cret sf)
        rw [hc, em, ← hr]
        exact ho

end BeamcProofs.Top.CutCallNt
