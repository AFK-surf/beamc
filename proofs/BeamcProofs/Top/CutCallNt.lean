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

/-- **A `CallInd` has the producer's check**, against the non-value, or is checked by a `try/catch` handler trampoline. -/
theorem ind_checked (h : certcheck_mach.path_check.check_program_cut low .LinuxX86_64 mach' certs =
      ok (k, opt_verify.VALID)) (A : ProgData low mach' certs sigs E p t D W)
    (C : CallProp low .LinuxX86_64 mach' nt cret) {g : Nat} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (hmf : mach'.functions.val[g]? = some mf) {j : Nat} {r : U8} {n : U32}
    (hop : mf.ops.val[j]? = some (.CallInd r n)) :
    (W g).mf = mf ∧
      ((∃ (q : Usize) (l : U32), q.val = j ∧ CheckAt (W g).p0 (W g).mf q l) ∨
       ∃ (lf : BeamcCore.Mach.lower_rt.LowFunction) (labels : alloc.vec.Vec Usize) (q : Usize),
         low.functions.val[g]? = some lf ∧
         mach_verify.segprod.label_table (alloc.vec.Vec.deref mf.ops) (UScalar.cast .Usize mf.num_labels) = ok labels ∧
         q.val = j ∧
         mach_verify.segprod.handler_checked (alloc.vec.Vec.deref mf.ops) (alloc.vec.Vec.deref labels)
           (alloc.vec.Vec.len lf.ssa.blocks) cret q = ok true) := by
  obtain ⟨lf, mf', labels, _, _, hlf, hmf', hlab, hall⟩ := C.checked g (List.getElem?_eq_some_iff.mp hmf).1
  obtain rfl : mf = mf' := Option.some.inj (hmf.symm.trans hmf')
  obtain ⟨q, rfl, hq⟩ := hall j (List.getElem?_eq_some_iff.mp hop).1
  rcases indirect_inv hq hop (.inl ⟨r, n, rfl⟩) with ⟨v, hv, h1⟩ | hh
  · obtain ⟨em, l, hck⟩ := checkAt_of (progStruct_of_cut h) A C hlf hmf hlab
      (fun _ last => excValue_ind hop hv (last r n hop)) h1
    exact ⟨em, .inl ⟨q, l, rfl, hck⟩⟩
  · have hg := (List.getElem?_eq_some_iff.mp hmf).1
    have em : (W g).mf = mf := (A.mf g hg).trans (Option.some.inj ((A.acc g hg).mf.symm.trans hmf))
    exact ⟨em, .inr ⟨lf, labels, q, hlf, hlab, rfl, hh⟩⟩

/-- **A dynamic apply's resolver has the producer's check**, where a `CallInd` follows (`up`), or is checked by a
`try/catch` handler trampoline. -/
theorem applyMfa_checked (h : certcheck_mach.path_check.check_program_cut low .LinuxX86_64 mach' certs =
      ok (k, opt_verify.VALID)) (A : ProgData low mach' certs sigs E p t D W)
    (C : CallProp low .LinuxX86_64 mach' nt cret) {g : Nat} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (hmf : mach'.functions.val[g]? = some mf) {j : Nat} {op : beamc_core.mach.MachOp} (hop : mf.ops.val[j]? = some op)
    (hres : (∃ n, op = .CallRt .ApplyMfa n) ∨ ∃ n, op = .CallRt .ApplyFun n)
    (up : ∃ (j : Nat) (op : beamc_core.mach.MachOp), mf.ops.val[j]? = some op ∧ FrameScan.UpOp op) :
    (W g).mf = mf ∧
      ((∃ (q : Usize) (l : U32), q.val = j ∧ CheckAt (W g).p0 (W g).mf q l) ∨
       ∃ (lf : BeamcCore.Mach.lower_rt.LowFunction) (labels : alloc.vec.Vec Usize) (q : Usize),
         low.functions.val[g]? = some lf ∧
         mach_verify.segprod.label_table (alloc.vec.Vec.deref mf.ops) (UScalar.cast .Usize mf.num_labels) = ok labels ∧
         q.val = j ∧
         mach_verify.segprod.handler_checked (alloc.vec.Vec.deref mf.ops) (alloc.vec.Vec.deref labels)
           (alloc.vec.Vec.len lf.ssa.blocks) cret q = ok true) := by
  obtain ⟨lf, mf', labels, _, _, hlf, hmf', hlab, hall⟩ := C.checked g (List.getElem?_eq_some_iff.mp hmf).1
  obtain rfl : mf = mf' := Option.some.inj (hmf.symm.trans hmf')
  obtain ⟨q, rfl, hq⟩ := hall j (List.getElem?_eq_some_iff.mp hop).1
  rcases indirect_inv hq hop (.inr hres) with ⟨v, hv, h1⟩ | hh
  · obtain rfl : (0#u64 : U64) = v := by
      unfold mach_verify.segprod.exc_value at hv
      rcases hres with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact Option.some.inj (Result.ok_injective hv)
    obtain ⟨em, l, hck⟩ := checkAt_of (progStruct_of_cut h) A C hlf hmf hlab
      (fun _ _ => ResolverOp.exc_resolver hop (.inr hres)) h1
    exact ⟨em, .inl ⟨q, l, rfl, hck⟩⟩
  · have hg := (List.getElem?_eq_some_iff.mp hmf).1
    have em : (W g).mf = mf := (A.mf g hg).trans (Option.some.inj ((A.acc g hg).mf.symm.trans hmf))
    exact ⟨em, .inr ⟨lf, labels, q, hlf, hlab, rfl, hh⟩⟩

/-- If `handler_tramp_at` accepts `pos`, then `ops[pos + 4]` is a `Label`. -/
theorem handler_tramp_at_label {ops : Slice beamc_core.mach.MachOp} {labels : Slice Usize}
    {nb : Usize} {cret : U8} {pos : Usize}
    (htr : mach_verify.segprod.handler_tramp_at ops labels nb cret pos = ok true) :
    ∃ l_chk, ops.val[pos.val + 4]? = some (.Label l_chk) := by
  unfold mach_verify.segprod.handler_tramp_at at htr
  dsimp only at htr
  obtain ⟨i, -, htr⟩ := (bind_eq_ok _ _ _).mp htr
  by_cases hge : i ≥ Slice.len ops
  · rw [if_pos hge] at htr; cases Result.ok_injective htr
  rw [if_neg hge] at htr
  obtain ⟨_, -, htr⟩ := (bind_eq_ok _ _ _).mp htr
  obtain ⟨b0, -, htr⟩ := (bind_eq_ok _ _ _).mp htr
  cases b0 with
  | false => rw [if_neg Bool.false_ne_true] at htr; cases Result.ok_injective htr
  | true =>
    rw [if_pos rfl] at htr
    obtain ⟨_, -, htr⟩ := (bind_eq_ok _ _ _).mp htr
    obtain ⟨_, -, htr⟩ := (bind_eq_ok _ _ _).mp htr
    obtain ⟨b1, -, htr⟩ := (bind_eq_ok _ _ _).mp htr
    cases b1 with
    | false => rw [if_neg Bool.false_ne_true] at htr; cases Result.ok_injective htr
    | true =>
      rw [if_pos rfl] at htr
      obtain ⟨_, -, htr⟩ := (bind_eq_ok _ _ _).mp htr
      obtain ⟨_, -, htr⟩ := (bind_eq_ok _ _ _).mp htr
      obtain ⟨b2, -, htr⟩ := (bind_eq_ok _ _ _).mp htr
      cases b2 with
      | false => rw [if_neg Bool.false_ne_true] at htr; cases Result.ok_injective htr
      | true =>
        rw [if_pos rfl] at htr
        obtain ⟨_, -, htr⟩ := (bind_eq_ok _ _ _).mp htr
        obtain ⟨_, -, htr⟩ := (bind_eq_ok _ _ _).mp htr
        obtain ⟨b3, -, htr⟩ := (bind_eq_ok _ _ _).mp htr
        cases b3 with
        | false => rw [if_neg Bool.false_ne_true] at htr; cases Result.ok_injective htr
        | true =>
          rw [if_pos rfl] at htr
          obtain ⟨_, -, htr⟩ := (bind_eq_ok _ _ _).mp htr
          obtain ⟨_, -, htr⟩ := (bind_eq_ok _ _ _).mp htr
          obtain ⟨l_rerr, -, htr⟩ := (bind_eq_ok _ _ _).mp htr
          obtain ⟨i6, hi6, htr⟩ := (bind_eq_ok _ _ _).mp htr
          obtain ⟨mo5, hmo5, htr⟩ := (bind_eq_ok _ _ _).mp htr
          obtain ⟨l_chk, hl_chk, htr⟩ := (bind_eq_ok _ _ _).mp htr
          obtain ⟨_, -, htr⟩ := (bind_eq_ok _ _ _).mp htr
          obtain ⟨_, -, htr⟩ := (bind_eq_ok _ _ _).mp htr
          by_cases h1 : l_rerr = opt_verify.seg.NONE
          · rw [if_pos h1] at htr; cases Result.ok_injective htr
          rw [if_neg h1] at htr
          by_cases h2 : l_chk = opt_verify.seg.NONE
          · rw [if_pos h2] at htr; cases Result.ok_injective htr
          have hi6v : i6.val = pos.val + 4 := by
            have := UScalar.add_equiv pos 4#usize; simp [hi6] at this; omega
          have hget := BeamcProofs.CertCheck.RegRoles.sget hmo5
          rw [hi6v] at hget
          cases mo5 with
          | Label l' => exact ⟨l', hget⟩
          | _ =>
            unfold mach_verify.segprod.label_of at hl_chk
            exact absurd (Result.ok_injective hl_chk).symm h2

/-- If `handler_checked` accepts an `ApplyMfa` at `q`, then `ops[q + 4]` is a `Label`. -/
theorem handler_checked_applyMfa_label {ops : Slice beamc_core.mach.MachOp} {labels : Slice Usize}
    {nb : Usize} {cret : U8} {q : Usize} {n : U32}
    (hop : ops.val[q.val]? = some (.CallRt .ApplyMfa n))
    (hh : mach_verify.segprod.handler_checked ops labels nb cret q = ok true) :
    ∃ l_chk, ops.val[q.val + 4]? = some (.Label l_chk) := by
  unfold mach_verify.segprod.handler_checked at hh
  obtain ⟨b, hb, hh⟩ := (bind_eq_ok _ _ _).mp hh
  cases b with
  | true => exact handler_tramp_at_label hb
  | false =>
    rw [if_neg Bool.false_ne_true] at hh
    by_cases h3 : q ≥ 3#usize
    · rw [if_pos h3] at hh
      obtain ⟨mo, hmo, hh⟩ := (bind_eq_ok _ _ _).mp hh
      obtain ⟨b1, hb1, hh⟩ := (bind_eq_ok _ _ _).mp hh
      have := BeamcProofs.CertCheck.RegRoles.sget hmo
      rw [hop] at this; cases Option.some.inj this
      unfold mach_verify.segprod.is_call_ind_of at hb1
      cases Result.ok_injective hb1
      rw [if_neg Bool.false_ne_true] at hh
      cases Result.ok_injective hh
    · rw [if_neg h3] at hh; cases Result.ok_injective hh

/-- If `handler_checked` accepts a `CallInd` at `q`, then `ops[q + 1]` is a `Label`. -/
theorem handler_checked_next_label {ops : Slice beamc_core.mach.MachOp} {labels : Slice Usize}
    {nb : Usize} {cret : U8} {q : Usize} {r : U8} {n : U32}
    (hop : ops.val[q.val]? = some (.CallInd r n))
    (hh : mach_verify.segprod.handler_checked ops labels nb cret q = ok true) :
    ∃ l_chk, ops.val[q.val + 1]? = some (.Label l_chk) := by
  unfold mach_verify.segprod.handler_checked at hh
  obtain ⟨b, hb, hh⟩ := (bind_eq_ok _ _ _).mp hh
  have hbf : b = false := by
    cases b with
    | false => rfl
    | true =>
      unfold mach_verify.segprod.handler_tramp_at at hb
      dsimp only at hb
      obtain ⟨i, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      by_cases hge : i ≥ Slice.len ops
      · rw [if_pos hge] at hb; cases Result.ok_injective hb
      rw [if_neg hge] at hb
      obtain ⟨mo, hmo, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨b0, hb0, hb⟩ := (bind_eq_ok _ _ _).mp hb
      cases b0 with
      | false => rw [if_neg Bool.false_ne_true] at hb; cases Result.ok_injective hb
      | true =>
        have := BeamcProofs.CertCheck.RegRoles.sget hmo
        rw [hop] at this; cases Option.some.inj this
        unfold mach_verify.segprod.is_apply_mfa at hb0
        cases Result.ok_injective hb0
  subst hbf
  rw [if_neg Bool.false_ne_true] at hh
  by_cases h3 : q ≥ 3#usize
  · rw [if_pos h3] at hh
    obtain ⟨_, -, hh⟩ := (bind_eq_ok _ _ _).mp hh
    obtain ⟨b1, -, hh⟩ := (bind_eq_ok _ _ _).mp hh
    cases b1 with
    | false => rw [if_neg Bool.false_ne_true] at hh; cases Result.ok_injective hh
    | true =>
      rw [if_pos rfl] at hh
      obtain ⟨pos, hpos, htr⟩ := (bind_eq_ok _ _ _).mp hh
      have hposv : pos.val + 3 = q.val := by
        have := UScalar.sub_equiv q 3#usize; simp [hpos] at this; omega
      obtain ⟨l_chk, hlbl⟩ := handler_tramp_at_label htr
      exact ⟨l_chk, by rwa [show q.val + 1 = pos.val + 4 by omega]⟩
  · rw [if_neg h3] at hh; cases Result.ok_injective hh

/-- **`CallChecks.stackOk_run`'s premises `nt` and `site`, and `OfResolver` at every non-handler `CallInd`**, of the whole program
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
        (∃ (q : Usize), q.val = pc ∧
          ∃ (lf : BeamcCore.Mach.lower_rt.LowFunction) (labels : alloc.vec.Vec Usize),
            low.functions.val[g]? = some lf ∧
            ∃ (mf : BeamcCore.Mach.mach.PhysMachFunction), mach'.functions.val[g]? = some mf ∧
              mach_verify.segprod.label_table (alloc.vec.Vec.deref mf.ops) (UScalar.cast .Usize mf.num_labels) = ok labels ∧
              mach_verify.segprod.handler_checked (alloc.vec.Vec.deref mf.ops) (alloc.vec.Vec.deref labels)
                (alloc.vec.Vec.len lf.ssa.blocks) 0#u8 q = ok true) ∨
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
    have hcret0 : cret = 0#u8 := by
      obtain ⟨ri, h1, h2⟩ := C.reg
      obtain ⟨ri', h1', -⟩ := (A.calls g (List.getElem?_eq_some_iff.mp hmf).1).ri
      have e : ri = ri' := Result.ok_injective (h1.symm.trans h1')
      rw [← h2, e]
      have hri0 := (A.calls g (List.getElem?_eq_some_iff.mp hmf).1).ri
      obtain ⟨ri'', h1'', h2''⟩ := hri0
      have e' : ri' = ri'' := Result.ok_injective (h1'.symm.trans h1'')
      rw [e', ← regsOf_cret h2'']
      exact UScalar.eq_of_val_eq ((A.cret g).trans rfl)
    obtain hch := ind_checked h A C hmf ho
    rcases hch.2 with ⟨qK, lK, hqK, K_ind⟩ | ⟨lf, labels, q3, hlf, hlab, hq3, hh⟩
    · obtain ⟨op, o0, hres, em, q, l, rfl, hb, o2, -⟩ : ∃ op, mf.ops.val[j]? = some op ∧
          BeamcProofs.RouteB.E2.ResOp op ∧ (W g).mf = mf ∧
          ∃ (q : Usize) (l : U32), q.val = j ∧ CheckAt (W g).p0 (W g).mf q l := by
        rcases R.call with ⟨f, n, o0, hf⟩ | ⟨n, o0⟩ | ⟨n, o0⟩
        · obtain ⟨hth, K⟩ := resolver_checked h A C hmf o0 hf
          exact ⟨_, o0, .inl ⟨f, n, hth, rfl⟩, K⟩
        · rcases (applyMfa_checked h A C hmf o0 (.inl ⟨n, rfl⟩) ⟨_, _, ho, .inr ⟨r, sf, rfl⟩⟩) with ⟨em', K' | ⟨lf', labels', q', hlf', hlab', hq', hh'⟩⟩
          · exact ⟨_, o0, .inr (.inl ⟨n, rfl⟩), em', K'⟩
          · exfalso
            obtain ⟨l_chk, hlbl⟩ := handler_checked_applyMfa_label (by rw [deref_val, hq']; exact o0) hh'
            obtain ⟨imm, _, hcmp, -⟩ := K_ind.cmp
            rw [hch.1, hqK, show j + 3 + 1 = q'.val + 4 by omega] at hcmp
            rw [deref_val] at hlbl
            rw [hlbl] at hcmp; cases hcmp
        · rcases (applyMfa_checked h A C hmf o0 (.inr ⟨n, rfl⟩) ⟨_, _, ho, .inr ⟨r, sf, rfl⟩⟩) with ⟨em', K' | ⟨lf', labels', q', hlf', hlab', hq', hh'⟩⟩
          · exact ⟨_, o0, .inr (.inr ⟨n, rfl⟩), em', K'⟩
          · exfalso
            unfold mach_verify.segprod.handler_checked at hh'
            obtain ⟨b, hb, hh'⟩ := (bind_eq_ok _ _ _).mp hh'
            have hbf : b = false := by
              cases b with
              | false => rfl
              | true =>
                unfold mach_verify.segprod.handler_tramp_at at hb
                dsimp only at hb
                obtain ⟨i, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
                by_cases hge : i ≥ Slice.len (alloc.vec.Vec.deref mf.ops)
                · rw [if_pos hge] at hb; cases Result.ok_injective hb
                rw [if_neg hge] at hb
                obtain ⟨mo, hmo, hb⟩ := (bind_eq_ok _ _ _).mp hb
                obtain ⟨b0, hb0, hb⟩ := (bind_eq_ok _ _ _).mp hb
                have := BeamcProofs.CertCheck.RegRoles.sget hmo
                rw [deref_val, hq', o0] at this; cases Option.some.inj this
                unfold mach_verify.segprod.is_apply_mfa at hb0
                cases Result.ok_injective hb0
                rw [if_neg Bool.false_ne_true] at hb; cases Result.ok_injective hb
            subst hbf
            rw [if_neg Bool.false_ne_true] at hh'
            by_cases h3 : q' ≥ 3#usize
            · rw [if_pos h3] at hh'
              obtain ⟨mo, hmo, hh'⟩ := (bind_eq_ok _ _ _).mp hh'
              obtain ⟨b1, hb1, hh'⟩ := (bind_eq_ok _ _ _).mp hh'
              have := BeamcProofs.CertCheck.RegRoles.sget hmo
              rw [deref_val, hq', o0] at this; cases Option.some.inj this
              unfold mach_verify.segprod.is_call_ind_of at hb1
              cases Result.ok_injective hb1
              rw [if_neg Bool.false_ne_true] at hh'; cases Result.ok_injective hh'
            · rw [if_neg h3] at hh'; cases Result.ok_injective hh'
      have hc : (W g).p0.ri.cret = 0#u8 := UScalar.eq_of_val_eq ((A.cret g).trans rfl)
      refine .inr ⟨q, op, rfl, hres, ?_, ?_⟩
      · show E.prog.opAt g q.val = _
        simp [MachEv.Prog.opAt, ops_of L hmf, o0]
      · refine resolver_call_of (n := sf) (l := l) hb ?_ o2 ?_
        · change (W g).mf.ops.val[q.val + 1]? = some (.CmpRI (W g).p0.ri.cret 0#i32)
          rw [hc, em]
          exact R.cmp
        · change (W g).mf.ops.val[q.val + 3]? = some (.CallInd (W g).p0.ri.cret sf)
          rw [hc, em, ← hr]
          exact ho
    · exact .inl ⟨q3, hq3, lf, labels, hlf, mf, hmf, hlab, by rwa [← hcret0]⟩

end BeamcProofs.Top.CutCallNt
