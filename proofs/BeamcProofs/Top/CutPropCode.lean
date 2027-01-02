import BeamcProofs.RouteB.Checker.OwnCheck
import BeamcProofs.RouteB.Checker.PropCodeOf
import BeamcProofs.Top.CutCallNt

/-!
# The code after every raise and call of an accepted program (RAISE-PROP-CODE, CALL-PROP-CHECK, P4)

`PropCodeOf` for `CutProg.wprog` of an accepted `check_program_cut`, with no premise but `exists_data`'s:

* `raise_code`: after a `CallRt Raise` the producer has a call at (`RaiseClause.RaiseSite.prop`);
* `call_code`: after a call of a compiled function, a `PropSite`, or the callee raises nothing (`callers`);
  `ind_code`: after a `CallInd`, a `PropSite`;
* `bif_code`: after a direct builtin call whose exception the code does not check itself (`LocalCheck`)
  (`RtcallClause.BifSite.prop`);
* `resolver_code`: after a packed resolver's call (`RtcallClause.ResolverSite.prop`);
* `send_code`: after a `CallRt Send` (`RtOutSend.SendCode`).

Where a check follows, the `CheckAt` it is comes with it, for `RetSiteOf.retSite_of` and `not_stepAt_check`. Each code
is at most three ops longer than its function's.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.CutPropCode

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk (SegCalls)
open BeamcProofs.CertCheck.StructProg (ProgStruct)
open BeamcProofs.RouteB.Checker.CutUnwind (PropCode PropSite Loads)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CheckFollows (eqTarget_inv excValue_call isCmp_inv)
open BeamcProofs.RouteB.Checker.EventAt (packed_val)
open BeamcProofs.RouteB.Checker.MacroBounds (LocalCheck)
open BeamcProofs.RouteB.Checker.MacroPred (prop_block_congr)
open BeamcProofs.RouteB.Checker.NtOfCallProp (NtIn)
open BeamcProofs.RouteB.Checker.PropCodeOf
open BeamcProofs.RouteB.Checker.RetSiteOf (CheckAt exc_nonValue packed_ok)
open BeamcProofs.Sim
open BeamcProofs.Top
open BeamcProofs.Top.CutCallNt
open BeamcProofs.Top.CutCallProp
open BeamcProofs.Top.CutCalls
open BeamcProofs.Top.CutCtxOf
open BeamcProofs.Top.CutProg

variable {World : Type} {low : BeamcCore.Mach.lower_rt.LowProgram} {mach' : BeamcCore.Mach.mach.PhysMachProgram}
  {certs : Slice BeamcCore.Opt.certfmt.Cert} {k : Usize} {sigs : Slice (U32 × U32)} {E : CutEnv World}
  {p : BeamcCore.Opt.ssa.SsaProgram} {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
  {D : Nat → CutFnData} {W : Nat → SegCalls} {rd : RunData} {nt : Slice Bool} {cret : U8}

theorem reserved_bif : reservedThunk (2 ^ 32 - 5) = some .bifDirect := rfl

theorem reserved_packed : reservedThunk (2 ^ 32 - 4) = some .applyMfaPacked := rfl

/-- `CodeFacts` of every function. -/
theorem codeFacts_of (st : ProgStruct low mach') (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W)
    {g : Nat} (hg : g < mach'.functions.val.length) :
    E.prog.funcs[g]? = some (W g).mf.ops.val ∧ CodeFacts E.arch E.prog g (W g).p0 (W g).mf := by
  have hmf : mach'.functions.val[g]? = some (W g).mf := by
    rw [A.mf g hg]
    exact (A.acc g hg).mf
  have code := ops_of L hmf
  obtain ⟨below, uniq⟩ := labels_of st hmf
  obtain ⟨x, a⟩ := st.acc_some hmf
  refine ⟨code, lp_of (A.acc g hg) (A.calls g hg), below, uniq, by rw [L.arch]; exact A.cret g, fun j f hf => ?_,
    fun j l h => st.jumpLabel (progIn_of L) g _ j l code h⟩
  obtain ⟨h0, -, -, h1, -⟩ := a.frameOp (.inr hf)
  refine ⟨?_, h0⟩
  rw [L.frame g, hmf]
  exact h1

/-- **After a `CallRt Raise`** the producer has a call at. -/
theorem raise_code (st : ProgStruct low mach') (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W)
    {g : Nat} (hg : g < mach'.functions.val.length) {ci : Usize} {j : Nat}
    {c : BeamcProofs.CertCheck.SegprodTrace.Call (W g).mf (W g).sigs (W g).atoms} (hC : (W g).C ci j = some c)
    {n : U32} (hop : c.op = .CallRt .Raise n) :
    ∃ (ops : List beamc_core.mach.MachOp) (pcs : List Nat) (l : U32), pcs.length ≤ 3 * ops.length + 3 ∧
      (wprog E p t mach'.functions.val.length D W rd).prog.funcs[g]? = some ops ∧
      PropCode (wprog E p t mach'.functions.val.length D W rd).arch
        (wprog E p t mach'.functions.val.length D W rd).prog g ops pcs ∧
      pcs[0]? = some (c.pos.val + 1) ∧ ops[c.pos.val + 1]? = some (.Jmp l) := by
  obtain ⟨code, F⟩ := codeFacts_of st L A hg
  have hci := A.dom g hg ci j c hC
  have X := A.calls g hg
  obtain ⟨l, h1, h2⟩ := raise_jmp c hop fun e he => X.noErr ci hci j c e hC he
  rw [prop_block_congr ((X.inv ci hci).lp j c hC).2] at h2
  obtain ⟨pcs, h3, h4, h5⟩ := jmp_code F h1 h2
  exact ⟨_, pcs, l, h3, code, h4, h5, h1⟩

/-- The producer's return register is the selected program's. -/
theorem cret_of (A : ProgData low mach' certs sigs E p t D W) (C : CallProp low .LinuxX86_64 mach' nt cret) {g : Nat}
    (hg : g < mach'.functions.val.length) : (W g).p0.ri.cret = cret := by
  obtain ⟨ri, h1, h2⟩ := (A.calls g hg).ri
  obtain ⟨ri', h1', h3⟩ := C.reg
  have e : ri = ri' := Result.ok_injective (h1.symm.trans h1')
  rw [regsOf_cret h2, e, h3]

/-- **After a direct call** of an accepted program: the callee raises nothing (it is in `nt`); or it is
`call_bif_direct` and the answer is returned as it is; or its check follows. `own`: the function does not check the
call's exception itself (`own_checked`, U1). -/
theorem direct_code (rd : RunData) (h : certcheck_mach.path_check.check_program_cut low .LinuxX86_64 mach' certs =
      ok (k, opt_verify.VALID)) (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W)
    (C : CallProp low .LinuxX86_64 mach' nt cret) {g pc : Nat} {f n : U32}
    (hop : E.prog.opAt g pc = some (.CallFunc f n))
    (own : f.val ≠ 2 ^ 32 - 4 → ¬ LocalCheck (wprog E p t mach'.functions.val.length D W rd) g pc)
    (hnotr : f.val = 2 ^ 32 - 4 → ∀ (r : U8) (ni l_chk : U32),
      E.prog.opAt g (pc + 3) = some (.CallInd r ni) → E.prog.opAt g (pc + 4) ≠ some (.Label l_chk)) :
    NtIn nt f.val ∨ ∃ (ops : List beamc_core.mach.MachOp) (pcs : List Nat), E.prog.funcs[g]? = some ops ∧
      pcs.length ≤ 3 * ops.length + 3 ∧ PropCode E.arch E.prog g ops pcs ∧ pcs[0]? = some (pc + 1) ∧
      ((f.val = 2 ^ 32 - 5 ∧ (∀ c l, ops[pc + 1]? ≠ some (.Jcc c l)) ∧
          ∀ r imm, ops[pc + 1]? ≠ some (.CmpRI r imm)) ∨
        ((∃ (q : Usize) (l : U32), q.val = pc ∧ CheckAt (W g).p0 (W g).mf q l) ∧ Loads ops pcs 0 ∧
          ∃ (r : U8) (imm : I32), ops[pc + 1]? = some (.CmpRI r imm) ∧
            ((f.val = 2 ^ 32 - 4 ∧ imm.bv.signExtend 64 = 0) ∨
              (f.val ≠ 2 ^ 32 - 4 ∧ imm.bv.signExtend 64 = MachEv.theNonValue)))) := by
  have st := progStruct_of_cut h
  obtain ⟨mf, hmf, ho⟩ := codeOf (p := p) (t := t) (D := D) (W := W) (rd := rd) L g pc _ hop
  have hg := (List.getElem?_eq_some_iff.mp hmf).1
  obtain ⟨code, F⟩ := codeFacts_of st L A hg
  have em : (W g).mf = mf := (A.mf g hg).trans (Option.some.inj ((A.acc g hg).mf.symm.trans hmf))
  obtain ⟨lf, mf', labels, arg1, arg2, r0, _, hlf, hmf', hlab, hall⟩ := C.checked g hg
  obtain rfl : mf = mf' := Option.some.inj (hmf.symm.trans hmf')
  obtain ⟨q, rfl, hq⟩ := hall pc (List.getElem?_eq_some_iff.mp ho).1
  -- the producer's check
  have checked : (∃ l, CheckAt (W g).p0 (W g).mf q l) →
      ∃ (ops : List beamc_core.mach.MachOp) (pcs : List Nat), E.prog.funcs[g]? = some ops ∧
      pcs.length ≤ 3 * ops.length + 3 ∧ PropCode E.arch E.prog g ops pcs ∧ pcs[0]? = some (q.val + 1) ∧
      ((f.val = 2 ^ 32 - 5 ∧ (∀ c l, ops[q.val + 1]? ≠ some (.Jcc c l)) ∧
          ∀ r imm, ops[q.val + 1]? ≠ some (.CmpRI r imm)) ∨
        ((∃ (q' : Usize) (l : U32), q'.val = q.val ∧ CheckAt (W g).p0 (W g).mf q' l) ∧ Loads ops pcs 0 ∧
          ∃ (r : U8) (imm : I32), ops[q.val + 1]? = some (.CmpRI r imm) ∧
            ((f.val = 2 ^ 32 - 4 ∧ imm.bv.signExtend 64 = 0) ∨
              (f.val ≠ 2 ^ 32 - 4 ∧ imm.bv.signExtend 64 = MachEv.theNonValue)))) := by
    rintro ⟨l, K⟩
    rw [← em] at ho
    obtain ⟨pcs, imm, h2, h3, h4, h5, h6, h7⟩ := check_code F K ho
    refine ⟨_, pcs, code, h2, h3, h4, .inr ⟨⟨q, l, rfl, K⟩, h5, _, imm, h6, ?_⟩⟩
    rcases h7 with ⟨e, h7⟩ | ⟨e, h7⟩
    · exact .inl ⟨by have := packed_val e; omega, h7⟩
    · refine .inr ⟨fun e' => e ?_, h7⟩
      obtain ⟨f0, hf0⟩ := packed_ok
      rw [hf0]
      exact congrArg ok (UScalar.eq_of_val_eq (by have := packed_val hf0; omega))
  rcases callFunc_inv hq ho with h1 | h1 | ⟨v, hv, h1⟩ | h1 | h1
  · exact .inl h1
  · obtain ⟨⟨f', n', ho', hb⟩, hl⟩ := returnedAsIs_inv h1
    rw [deref_val] at ho' hl
    rw [ho] at ho'
    cases ho'
    rw [← em] at hl
    obtain ⟨pcs, h2, h3, h4, h5, h6⟩ := tail_code F hl
    exact .inr ⟨_, pcs, code, h2, h3, h4, .inl ⟨(thunk_bifDirect hb).1, h5, h6⟩⟩
  · exact .inr (checked (checkAt_of st A C hlf hmf hlab (fun _ _ => excValue_call ho hv) h1).2)
  · -- the function checks the call itself: not so, or its check leads to a propagation block
    obtain ⟨⟨f', n', ho', hfk⟩, op1, op2, l, o1, o2, hc, hl, ne, -⟩ := ownChecked_inv h1
    rw [deref_val] at ho' o1 o2
    rw [ho] at ho'
    cases ho'
    have hne4 : f.val ≠ 2 ^ 32 - 4 := by
      rcases hfk with hb | hlt
      · have := (thunk_bifDirect hb).1; omega
      · omega
    have hN : ssa_sym.sym.NONE = opt_verify.seg.NONE := by
      unfold opt_verify.seg.NONE ssa_sym.sym.NONE
      rfl
    obtain rfl := eqTarget_inv hl (hN ▸ ne)
    have cr := cret_of A C hg
    have at_ : mach_verify.segprod.own_check_at (alloc.vec.Vec.deref mf.ops) cret q = ok true := by
      have h := h1
      unfold mach_verify.segprod.own_checked at h
      obtain ⟨mo, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases b with
      | false =>
        rw [if_neg (by decide)] at h
        obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        cases b1 with
        | false => simp at h
        | true =>
          rw [if_pos rfl] at h
          obtain ⟨b2, hb2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          cases b2 with
          | false => simp at h
          | true => exact hb2
      | true =>
        rw [if_pos rfl] at h
        obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        cases b1 with
        | false => simp at h
        | true => exact hb1
    have hp : mach_verify.segprod.prop_block (W g).p0 (W g).mf l = ok true := by
      by_contra hn
      refine own hne4 (.inl ⟨q, l, rfl, ?_, ?_, hn⟩)
      · change mach_verify.segprod.own_check_at (alloc.vec.Vec.deref (W g).mf.ops) (W g).p0.ri.cret q = ok true
        rw [em, cr]
        exact at_
      · change (W g).mf.ops.val[q.val + 2]? = some (.Jcc .Eq l)
        rw [em]
        exact o2
    obtain ⟨imm, rfl, hi⟩ := isCmp_inv hc
    have hv : mach_verify.segprod.exc_value (.CallFunc f n) = ok (some abi.TERM_THE_NON_VALUE) := by
      obtain ⟨t0, ht0⟩ := packed_ok
      have hne : f ≠ t0 := by
        rintro rfl
        have h2 := packed_val ht0
        omega
      unfold mach_verify.segprod.exc_value
      simp [ht0, hne]
    refine .inr (checked ⟨l, hp, by rw [em]; exact o2, imm, _, by rw [em, cr]; exact o1, hi, fun _ _ _ => ?_⟩)
    rw [em]
    exact excValue_call ho hv
  · exfalso
    unfold mach_verify.segprod.tramp_checked at h1
    obtain ⟨b, hb, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
    cases b with
    | true =>
      obtain ⟨f', _, ni, _, l_chk, _, hf', h0, -, -, h3, h4, -⟩ := trampShapeAt_inv hb
      rw [deref_val, ho] at h0
      cases h0
      have hfp : f.val = 2 ^ 32 - 4 := by
        have := BeamcProofs.RouteB.Checker.EventAt.packed_val hf'; omega
      rw [deref_val] at h3 h4
      have ho3 : E.prog.opAt g (q.val + 3) = some (.CallInd cret ni) := by
        simp [MachEv.Prog.opAt, ops_of L hmf, h3]
      have ho4 : E.prog.opAt g (q.val + 4) = some (.Label l_chk) := by
        simp [MachEv.Prog.opAt, ops_of L hmf, h4]
      exact hnotr hfp cret ni l_chk ho3 ho4
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      split at h1
      · obtain ⟨i, hi, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
        obtain ⟨_, _, _, _, _, _, -, -, -, -, h3, -⟩ := trampShapeAt_inv h1
        have hi3 : i.val + 3 = q.val := by
          have e := UScalar.sub_equiv q 3#usize; rw [hi] at e; exact e.2.1.symm
        rw [hi3, deref_val, ho] at h3
        cases h3
      · simp at h1

section
variable (rd)

/-- The program's thunks are the reserved ids. -/
theorem thunkOf_eq (L : LinkedX86 E mach') (f : Nat) :
    (wprog E p t mach'.functions.val.length D W rd).tbl.thunkOf f = reservedThunk f := by
  obtain ⟨unpack, exportOf, htbl⟩ := L.tbl
  show E.tbl.thunkOf f = _
  rw [htbl]
  rfl

/-- **After a call of a compiled function** its check follows, a `PropSite` of the frame the call pushes, or the callee
raises nothing. -/
theorem call_code (h : certcheck_mach.path_check.check_program_cut low .LinuxX86_64 mach' certs =
      ok (k, opt_verify.VALID)) (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W)
    (C : CallProp low .LinuxX86_64 mach' nt cret) {g pc : Nat} {f n : U32}
    (hop : (wprog E p t mach'.functions.val.length D W rd).prog.opAt g pc = some (.CallFunc f n))
    (hf : (wprog E p t mach'.functions.val.length D W rd).tbl.thunkOf f.val = none) :
    NtIn nt f.val ∨
      LocalCheck (wprog E p t mach'.functions.val.length D W rd) g pc ∨
      (∃ (q : Usize) (l : U32), q.val = pc ∧ CheckAt (W g).p0 (W g).mf q l) ∧
      ∃ ops, (wprog E p t mach'.functions.val.length D W rd).prog.funcs[g]? = some ops ∧
        ∀ fr : MachFrame, fr.func = g → fr.retOp = pc + 1 → ∃ L', L' ≤ 3 * ops.length + 3 ∧
          PropSite (wprog E p t mach'.functions.val.length D W rd).arch
            (wprog E p t mach'.functions.val.length D W rd).prog L' fr := by
  rw [thunkOf_eq rd L] at hf
  by_cases hlc : LocalCheck (wprog E p t mach'.functions.val.length D W rd) g pc
  · exact .inr (.inl hlc)
  rcases direct_code rd h L A C hop (fun _ => hlc) (fun e => by rw [e, reserved_packed] at hf; cases hf) with
    h1 | ⟨ops, pcs, h1, h2, h3, h4, ⟨e, -⟩ | ⟨K, -, r, imm, h5, ⟨e, -⟩ | ⟨-, h6⟩⟩⟩
  · exact .inl h1
  · rw [e, reserved_bif] at hf
    cases hf
  · rw [e, reserved_packed] at hf
    cases hf
  · refine .inr (.inr ⟨K, ops, h1, ?_⟩)
    rintro fr rfl hr
    exact ⟨_, h2, ops, pcs, h1, h3, rfl, by rw [hr]; exact h4, r, imm, by rw [hr]; exact h5, h6⟩

/-- **After a `CallInd`** its check follows, a `PropSite` of the frame the call pushes, or a local handler check
(`LocalCheck`, arm 2: cold trampoline). -/
theorem ind_code (h : certcheck_mach.path_check.check_program_cut low .LinuxX86_64 mach' certs =
      ok (k, opt_verify.VALID)) (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W)
    (C : CallProp low .LinuxX86_64 mach' nt cret) {g pc : Nat} {r : U8} {n : U32}
    (hop : (wprog E p t mach'.functions.val.length D W rd).prog.opAt g pc = some (.CallInd r n)) :
    (LocalCheck (wprog E p t mach'.functions.val.length D W rd) g pc ∧
        ∃ f' n', (wprog E p t mach'.functions.val.length D W rd).prog.opAt g (pc - 3) = some (.CallFunc f' n') ∧
          (wprog E p t mach'.functions.val.length D W rd).tbl.thunkOf f'.val = some .applyMfaPacked) ∨
      (∃ (q : Usize) (l : U32), q.val = pc ∧ CheckAt (W g).p0 (W g).mf q l) ∧
        ∃ ops, (wprog E p t mach'.functions.val.length D W rd).prog.funcs[g]? = some ops ∧
          ∀ fr : MachFrame, fr.func = g → fr.retOp = pc + 1 → ∃ L', L' ≤ 3 * ops.length + 3 ∧
            PropSite (wprog E p t mach'.functions.val.length D W rd).arch
              (wprog E p t mach'.functions.val.length D W rd).prog L' fr := by
  obtain ⟨mf, hmf, ho⟩ := codeOf L g pc _ hop
  obtain ⟨code, F⟩ := codeFacts_of (progStruct_of_cut h) L A (List.getElem?_eq_some_iff.mp hmf).1
  obtain ⟨em, hck⟩ := ind_checked (rd := rd) h A C hmf ho
  rcases hck with ⟨hlc, f', n', h0, hf'⟩ | ⟨q, l, rfl, K⟩
  · refine .inl ⟨hlc, f', n', ?_, ?_⟩
    · show E.prog.opAt g (pc - 3) = some (.CallFunc f' n')
      simp only [MachEv.Prog.opAt, ops_of L hmf, Option.bind_eq_bind, Option.bind_some]
      exact h0
    · rw [thunkOf_eq rd L]
      have hfp := BeamcProofs.RouteB.Checker.EventAt.packed_val hf'
      unfold reservedThunk
      have : f'.val = 2 ^ 32 - 4 := by omega
      simp [this]
  · rw [← em] at ho
    obtain ⟨imm, o1, hv⟩ := check_val_ind K ho
    obtain ⟨pcs, h1, h2, h3, -⟩ := fold_code F K o1 (.inl hv)
    refine .inr ⟨⟨q, l, rfl, K⟩, _, code, ?_⟩
    rintro fr rfl hr
    exact ⟨_, h1, _, pcs, code, h2, rfl, by rw [hr]; exact h3, _, imm, by rw [hr]; exact o1, hv⟩

/-- A function of `nt` is no thunk. -/
theorem nt_no_thunk (h : certcheck_mach.path_check.check_program_cut low .LinuxX86_64 mach' certs =
      ok (k, opt_verify.VALID)) (C : CallProp low .LinuxX86_64 mach' nt cret) {f : Nat} (hf : NtIn nt f) :
    reservedThunk f = none := by
  obtain ⟨lt, -, -⟩ := CutHeader.cut_header_of_cut h rfl
  have h1 := (List.getElem?_eq_some_iff.mp hf).1
  rw [C.ntLen] at h1
  exact reserved_none (by omega)

/-- **After a direct builtin call** whose exception the code does not check itself: it starts with the check against the
non-value, or with no check. -/
theorem bif_code (h : certcheck_mach.path_check.check_program_cut low .LinuxX86_64 mach' certs =
      ok (k, opt_verify.VALID)) (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W) {g pc : Nat}
    {f n : U32} (hop : (wprog E p t mach'.functions.val.length D W rd).prog.opAt g pc = some (.CallFunc f n))
    (hf : (wprog E p t mach'.functions.val.length D W rd).tbl.thunkOf f.val = some .bifDirect)
    (own : ¬ LocalCheck (wprog E p t mach'.functions.val.length D W rd) g pc) :
    ∃ (ops : List beamc_core.mach.MachOp) (pcs : List Nat), pcs.length ≤ 3 * ops.length + 3 ∧
      (wprog E p t mach'.functions.val.length D W rd).prog.funcs[g]? = some ops ∧
      PropCode (wprog E p t mach'.functions.val.length D W rd).arch
        (wprog E p t mach'.functions.val.length D W rd).prog g ops pcs ∧
      pcs[0]? = some (pc + 1) ∧ (∀ l, ops[pc + 1]? ≠ some (.Jcc .Eq l)) ∧
      ∀ a imm, ops[pc + 1]? = some (.CmpRI a imm) → imm.bv.signExtend 64 = MachEv.theNonValue := by
  obtain ⟨nt, cret, C⟩ := callProp_of_cut h
  rw [thunkOf_eq rd L] at hf
  rcases direct_code rd h L A C hop (fun _ => own) (fun e => by rw [e, reserved_packed] at hf; cases hf) with
    h1 | ⟨ops, pcs, h1, h2, h3, h4, ⟨-, h5, h6⟩ | ⟨-, -, r, imm, h5, ⟨e, -⟩ | ⟨-, h6⟩⟩⟩
  · rw [nt_no_thunk h C h1] at hf
    cases hf
  · exact ⟨ops, pcs, h2, h1, h3, h4, fun l => h5 _ l, fun a imm e => absurd e (h6 a imm)⟩
  · rw [e, reserved_packed] at hf
    cases hf
  · refine ⟨ops, pcs, h2, h1, h3, h4, fun l e => ?_, fun a i e => ?_⟩
    · rw [h5] at e
      cases e
    · rw [h5] at e
      cases e
      exact h6

/-- **After a packed resolver's call**: the check against `0`, then the block that loads the non-value. -/
theorem resolver_code (h : certcheck_mach.path_check.check_program_cut low .LinuxX86_64 mach' certs =
      ok (k, opt_verify.VALID)) (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W) {g pc : Nat}
    {f n : U32} (hop : (wprog E p t mach'.functions.val.length D W rd).prog.opAt g pc = some (.CallFunc f n))
    (hf : (wprog E p t mach'.functions.val.length D W rd).tbl.thunkOf f.val = some .applyMfaPacked)
    (noTramp : ∀ (r : U8) (ni l_chk : U32),
      (wprog E p t mach'.functions.val.length D W rd).prog.opAt g (pc + 3) = some (.CallInd r ni) →
      (wprog E p t mach'.functions.val.length D W rd).prog.opAt g (pc + 4) ≠ some (.Label l_chk)) :
    (∃ (q : Usize) (l : U32), q.val = pc ∧ CheckAt (W g).p0 (W g).mf q l) ∧
      ∃ (ops : List beamc_core.mach.MachOp) (pcs : List Nat), pcs.length ≤ 3 * ops.length + 3 ∧
        (wprog E p t mach'.functions.val.length D W rd).prog.funcs[g]? = some ops ∧
        PropCode (wprog E p t mach'.functions.val.length D W rd).arch
          (wprog E p t mach'.functions.val.length D W rd).prog g ops pcs ∧
        pcs[0]? = some (pc + 1) ∧ Loads ops pcs 0 ∧
        ∃ r imm, ops[pc + 1]? = some (.CmpRI r imm) ∧ imm.bv.signExtend 64 = 0 := by
  obtain ⟨nt, cret, C⟩ := callProp_of_cut h
  rw [thunkOf_eq rd L] at hf
  rcases direct_code rd h L A C hop (fun e => by
      exfalso
      unfold reservedThunk at hf
      repeat' split at hf
      all_goals first | (exact e (by assumption)) | cases hf)
      (fun _ r ni l_chk => noTramp r ni l_chk) with
    h1 | ⟨ops, pcs, h1, h2, h3, h4, ⟨e, -⟩ | ⟨K, h5, r, imm, h6, ⟨-, h7⟩ | ⟨e, -⟩⟩⟩
  · rw [nt_no_thunk h C h1] at hf
    cases hf
  · rw [e, reserved_bif] at hf
    cases hf
  · exact ⟨K, ops, pcs, h2, h1, h3, h4, h5, r, imm, h6, h7⟩
  · refine absurd ?_ e
    unfold reservedThunk at hf
    repeat' split at hf
    all_goals first | assumption | cases hf

/-- **After a `send`**: the check against the non-value, which the producer folds, then the block. -/
theorem send_code (h : certcheck_mach.path_check.check_program_cut low .LinuxX86_64 mach' certs =
      ok (k, opt_verify.VALID)) (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W) {g pc : Nat}
    {n : U32} (hop : (wprog E p t mach'.functions.val.length D W rd).prog.opAt g pc = some (.CallRt .Send n)) :
    (∃ (q : Usize) (l : U32), q.val = pc ∧ CheckAt (W g).p0 (W g).mf q l) ∧
      ∃ (ops : List beamc_core.mach.MachOp) (pcs : List Nat), pcs.length ≤ 3 * ops.length + 3 ∧
        (wprog E p t mach'.functions.val.length D W rd).prog.funcs[g]? = some ops ∧
        PropCode (wprog E p t mach'.functions.val.length D W rd).arch
          (wprog E p t mach'.functions.val.length D W rd).prog g ops pcs ∧
        pcs[0]? = some (pc + 1) ∧
        ∃ r imm, ops[pc + 1]? = some (.CmpRI r imm) ∧ imm.bv.signExtend 64 = MachEv.theNonValue := by
  have st := progStruct_of_cut h
  obtain ⟨nt, cret, C⟩ := callProp_of_cut h
  obtain ⟨mf, hmf, ho⟩ := codeOf (p := p) (t := t) (D := D) (W := W) (rd := rd) L g pc _ hop
  have hg := (List.getElem?_eq_some_iff.mp hmf).1
  obtain ⟨code, F⟩ := codeFacts_of st L A hg
  obtain ⟨lf, mf', labels, _, _, _, _, hlf, hmf', hlab, hall⟩ := C.checked g hg
  obtain rfl : mf = mf' := Option.some.inj (hmf.symm.trans hmf')
  obtain ⟨q, rfl, hq⟩ := hall pc (List.getElem?_eq_some_iff.mp ho).1
  obtain ⟨em, l, K⟩ := checkAt_of st A C hlf hmf hlab (fun _ _ => exc_nonValue ho (.inr ⟨n, rfl⟩))
    (send_inv hq ho)
  rw [← em] at ho
  obtain ⟨imm, o1, hv⟩ := check_val_send K ho
  obtain ⟨pcs, h1, h2, h3, -⟩ := code_of_check F K o1 (.inl hv)
  exact ⟨⟨q, l, rfl, K⟩, _, pcs, h1, code, h2, h3, _, imm, o1, hv⟩

end

end BeamcProofs.Top.CutPropCode
