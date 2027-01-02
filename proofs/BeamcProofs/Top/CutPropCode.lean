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
    (own : f.val ≠ 2 ^ 32 - 4 → ¬ LocalCheck (wprog E p t mach'.functions.val.length D W rd) g pc) :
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
  obtain ⟨lf, mf', labels, arg1, arg2, hlf, hmf', hlab, hall⟩ := C.checked g hg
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
  rcases callFunc_inv hq ho with h1 | h1 | ⟨v, hv, h1⟩ | h1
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
      refine own hne4 ⟨q, l, rfl, ?_, ?_, hn⟩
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
  rcases direct_code rd h L A C hop (fun _ => hlc) with
    h1 | ⟨ops, pcs, h1, h2, h3, h4, ⟨e, -⟩ | ⟨K, -, r, imm, h5, ⟨e, -⟩ | ⟨-, h6⟩⟩⟩
  · exact .inl h1
  · rw [e, reserved_bif] at hf
    cases hf
  · rw [e, reserved_packed] at hf
    cases hf
  · refine .inr (.inr ⟨K, ops, h1, ?_⟩)
    rintro fr rfl hr
    exact ⟨_, h2, ops, pcs, h1, h3, rfl, by rw [hr]; exact h4, r, imm, by rw [hr]; exact h5, h6⟩

/-- **After a `CallInd`** its check follows, a `PropSite` of the frame the call pushes, or a local handler check. -/
private theorem past_labels_to_mov {p : mach_verify.segprod.Prod}
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {lp i0 : Nat} {k m : Usize}
    (hk1 : lp < k.val) (hk2 : k.val ≤ i0)
    (hncl : BeamcProofs.CertCheck.SegprodSound.NCL p mf lp i0)
    (hi0 : mf.ops.val[i0]? = some (.MovRI p.ri.cret abi.TERM_THE_NON_VALUE))
    (hpl : mach_verify.segprod.past_labels_loop (alloc.vec.Vec.deref mf.ops) 0#usize k = ok m) :
    m.val = i0 := by
  have go : ∀ (d : Nat) (k : Usize), i0 - k.val = d → lp < k.val → k.val ≤ i0 →
      mach_verify.segprod.past_labels_loop (alloc.vec.Vec.deref mf.ops) 0#usize k = ok m → m.val = i0 := by
    intro d
    induction d with
    | zero =>
      intro k hd _ hle hl
      have hkeq : k.val = i0 := by omega
      unfold mach_verify.segprod.past_labels_loop at hl
      rw [loop.eq_1] at hl
      unfold mach_verify.segprod.past_labels_loop.body at hl
      have hlt : k < Slice.len (alloc.vec.Vec.deref mf.ops) := by
        have hlen := (List.getElem?_eq_some_iff.mp hi0).1
        rw [← deref_val] at hlen
        rw [← hkeq] at hlen
        scalar_tac
      obtain ⟨cf, hcf, hl⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hl
      dsimp only at hcf
      rw [if_pos hlt] at hcf
      obtain ⟨mo, hmo, hcf⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcf
      have hmo' := BeamcProofs.CertCheck.RegRoles.sget hmo
      rw [deref_val, hkeq, hi0] at hmo'
      cases Option.some.inj hmo'
      obtain ⟨b, hb, hcf⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcf
      unfold mach_verify.segprod.is_plain_label at hb
      cases Result.ok_injective hb
      rw [if_neg Bool.false_ne_true] at hcf
      cases Result.ok_injective hcf
      dsimp only at hl
      have : k = m := Result.ok_injective hl
      rw [← this]; exact hkeq
    | succ d ih =>
      intro k hd hgt hle hl
      have hklt : k.val < i0 := by omega
      obtain ⟨lbl, hlbl, -⟩ := hncl k.val hgt hklt
      unfold mach_verify.segprod.past_labels_loop at hl
      rw [loop.eq_1] at hl
      unfold mach_verify.segprod.past_labels_loop.body at hl
      have hlt : k < Slice.len (alloc.vec.Vec.deref mf.ops) := by
        have hlen := (List.getElem?_eq_some_iff.mp hlbl).1
        rw [← deref_val] at hlen
        scalar_tac
      obtain ⟨cf, hcf, hl⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hl
      dsimp only at hcf
      rw [if_pos hlt] at hcf
      obtain ⟨mo, hmo, hcf⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcf
      have hmo' := BeamcProofs.CertCheck.RegRoles.sget hmo
      rw [deref_val, hlbl] at hmo'
      cases Option.some.inj hmo'
      obtain ⟨b, hb, hcf⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcf
      have hb_true : b = true := by
        unfold mach_verify.segprod.is_plain_label at hb
        obtain ⟨il, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        have : decide (il ≥ 0#usize) = b := Result.ok_injective hb
        simpa using this.symm
      subst hb_true
      rw [if_pos rfl] at hcf
      obtain ⟨k1, hk1_add, hcf⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcf
      cases Result.ok_injective hcf
      dsimp only at hl
      have hk1v : k1.val = k.val + 1 := by
        have := UScalar.add_equiv k 1#usize; simp [hk1_add] at this; exact this.2.1
      exact ih k1 (by omega) (by omega) (by omega) hl
  exact go (i0 - k.val) k rfl hk1 hk2 hpl

private theorem not_prop_ne_prop_block {p : mach_verify.segprod.Prod}
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {labels : alloc.vec.Vec Usize} {h1 : U32}
    (hlp : ∀ (l : U32) (x : Usize), labels.val[l.val]? = some x → p.label_pos.val[l.val]? = some x)
    (hnp : mach_verify.segprod.not_prop (alloc.vec.Vec.deref mf.ops) (alloc.vec.Vec.deref labels) p.ri.cret h1 = ok true)
    (hpb : mach_verify.segprod.prop_block p mf h1 = ok true) : False := by
  obtain ⟨lp_pb, hlp_pb, -, i0, i2, hlt_i0, hi0, hncl, -⟩ :=
    BeamcProofs.CertCheck.SegprodSound.prop_block_spec hpb
  unfold mach_verify.segprod.not_prop at hnp
  obtain ⟨il1, hil1, hnp⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hnp
  by_cases hge_l : il1 ≥ Slice.len (alloc.vec.Vec.deref labels)
  · rw [if_pos hge_l] at hnp; cases Result.ok_injective hnp
  rw [if_neg hge_l] at hnp
  obtain ⟨il2, hil2, hnp⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hnp
  obtain ⟨lp0, hlp0, hnp⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hnp
  have hil2v : il2.val = h1.val := by
    rw [← Result.ok_injective hil2]
    exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have hlp_eq : labels.val[h1.val]? = some lp0 := by
    have := BeamcProofs.CertCheck.RegRoles.sget hlp0
    rwa [deref_val, hil2v] at this
  have hp_eq : p.label_pos.val[h1.val]? = some lp0 := hlp h1 lp0 hlp_eq
  have hlp0_eq : lp0 = lp_pb := Option.some.inj (hp_eq.symm.trans hlp_pb)
  subst hlp0_eq
  by_cases hge_o : lp0 ≥ Slice.len (alloc.vec.Vec.deref mf.ops)
  · rw [if_pos hge_o] at hnp; cases Result.ok_injective hnp
  rw [if_neg hge_o] at hnp
  obtain ⟨il5, hil5, hnp⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hnp
  obtain ⟨lp'', hlp'', hnp⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hnp
  have hil5v : il5.val = h1.val := by
    rw [← Result.ok_injective hil5]
    exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have hlp''_eq : lp'' = lp0 := by
    have := BeamcProofs.CertCheck.RegRoles.sget hlp''
    rw [deref_val, hil5v, hlp_eq] at this
    exact (Option.some.inj this).symm
  rw [hlp''_eq] at hnp
  obtain ⟨s1, hs1, hnp⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hnp
  obtain ⟨m_np, hm_np, hnp⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hnp
  have hs1v : s1.val = lp0.val + 1 := by
    have := UScalar.add_equiv lp0 1#usize; simp [hs1] at this; exact this.2.1
  have hm_eq : m_np.val = i0 := by
    unfold mach_verify.segprod.past_labels at hm_np
    exact past_labels_to_mov (by omega) (by omega) hncl hi0 hm_np
  by_cases hge_m : m_np ≥ Slice.len (alloc.vec.Vec.deref mf.ops)
  · rw [if_pos hge_m] at hnp; cases Result.ok_injective hnp
  rw [if_neg hge_m] at hnp
  obtain ⟨mo_np, hmo_np, hnp⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hnp
  have hmo' := BeamcProofs.CertCheck.RegRoles.sget hmo_np
  rw [deref_val, hm_eq, hi0] at hmo'
  cases Option.some.inj hmo'
  obtain ⟨b_np, hb_np, hnp⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hnp
  unfold mach_verify.segprod.is_mov_value at hb_np
  dsimp only at hb_np
  rw [if_pos rfl] at hb_np
  have : b_np = true := by simpa using (Result.ok_injective hb_np).symm
  subst this
  rw [if_pos rfl] at hnp; cases Result.ok_injective hnp

theorem ind_code (h : certcheck_mach.path_check.check_program_cut low .LinuxX86_64 mach' certs =
      ok (k, opt_verify.VALID)) (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W)
    (C : CallProp low .LinuxX86_64 mach' nt cret) {g pc : Nat} {r : U8} {n : U32}
    (hop : (wprog E p t mach'.functions.val.length D W rd).prog.opAt g pc = some (.CallInd r n)) :
    BeamcProofs.RouteB.Checker.MacroBounds.LocalCheckOrLabel
      (wprog E p t mach'.functions.val.length D W rd) g pc ∨
    ((∃ (q : Usize) (l : U32), q.val = pc ∧ CheckAt (W g).p0 (W g).mf q l) ∧
      ∃ ops, (wprog E p t mach'.functions.val.length D W rd).prog.funcs[g]? = some ops ∧
        ∀ fr : MachFrame, fr.func = g → fr.retOp = pc + 1 → ∃ L', L' ≤ 3 * ops.length + 3 ∧
          PropSite (wprog E p t mach'.functions.val.length D W rd).arch
            (wprog E p t mach'.functions.val.length D W rd).prog L' fr) := by
  obtain ⟨mf, hmf, ho⟩ := codeOf L g pc _ hop
  obtain ⟨code, F⟩ := codeFacts_of (progStruct_of_cut h) L A (List.getElem?_eq_some_iff.mp hmf).1
  obtain ⟨em, hch⟩ := ind_checked h A C hmf ho
  rcases hch with ⟨q, l, rfl, K⟩ | ⟨lf, labels, q, hlf, hlab, rfl, hh⟩
  · rw [← em] at ho
    obtain ⟨imm, o1, hv⟩ := check_val_ind K ho
    obtain ⟨pcs, h1, h2, h3, -⟩ := fold_code F K o1 (.inl hv)
    refine .inr ⟨⟨q, l, rfl, K⟩, _, code, ?_⟩
    rintro fr rfl hr
    exact ⟨_, h1, _, pcs, code, h2, rfl, by rw [hr]; exact h3, _, imm, by rw [hr]; exact o1, hv⟩
  · left
    -- `handler_checked` at `CallInd` unpacks `handler_tramp_at` at `q - 3`
    unfold mach_verify.segprod.handler_checked at hh
    obtain ⟨b, hb, hh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hh
    have hbf : b = false := by
      cases b with
      | false => rfl
      | true =>
        unfold mach_verify.segprod.handler_tramp_at at hb
        dsimp only at hb
        obtain ⟨i, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
        by_cases hge : i ≥ Slice.len (alloc.vec.Vec.deref mf.ops)
        · rw [if_pos hge] at hb; cases Result.ok_injective hb
        · rw [if_neg hge] at hb
          obtain ⟨mo, hmo, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
          obtain ⟨b0, hb0, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
          cases b0 with
          | false => simp only [Bool.false_eq_true, ↓reduceIte] at hb; cases Result.ok_injective hb
          | true =>
            have hg' : q.val < mf.ops.val.length := (List.getElem?_eq_some_iff.mp ho).1
            have := BeamcProofs.CertCheck.RegRoles.sget hmo
            rw [deref_val, ho] at this; cases Option.some.inj this
            unfold mach_verify.segprod.is_apply_mfa at hb0
            cases Result.ok_injective hb0
    subst hbf
    rw [if_neg Bool.false_ne_true] at hh
    by_cases hq3 : q ≥ 3#usize
    swap; · rw [if_neg hq3] at hh; cases Result.ok_injective hh
    rw [if_pos hq3] at hh
    obtain ⟨mo, hmo, hh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hh
    obtain ⟨b1, hb1, hh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hh
    cases b1 with
    | false => rw [if_neg Bool.false_ne_true] at hh; cases Result.ok_injective hh
    | true =>
      rw [if_pos rfl] at hh
      obtain ⟨pos, hpos, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hh
      have hg := (List.getElem?_eq_some_iff.mp hmf).1
      have hcr := cret_of A C hg
      have hmo' := BeamcProofs.CertCheck.RegRoles.sget hmo
      rw [deref_val, ho] at hmo'; cases Option.some.inj hmo'
      have hposv : pos.val + 3 = q.val := by
        have := UScalar.sub_equiv q 3#usize; simp [hpos] at this; omega
      unfold mach_verify.segprod.handler_tramp_at at htr
      dsimp only at htr
      obtain ⟨i6, hi6, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
      by_cases hge : i6 ≥ Slice.len (alloc.vec.Vec.deref mf.ops)
      · rw [if_pos hge] at htr; cases Result.ok_injective htr
      · rw [if_neg hge] at htr
        have hi6v : i6.val = pos.val + 6 := by
          have := UScalar.add_equiv pos 6#usize; simp [hi6] at this; exact this.2.1
        obtain ⟨m0, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
        obtain ⟨b0, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
        cases b0 with
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at htr; cases Result.ok_injective htr
        | true =>
          obtain ⟨i1, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
          obtain ⟨m1, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
          obtain ⟨b1', -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
          cases b1' with
          | false => simp only [Bool.false_eq_true, ↓reduceIte] at htr; cases Result.ok_injective htr
          | true =>
            obtain ⟨i3, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
            obtain ⟨m2, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
            obtain ⟨b2, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
            cases b2 with
            | false => simp only [Bool.false_eq_true, ↓reduceIte] at htr; cases Result.ok_injective htr
            | true =>
              obtain ⟨i5, hi5, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
              obtain ⟨m3, hm3, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
              obtain ⟨b3, hb3, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
              cases b3 with
              | false => simp only [Bool.false_eq_true, ↓reduceIte] at htr; cases Result.ok_injective htr
              | true =>
                obtain ⟨i2, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
                obtain ⟨m4, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
                obtain ⟨l_rerr, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
                obtain ⟨i4, hi4, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
                obtain ⟨m5, hm5, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
                obtain ⟨l_chk, hl_chk, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
                obtain ⟨m6, hm6, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
                obtain ⟨h1, hh1, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
                by_cases hne_lrerr : l_rerr = opt_verify.seg.NONE
                · rw [if_pos hne_lrerr] at htr; cases Result.ok_injective htr
                rw [if_neg hne_lrerr] at htr
                by_cases hne_lchk : l_chk = opt_verify.seg.NONE
                · rw [if_pos hne_lchk] at htr; cases Result.ok_injective htr
                rw [if_neg hne_lchk] at htr
                by_cases hne_h1 : h1 = opt_verify.seg.NONE
                · rw [if_pos hne_h1] at htr; cases Result.ok_injective htr
                rw [if_neg hne_h1] at htr
                obtain ⟨i7, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
                by_cases h7 : i7 < alloc.vec.Vec.len lf.ssa.blocks
                · rw [if_pos h7] at htr; cases Result.ok_injective htr
                rw [if_neg h7] at htr
                obtain ⟨i8, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
                by_cases h8 : i8 < alloc.vec.Vec.len lf.ssa.blocks
                · rw [if_pos h8] at htr; cases Result.ok_injective htr
                rw [if_neg h8] at htr
                obtain ⟨i9, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
                by_cases h9 : i9 ≥ Slice.len (alloc.vec.Vec.deref labels)
                · rw [if_pos h9] at htr; cases Result.ok_injective htr
                rw [if_neg h9] at htr
                obtain ⟨i11, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
                obtain ⟨lr, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
                by_cases hlr : lr = mach_verify.segprod.NOPOS
                · rw [if_pos hlr] at htr; cases Result.ok_injective htr
                rw [if_neg hlr] at htr
                obtain ⟨i12, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
                by_cases h12 : i12 ≥ Slice.len (alloc.vec.Vec.deref mf.ops)
                · rw [if_pos h12] at htr; cases Result.ok_injective htr
                rw [if_neg h12] at htr
                obtain ⟨i14, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
                obtain ⟨m7, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
                obtain ⟨b4, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
                cases b4 with
                | false => rw [if_neg Bool.false_ne_true] at htr; cases Result.ok_injective htr
                | true =>
                  rw [if_pos rfl] at htr
                  obtain ⟨m8, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
                  obtain ⟨i15, -, htr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp htr
                  by_cases h15 : i15 = l_chk
                  swap; · rw [if_neg h15] at htr; cases Result.ok_injective htr
                  rw [if_pos h15] at htr
                  -- `htr : not_prop ops labels cret h1 = ok true`
                  have hlbl_eq : (W g).mf.ops.val[q.val + 1]? = some (.Label l_chk) := by
                    have h := BeamcProofs.CertCheck.RegRoles.sget hm5
                    have hi4v : i4.val = q.val + 1 := by
                      have := UScalar.add_equiv pos 4#usize; simp [hi4] at this; omega
                    rw [em, ← hi4v]
                    rw [deref_val] at h
                    cases m5 with
                    | Label l' =>
                      unfold mach_verify.segprod.label_of at hl_chk
                      cases Result.ok_injective hl_chk; exact h
                    | _ =>
                      unfold mach_verify.segprod.label_of at hl_chk
                      exact absurd (Result.ok_injective hl_chk).symm hne_lchk
                  obtain ⟨imm, hcmp_eq, himm_eq⟩ := BeamcProofs.RouteB.Checker.CheckFollows.isCmp_inv hb3
                  have hcmp_op : (W g).mf.ops.val[q.val + 2]? = some (.CmpRI (W g).p0.ri.cret imm) := by
                    have h := BeamcProofs.CertCheck.RegRoles.sget hm3
                    have hi5v : i5.val = q.val + 2 := by
                      have := UScalar.add_equiv pos 5#usize; simp [hi5] at this; omega
                    rw [em, hcr, ← hi5v, ← hcmp_eq]
                    rw [deref_val] at h; exact h
                  have hjcc_eq : (W g).mf.ops.val[q.val + 3]? = some (.Jcc .Eq h1) := by
                    have h := BeamcProofs.CertCheck.RegRoles.sget hm6
                    have hi6v' : i6.val = q.val + 3 := by omega
                    rw [em, ← hi6v']
                    rw [deref_val] at h
                    exact (BeamcProofs.RouteB.Checker.CheckFollows.eqTarget_inv hh1 hne_h1) ▸ h
                  have hnp : mach_verify.segprod.prop_block (W g).p0 (W g).mf h1 ≠ ok true := by
                    intro hpb
                    have X := A.calls g hg
                    have lp_ag := BeamcProofs.RouteB.Checker.LabelTables.labelPos_of_scan (em ▸ hlab) X.scan
                    exact not_prop_ne_prop_block lp_ag (by rw [em, hcr]; exact htr) hpb
                  have himm_val : IScalar.hcast .U64 (IScalar.cast .I64 imm) = abi.TERM_THE_NON_VALUE := by
                    obtain ⟨i1, hi1, hi2⟩ := himm_eq
                    simp only [lift, Result.ok.injEq] at hi1 hi2
                    rw [hi1]; exact hi2
                  exact .inr ⟨r, n, l_chk, h1, imm, em ▸ ho, hlbl_eq, hcmp_op, himm_val, hjcc_eq, hnp⟩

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
  rcases direct_code rd h L A C hop (fun _ => own) with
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
    (hf : (wprog E p t mach'.functions.val.length D W rd).tbl.thunkOf f.val = some .applyMfaPacked) :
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
      all_goals first | (exact e (by assumption)) | cases hf) with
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
  obtain ⟨lf, mf', labels, _, _, hlf, hmf', hlab, hall⟩ := C.checked g hg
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
