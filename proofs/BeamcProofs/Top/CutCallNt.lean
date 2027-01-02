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
      ((∃ (q : Usize) (l : U32), q.val = j ∧ CheckAt (W g).p0 (W g).mf q l) ∨
        ∃ (q : Usize) (labels : Slice Usize) (r0 : U8), q.val = j ∧
          mach_verify.segprod.tramp_shape_at (alloc.vec.Vec.deref mf.ops) labels r0 cret q = ok true) := by
  obtain ⟨lt, -, -⟩ := CutHeader.cut_header_of_cut h rfl
  obtain ⟨lf, mf', labels, arg1, arg2, r0, _, hlf, hmf', hlab, hall⟩ := C.checked g (List.getElem?_eq_some_iff.mp hmf).1
  obtain rfl : mf = mf' := Option.some.inj (hmf.symm.trans hmf')
  obtain ⟨q, rfl, hq⟩ := hall j (List.getElem?_eq_some_iff.mp hop).1
  rcases callFunc_inv hq hop with h1 | h1 | ⟨v, hv, h1⟩ | h1 | h1
  · have h2 := (List.getElem?_eq_some_iff.mp h1).1
    rw [C.ntLen] at h2
    omega
  · obtain ⟨⟨f', n', ho', hb⟩, -⟩ := returnedAsIs_inv h1
    rw [deref_val, hop] at ho'
    cases ho'
    have := (thunk_bifDirect hb).1
    omega
  · obtain ⟨em, l, hck⟩ := checkAt_of (progStruct_of_cut h) A C hlf hmf hlab (fun _ _ => excValue_call hop hv) h1
    refine ⟨?_, em, .inl ⟨q, l, rfl, hck⟩⟩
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
  · unfold mach_verify.segprod.tramp_checked at h1
    obtain ⟨b, hb, h1⟩ := (bind_eq_ok _ _ _).mp h1
    cases b with
    | true =>
      obtain ⟨f', _, _, _, _, _, hf', ho', -⟩ := trampShapeAt_inv hb
      rw [deref_val, hop] at ho'
      cases ho'
      exact ⟨hf', (A.mf g (List.getElem?_eq_some_iff.mp hmf).1).trans
        (Option.some.inj ((A.acc g (List.getElem?_eq_some_iff.mp hmf).1).mf.symm.trans hmf)),
        .inr ⟨q, alloc.vec.Vec.deref labels, r0, rfl, hb⟩⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      split at h1
      · obtain ⟨i, hi, h1⟩ := (bind_eq_ok _ _ _).mp h1
        obtain ⟨_, _, _, _, _, _, -, -, -, -, h3, -⟩ := trampShapeAt_inv h1
        have hi3 : i.val + 3 = q.val := by
          have e := UScalar.sub_equiv q 3#usize; rw [hi] at e; exact e.2.1.symm
        rw [hi3, deref_val, hop] at h3
        cases h3
      · simp at h1

/-- Convert `Slice.index_usize` on `Vec.deref` into `Vec.index`. -/
private theorem vecIdx_of_sliceIdx {α} (v : alloc.vec.Vec α) (i : Usize) (x : α)
    (h : Slice.index_usize (alloc.vec.Vec.deref v) i = ok x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
  rw [alloc.vec.Vec.index_slice_index]
  unfold alloc.vec.Vec.index_usize
  unfold Slice.index_usize at h
  have hv : (alloc.vec.Vec.deref v)[i]? = v[i.val]? := by
    change (alloc.vec.Vec.deref v).val[i.val]? = v.val[i.val]?
    rw [deref_val]
  rw [hv] at h
  exact h

/-- Extract list lookup from `Slice.index_usize`. -/
private theorem sliceIdx_get {α} (s : Slice α) (i : Usize) (x : α)
    (h : Slice.index_usize s i = ok x) :
    s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i y hy
    rw [Result.ok_injective h] at hy
    exact hy

/-- `prop_from_loop` stays in the rejecting state `4#u8`. -/
private theorem propFromLoop_four
    (p : mach_verify.segprod.Prod) (mf : BeamcCore.Mach.mach.PhysMachFunction) (k : Usize) (hp : Bool) :
    mach_verify.segprod.prop_from_loop p.ri.pool p.ri.falloc p.ri.args p.ri.rets p.ri.s0 p.ri.s1
      p.ri.sp p.ri.ctx p.ri.reds p.ri.heap p.ri.cret p.ri.fs0 p.ri.fs1 p.label_pos p.cut_of p.frame
      p.steps p.ends p.resolved p.resolver_pos p.last_callind p.exc_branches mf p.ri.cret 4#u8 k hp = ok 4#u8 := by
  unfold mach_verify.segprod.prop_from_loop
  rw [loop.eq_1]
  unfold mach_verify.segprod.prop_from_loop.body
  simp

/-- Skipping leading labels with `past_labels ops 0` reaches a non-label op; if it is not
`MovRI cret TERM_THE_NON_VALUE`, then `prop_from_loop` starting in state `0` cannot return `3`. -/
private theorem propFromLoop_ne_three_of_pastLabels
    (p : mach_verify.segprod.Prod) (mf : BeamcCore.Mach.mach.PhysMachFunction)
    {k m : Usize} {mo : beamc_core.mach.MachOp}
    (hm : mach_verify.segprod.past_labels (alloc.vec.Vec.deref mf.ops) 0#usize k = ok m)
    (hmlt : m.val < mf.ops.val.length)
    (hmo : mf.ops.val[m.val]? = some mo)
    (hnotmov : mach_verify.segprod.is_mov_value mo p.ri.cret abi.TERM_THE_NON_VALUE = ok false) :
    ∀ st, mach_verify.segprod.prop_from_loop p.ri.pool p.ri.falloc p.ri.args p.ri.rets p.ri.s0 p.ri.s1
      p.ri.sp p.ri.ctx p.ri.reds p.ri.heap p.ri.cret p.ri.fs0 p.ri.fs1 p.label_pos p.cut_of p.frame
      p.steps p.ends p.resolved p.resolver_pos p.last_callind p.exc_branches mf p.ri.cret 0#u8 k false = ok st →
      st ≠ 3#u8 := by
  intro st hp_st hst3
  subst hst3
  unfold mach_verify.segprod.past_labels mach_verify.segprod.past_labels_loop at hm
  have hne : m ≠ m := by
    refine BeamcProofs.Ssa.loop_ind
      (fun k1 => mach_verify.segprod.past_labels_loop.body (alloc.vec.Vec.deref mf.ops) 0#usize k1)
      (fun x : Usize => mf.ops.val.length - x.val)
      (fun x => mach_verify.segprod.prop_from_loop p.ri.pool p.ri.falloc p.ri.args p.ri.rets p.ri.s0 p.ri.s1
        p.ri.sp p.ri.ctx p.ri.reds p.ri.heap p.ri.cret p.ri.fs0 p.ri.fs1 p.label_pos p.cut_of p.frame
        p.steps p.ends p.resolved p.resolver_pos p.last_callind p.exc_branches mf p.ri.cret 0#u8 x false = ok 3#u8)
      (fun y => y ≠ m)
      ?_ k m hp_st hm
    intro x hst
    constructor
    · intro y hy rfl
      unfold mach_verify.segprod.past_labels_loop.body at hy
      dsimp only at hy
      split at hy
      · rename_i hlt_s
        obtain ⟨op, hop, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨b, hb, hy⟩ := (bind_eq_ok _ _ _).mp hy
        cases b with
        | true =>
          simp only [↓reduceIte] at hy
          obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          cases Result.ok_injective hy
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hy
          cases Result.ok_injective hy
          have hlt_x : x < alloc.vec.Vec.len mf.ops := by
            simpa [alloc.vec.Vec.len, deref_val] using hlt_s
          have hop' : mf.ops.val[x.val]? = some op := by
            have := sliceIdx_get _ _ _ hop
            simpa [deref_val] using this
          obtain rfl : mo = op := Option.some.inj (hmo.symm.trans hop')
          unfold mach_verify.segprod.prop_from_loop at hst
          rw [loop.eq_1] at hst
          obtain ⟨cf, hcf, hst⟩ := (bind_eq_ok _ _ _).mp hst
          unfold mach_verify.segprod.prop_from_loop.body at hcf
          simp only [show (0#u8 : U8) < 3#u8 by decide, ↓reduceIte, hlt_x] at hcf
          rw [vecIdx_of_sliceIdx mf.ops x mo hop, bind_ok] at hcf
          have hnotlab : ∀ lab, mo ≠ .Label lab := by
            intro lab hlab; subst hlab
            unfold mach_verify.segprod.is_plain_label at hb
            obtain ⟨u, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
            have : u ≥ 0#usize := by change (0#usize : Usize).val ≤ u.val; exact Nat.zero_le _
            simp [this] at hb
          have hstep4 : (do let i13 ← x + 1#usize; ok (ControlFlow.cont (4#u8, i13, false))) = ok cf → False := by
            intro hc
            obtain ⟨x', _, hc⟩ := (bind_eq_ok _ _ _).mp hc
            have hcf_eq := Result.ok_injective hc
            subst hcf_eq
            have h4 := propFromLoop_four p mf x' false
            cases Result.ok_injective (hst.symm.trans h4)
          cases mo with
          | Label lab => exact absurd rfl (hnotlab lab)
          | MovRI dst imm =>
            have hbad : ¬ (dst = p.ri.cret ∧ imm = abi.TERM_THE_NON_VALUE) := by
              intro ⟨hd, hi⟩; subst hd; subst hi
              simp [mach_verify.segprod.is_mov_value] at hnotmov
            simp only [↓reduceIte] at hcf
            by_cases hd : dst = p.ri.cret
            · have hi : imm ≠ abi.TERM_THE_NON_VALUE := fun hi => hbad ⟨hd, hi⟩
              simp only [hd, ↓reduceIte, hi, bind_ok] at hcf
              exact hstep4 hcf
            · simp only [hd, ↓reduceIte, bind_ok] at hcf
              exact hstep4 hcf
          | Jmp _ =>
            obtain ⟨⟨st1, x2, hp1⟩, hpair, hcf⟩ := (bind_eq_ok _ _ _).mp hcf
            obtain ⟨_, -, hpair⟩ := (bind_eq_ok _ _ _).mp hpair
            obtain ⟨_, -, hpair⟩ := (bind_eq_ok _ _ _).mp hpair
            simp only [Bool.false_eq_true, ↓reduceIte,
              show ¬ ((0#u8 : U8) > 0#u8) by decide] at hpair
            cases Result.ok_injective hpair
            exact hstep4 hcf
          | FrameExit _ =>
            simp only [show (0#u8 : U8) ≠ 1#u8 by decide, ↓reduceIte, bind_ok] at hcf
            exact hstep4 hcf
          | Ret =>
            simp only [show (0#u8 : U8) ≠ 2#u8 by decide, ↓reduceIte, bind_ok] at hcf
            exact hstep4 hcf
          | _ =>
            simp only [bind_ok] at hcf
            exact hstep4 hcf
      · rename_i hge_s
        cases Result.ok_injective hy
        exact absurd hmlt (by simpa [deref_val] using hge_s)
    · intro x' hx
      unfold mach_verify.segprod.past_labels_loop.body at hx
      dsimp only at hx
      split at hx
      · rename_i hlt_s
        obtain ⟨op, hop, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
        cases b with
        | false => simp at hx
        | true =>
          simp only [↓reduceIte] at hx
          obtain ⟨x1, hx1, hx⟩ := (bind_eq_ok _ _ _).mp hx
          cases Result.ok_injective hx
          have hlab : ∃ lab, op = .Label lab := by
            cases op <;> simp [mach_verify.segprod.is_plain_label] at hb
            exact ⟨_, rfl⟩
          obtain ⟨lab, rfl⟩ := hlab
          have hlt_x : x < alloc.vec.Vec.len mf.ops := by
            simpa [alloc.vec.Vec.len, deref_val] using hlt_s
          unfold mach_verify.segprod.prop_from_loop at hst
          rw [loop.eq_1] at hst
          obtain ⟨cf, hcf, hst⟩ := (bind_eq_ok _ _ _).mp hst
          unfold mach_verify.segprod.prop_from_loop.body at hcf
          simp only [show (0#u8 : U8) < 3#u8 by decide, ↓reduceIte, hlt_x] at hcf
          rw [vecIdx_of_sliceIdx mf.ops x (.Label lab) hop, bind_ok] at hcf
          obtain ⟨⟨st1, x2, hp1⟩, hpair, hcf⟩ := (bind_eq_ok _ _ _).mp hcf
          obtain ⟨ci, _, hpair⟩ := (bind_eq_ok _ _ _).mp hpair
          by_cases hcut : (ci != opt_verify.seg.NONE) = true
          · rw [if_pos hcut] at hpair
            simp only [bind_ok] at hpair
            have hpeq := Result.ok_injective hpair
            cases hpeq
            obtain ⟨x3, _, hcf⟩ := (bind_eq_ok _ _ _).mp hcf
            have hcf_eq := Result.ok_injective hcf
            subst hcf_eq
            have h4 := propFromLoop_four p mf x3 false
            cases Result.ok_injective (hst.symm.trans h4)
          · rw [if_neg hcut] at hpair
            simp only [bind_ok] at hpair
            have hpeq := Result.ok_injective hpair
            cases hpeq
            change (do let i13 ← x + 1#usize; ok (ControlFlow.cont (0#u8, i13, false))) = ok cf at hcf
            rw [hx1] at hcf
            simp only [bind_ok] at hcf
            have hcf_eq := Result.ok_injective hcf
            subst hcf_eq
            refine ⟨hst, ?_⟩
            have h1v : (1#usize : Usize).val = 1 := rfl
            have hxlt : x.val < mf.ops.val.length := by simpa [alloc.vec.Vec.len] using hlt_x
            obtain ⟨x1', hx1', hv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1 (Usize.add_spec (x := x) (y := 1#usize)
              (by have := mf.ops.property; omega))
            have : x'.val = x.val + 1 := by
              rw [Result.ok_injective (hx1.symm.trans hx1')]; simpa [h1v] using hv
            omega
      · simp at hx
  exact hne rfl

/-- On Linux x86-64, `not_prop = ok true` implies `prop_block ≠ ok true` when `label_pos` agrees with `labels`. -/
private theorem propBlock_ne_of_notProp {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {labels : Slice Usize} {l : U32}
    (hnp : mach_verify.segprod.not_prop (alloc.vec.Vec.deref mf.ops) labels p.ri.cret l = ok true)
    (hpos : ∀ (x : Usize), labels.val[l.val]? = some x → p.label_pos.val[l.val]? = some x) :
    mach_verify.segprod.prop_block p mf l ≠ ok true := by
  intro hp
  unfold mach_verify.segprod.not_prop at hnp
  obtain ⟨i0, hi0, hnp⟩ := (bind_eq_ok _ _ _).mp hnp
  by_cases hge0 : i0 ≥ Slice.len labels
  · rw [if_pos hge0] at hnp; simp at hnp
  rw [if_neg hge0] at hnp
  obtain ⟨i2, hi2, hnp⟩ := (bind_eq_ok _ _ _).mp hnp
  obtain ⟨i3, hi3, hnp⟩ := (bind_eq_ok _ _ _).mp hnp
  dsimp only at hnp
  split at hnp
  · simp at hnp
  obtain ⟨i5, hi5, hnp⟩ := (bind_eq_ok _ _ _).mp hnp
  obtain ⟨i6, hi6, hnp⟩ := (bind_eq_ok _ _ _).mp hnp
  obtain ⟨i7, hi7, hnp⟩ := (bind_eq_ok _ _ _).mp hnp
  obtain ⟨m, hm, hnp⟩ := (bind_eq_ok _ _ _).mp hnp
  split at hnp
  · simp at hnp
  rename_i hmlt_s
  obtain ⟨mo, hmo, hnp⟩ := (bind_eq_ok _ _ _).mp hnp
  obtain ⟨b, hb, hnp⟩ := (bind_eq_ok _ _ _).mp hnp
  have hbf : b = false := by
    cases b <;> simp at hnp ⊢
  subst hbf
  have ei2 : i2.val = l.val := by
    have e := Result.ok_injective (show lift (UScalar.cast .Usize l) = ok i2 from hi2)
    rw [← e, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)]
  have ei5 : i5 = i2 := Result.ok_injective (hi5.symm.trans hi2)
  rw [ei5] at hi6
  have ei6 : i6 = i3 := Result.ok_injective (hi6.symm.trans hi3)
  have hlpos : p.label_pos.val[l.val]? = some i6 := by
    apply hpos
    have hget := sliceIdx_get labels i2 i6 hi6
    rwa [ei2] at hget
  unfold mach_verify.segprod.prop_block at hp
  obtain ⟨j0, hj0, hp⟩ := (bind_eq_ok _ _ _).mp hp
  have ej0 : j0.val = l.val := by
    have e := Result.ok_injective (show lift (UScalar.cast .Usize l) = ok j0 from hj0)
    rw [← e, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)]
  obtain ⟨at_, hat, hp⟩ := (bind_eq_ok _ _ _).mp hp
  have hat_eq : at_ = i6 := by
    split at hat
    · obtain ⟨j2, hj2, hat⟩ := (bind_eq_ok _ _ _).mp hat
      have ej2 : j2.val = l.val := by
        have e := Result.ok_injective (show lift (UScalar.cast .Usize l) = ok j2 from hj2)
        rw [← e, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)]
      obtain ⟨lt, eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hat
      have e : p.label_pos.val[l.val]? = some at_ := by rw [← ej2, List.getElem?_eq_getElem lt, eq]
      rw [hlpos] at e; exact (Option.some.inj e).symm
    · rename_i hge
      exfalso
      have hlt := (List.getElem?_eq_some_iff.mp hlpos).1
      exact hge (by change j0.val < p.label_pos.val.length; rw [ej0]; exact hlt)
  subst hat_eq
  split at hp
  · simp at hp
  obtain ⟨j1, hj1, hp⟩ := (bind_eq_ok _ _ _).mp hp
  have ej1 : j1 = i7 := Result.ok_injective (hj1.symm.trans hi7)
  subst ej1
  unfold mach_verify.segprod.prop_from at hp
  obtain ⟨st, hst, hp⟩ := (bind_eq_ok _ _ _).mp hp
  have hst3 : st = 3#u8 := by
    by_cases h : st = 3#u8 <;> simp_all
  have hmlt : m.val < mf.ops.val.length := by
    have : ¬ (m.val ≥ mf.ops.val.length) := by simpa [deref_val] using hmlt_s
    omega
  have hmo' : mf.ops.val[m.val]? = some mo := by
    have := sliceIdx_get _ _ _ hmo
    simpa [deref_val] using this
  exact propFromLoop_ne_three_of_pastLabels p mf hm hmlt hmo' hb st hst hst3

/-- On Linux x86-64, `calls_checked`'s `r0` equals `cret` (`0#u8`). -/
private theorem r0_eq_cret_x86 {ri : beamc_core.mach.RegInfo}
    (hri : BeamcCore.CertCheck.mach.reg_info .LinuxX86_64 = ok ri) :
    ri.rets.val[0]? = some ri.cret := by
  unfold BeamcCore.CertCheck.mach.reg_info at hri
  cases Result.ok_injective hri
  simp [beamc_core.mach.X86_REGS, beamc_core.mach.X86_RETS]

/-- **A `CallInd` has the producer's check**, against the non-value, or a local handler check
(`LocalCheck` arm 2: Option B cold trampoline). -/
theorem ind_checked (h : certcheck_mach.path_check.check_program_cut low .LinuxX86_64 mach' certs =
      ok (k, opt_verify.VALID)) (A : ProgData low mach' certs sigs E p t D W)
    (C : CallProp low .LinuxX86_64 mach' nt cret) {g : Nat} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (hmf : mach'.functions.val[g]? = some mf) {j : Nat} {r : U8} {n : U32}
    (hop : mf.ops.val[j]? = some (.CallInd r n)) :
    (W g).mf = mf ∧ ((BeamcProofs.RouteB.Checker.CutUnwind.LocalCheck (wprog E p t mach'.functions.val.length D W rd) g j ∧
        ∃ f' n', mf.ops.val[j - 3]? = some (.CallFunc f' n') ∧
          mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f' ∧
          ∃ l_rerr, mf.ops.val[j - 1]? = some (.Jcc .Eq l_rerr) ∧
            mach_verify.segprod.prop_block (W g).p0 (W g).mf l_rerr ≠ ok true) ∨
      ∃ (q : Usize) (l : U32), q.val = j ∧ CheckAt (W g).p0 (W g).mf q l) := by
  obtain ⟨lf, mf', labels, _, _, r0, hr0_of, hlf, hmf', hlab, hall⟩ := C.checked g (List.getElem?_eq_some_iff.mp hmf).1
  obtain rfl : mf = mf' := Option.some.inj (hmf.symm.trans hmf')
  obtain ⟨q, rfl, hq⟩ := hall j (List.getElem?_eq_some_iff.mp hop).1
  have em : (W g).mf = mf := (A.mf g (List.getElem?_eq_some_iff.mp hmf).1).trans
    (Option.some.inj ((A.acc g (List.getElem?_eq_some_iff.mp hmf).1).mf.symm.trans hmf))
  rcases indirect_inv hq hop (.inl ⟨r, n, rfl⟩) with ⟨v, hv, h1⟩ | htr
  · obtain ⟨em', l, hck⟩ := checkAt_of (progStruct_of_cut h) A C hlf hmf hlab
      (fun _ last => excValue_ind hop hv (last r n hop)) h1
    exact ⟨em', .inr ⟨q, l, rfl, hck⟩⟩
  · -- Option B cold trampoline: `q` is at `pos + 3`, `q + 1` is `Label l_chk`, followed by `CmpRI r0, TNV; Jcc Eq, target`
    have htr_pos : ∃ pos : Usize, pos.val + 3 = q.val ∧
        mach_verify.segprod.tramp_shape_at (alloc.vec.Vec.deref mf.ops) (alloc.vec.Vec.deref labels) r0 cret pos = ok true := by
      unfold mach_verify.segprod.tramp_checked at htr
      obtain ⟨b, hb, htr⟩ := (bind_eq_ok _ _ _).mp htr
      cases b with
      | true =>
        obtain ⟨_, _, _, _, _, _, -, h0, -⟩ := trampShapeAt_inv hb
        rw [deref_val, hop] at h0; cases h0
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at htr
        split at htr
        · obtain ⟨i, hi, htr⟩ := (bind_eq_ok _ _ _).mp htr
          exact ⟨i, by have e := UScalar.sub_equiv q 3#usize; rw [hi] at e; exact e.2.1.symm, htr⟩
        · simp at htr
    obtain ⟨pos, hpos, hsh⟩ := htr_pos
    obtain ⟨f', n', _, l_rerr, l_chk, target, hf', h0, -, h2_rerr, h3, h4, ⟨op5, h5, hcmp⟩, h6, hnp⟩ := trampShapeAt_inv hsh
    rw [deref_val] at h0 h2_rerr h3 h4 h5 h6
    have hg := (List.getElem?_eq_some_iff.mp hmf).1
    have hrerr_not_prop : mach_verify.segprod.prop_block (W g).p0 (W g).mf l_rerr ≠ ok true := by
      intro hpb
      have hsh_rerr := trampShapeAt_rerr hsh (by rwa [deref_val]) (by rwa [deref_val])
      rw [deref_val] at hsh_rerr
      obtain ⟨atPos, hatPos, hlt_at, ⟨op7, hop7, hmov7⟩, hjmp7⟩ := hsh_rerr
      rw [em] at hpb
      obtain ⟨lp, hlp, -, hblk⟩ := BeamcProofs.CertCheck.SegprodSound.prop_block_spec hpb
      have X := A.calls g hg
      have heq_lab := BeamcProofs.RouteB.Checker.LabelTables.labelPos_of_scan (em.symm ▸ hlab) X.scan
      have hlp_eq : lp = atPos := Option.some.inj (hlp.symm.trans (heq_lab l_rerr atPos hatPos))
      rw [hlp_eq] at hblk
      have hmov7_not_label : ∀ x, op7 ≠ .Label x := by
        intro x hx; subst hx; simp [mach_verify.segprod.is_mov_value] at hmov7
      have hcmp5_not_label : ∀ x, op5 ≠ .Label x := by
        intro x hx; subst hx; simp [mach_verify.segprod.is_cmp_value] at hcmp
      have hcmp5_not_ret : op5 ≠ .Ret := by
        intro hx; subst hx; simp [mach_verify.segprod.is_cmp_value] at hcmp
      have hcmp5_not_fe : ∀ f, op5 ≠ .FrameExit f := by
        intro f hx; subst hx; simp [mach_verify.segprod.is_cmp_value] at hcmp
      have hcmp5_not_jmp : ∀ l, op5 ≠ .Jmp l := by
        intro l hx; subst hx; simp [mach_verify.segprod.is_cmp_value] at hcmp
      obtain ⟨i0, i2, hi0, hmov0, hncl0, hret2, hcases⟩ := hblk
      have hi0_eq : i0 = atPos.val + 1 := by
        by_contra hne
        have hlt : atPos.val + 1 < i0 := by omega
        obtain ⟨x, hx, -⟩ := hncl0 _ hlt (by omega)
        rw [hop7] at hx; exact hmov7_not_label x (Option.some.inj hx)
      rw [hi0_eq] at hcases
      have ncl_no_jmp : ∀ {a b}, BeamcProofs.CertCheck.SegprodSound.NCL (W g).p0 mf a b →
          a < atPos.val + 2 → atPos.val + 2 < b → False := by
        intro a b hn ha hb
        obtain ⟨x, hx, -⟩ := hn _ ha hb
        rw [hjmp7] at hx; cases hx
      have ncl_no_cmp5 : ∀ {a b}, BeamcProofs.CertCheck.SegprodSound.NCL (W g).p0 mf a b →
          a < pos.val + 5 → pos.val + 5 < b → False := by
        intro a b hn ha hb
        obtain ⟨x, hx, -⟩ := hn _ ha hb
        rw [h5] at hx; exact hcmp5_not_label x (Option.some.inj hx)
      have hchk_pos : ∀ {tgt : Usize}, (W g).p0.label_pos.val[l_chk.val]? = some tgt →
          tgt ≠ mach_verify.segprod.NOPOS → tgt.val = pos.val + 4 := by
        intro tgt htgt hnp
        obtain ⟨below, uniq⟩ := labels_of (progStruct_of_cut h) hmf
        have hlp_ok := BeamcProofs.CertCheck.SegprodTrace.labelPosOK_of_lp
          (lp_of (A.acc g hg) (A.calls g hg)) below l_chk
        have h1 : BeamcProofs.CertCheck.SegprodTrace.LabelAt mf.ops.val l_chk tgt.val := by
          have := hlp_ok (by
            unfold BeamcProofs.CertCheck.SegprodTrace.labelAt
            rw [htgt]
            exact fun e => hnp (UScalar.eq_of_val_eq e)) ⟨pos.val + 4, h4⟩
          simpa [BeamcProofs.CertCheck.SegprodTrace.labelAt, htgt] using this
        exact uniq l_chk tgt.val (pos.val + 4) h1 h4
      have seg_false : ∀ {b hp}, BeamcProofs.CertCheck.SegprodSound.PropSeg (W g).p0 mf (atPos.val + 1) b hp →
          b ≤ atPos.val + 2 ∨ (hp = true ∧ b = pos.val + 5) := by
        intro b hp hs
        cases hp with
        | false =>
          dsimp only [BeamcProofs.CertCheck.SegprodSound.PropSeg] at hs
          by_cases hle : b ≤ atPos.val + 2
          · exact .inl hle
          · exact (ncl_no_jmp hs.2 (by omega) (by omega)).elim
        | true =>
          dsimp only [BeamcProofs.CertCheck.SegprodSound.PropSeg] at hs
          obtain ⟨j0, l0, tgt0, ha, -, hjp0, hlp0, hnp0, -, -, hle, n1, n2⟩ := hs
          have hj0 : j0 = atPos.val + 2 := by
            by_contra hne
            have : atPos.val + 2 < j0 := by omega
            exact ncl_no_jmp n1 (by omega) this
          subst hj0
          rw [hjmp7] at hjp0; cases hjp0
          have ht0 := hchk_pos hlp0 hnp0
          by_cases hle5 : b ≤ pos.val + 5
          · exact .inr ⟨rfl, by omega⟩
          · exact (ncl_no_cmp5 n2 (by omega) (by omega)).elim
      rcases hcases with ⟨-, hp, hs⟩ | ⟨f, i1, h1', h2', -, h12, hfe1, hs1, hs2⟩
      · rcases seg_false hs with hle | ⟨-, heq⟩
        · have : i2 = atPos.val + 2 := by omega
          rw [this, hjmp7] at hret2; cases hret2
        · rw [heq, h5] at hret2; exact hcmp5_not_ret (Option.some.inj hret2)
      · rcases seg_false hs1 with hle | ⟨hh1, heq⟩
        · have : i1 = atPos.val + 2 := by omega
          rw [this, hjmp7] at hfe1; cases hfe1
        · rw [heq, h5] at hfe1; exact hcmp5_not_fe f (Option.some.inj hfe1)
    have hg := (List.getElem?_eq_some_iff.mp hmf).1
    obtain ⟨ri, hri, hcret_eq⟩ := C.reg
    have hcret_val : (W g).p0.ri.cret = cret := by
      obtain ⟨ri', hri', hregs⟩ := (A.calls g hg).ri
      cases Result.ok_injective (hri'.symm.trans hri)
      rw [regsOf_cret hregs, hcret_eq]
    have hq1_ok : q.val + 1 ≤ Usize.max := by
      have hlt6 := (List.getElem?_eq_some_iff.mp h6).1
      have hmax := mf.ops.property
      omega
    have hq3_ok : q.val + 3 < mf.ops.val.length := by
      have hlt6 := (List.getElem?_eq_some_iff.mp h6).1
      omega
    have hri_x86 : BeamcCore.CertCheck.mach.reg_info .LinuxX86_64 = ok beamc_core.mach.X86_REGS := rfl
    have hcret_zero : cret = 0#u8 := by
      cases Result.ok_injective (hri.symm.trans hri_x86)
      exact hcret_eq.symm.trans (by simp [beamc_core.mach.X86_REGS])
    have hpos_tbl : ∀ (x : Usize), (alloc.vec.Vec.deref labels).val[target.val]? = some x →
        (W g).p0.label_pos.val[target.val]? = some x := fun x hx => by
      have X := A.calls g hg
      have heq_lab := BeamcProofs.RouteB.Checker.LabelTables.labelPos_of_scan (em.symm ▸ hlab) X.scan
      rw [deref_val] at hx
      exact heq_lab target x hx
    have add_ex' : ∀ (a b : Usize), a.val + b.val ≤ Usize.max →
        ∃ c : Usize, a + b = ok c ∧ c.val = a.val + b.val := fun a b hab => by
      obtain ⟨c, hc, hv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1 (Usize.add_spec hab)
      exact ⟨c, hc, by simpa using hv⟩
    have hq3_max : q.val + 3 ≤ Usize.max :=
      Nat.le_trans (Nat.le_of_lt hq3_ok) mf.ops.property
    obtain ⟨q1, -, hq1v⟩ := add_ex' q 1#usize (by have : (1#usize : Usize).val = 1 := rfl; omega)
    have hq1v' : q1.val = q.val + 1 := hq1v
    obtain ⟨q2, hi1, hq2v⟩ := add_ex' q1 1#usize (by rw [hq1v']; have : (1#usize : Usize).val = 1 := rfl; omega)
    obtain ⟨q3, hi2, hq3v⟩ := add_ex' q1 2#usize (by rw [hq1v']; have : (2#usize : Usize).val = 2 := rfl; omega)
    have hq2v' : q2.val = q.val + 2 := by rw [hq2v, hq1v]; rfl
    have hq3v' : q3.val = q.val + 3 := by rw [hq3v, hq1v]; rfl
    refine ⟨em, .inl ⟨.inr ⟨r, n, l_chk, q1, target,
      by change (W g).mf.ops.val[q.val]? = some (.CallInd r n); rw [em]; exact hop,
      by change (W g).mf.ops.val[q.val + 1]? = some (.Label l_chk); rw [em, show q.val + 1 = pos.val + 4 by omega]; exact h4,
      hq1v', ?_,
      by change (W g).mf.ops.val[q.val + 3]? = some (.Jcc .Eq target); rw [em, show q.val + 3 = pos.val + 6 by omega]; exact h6, ?_⟩,
      f', n', by rw [show q.val - 3 = pos.val by omega]; exact h0, hf',
      l_rerr, by rw [show q.val - 1 = pos.val + 2 by omega]; exact h2_rerr, hrerr_not_prop⟩⟩
    · change mach_verify.segprod.own_check_at (alloc.vec.Vec.deref (W g).mf.ops) (W g).p0.ri.cret q1 = ok true
      rw [em, hcret_val]
      unfold mach_verify.segprod.own_check_at
      have hlt_len : ¬ q3 ≥ Slice.len (alloc.vec.Vec.deref mf.ops) := by
        intro hge
        have : q3.val ≥ mf.ops.val.length := by
          simpa [deref_val] using hge
        rw [hq3v'] at this
        omega
      simp only [hi2, bind_ok, hlt_len, ↓reduceIte, hi1]
      have hs5 : Slice.index_usize (alloc.vec.Vec.deref mf.ops) q2 = ok op5 := by
        unfold Slice.index_usize
        rw [show (alloc.vec.Vec.deref mf.ops)[q2]? = mf.ops.val[q.val + 2]? by
          rw [show (alloc.vec.Vec.deref mf.ops)[q2]? =
            (alloc.vec.Vec.deref mf.ops).val[q2.val]? from rfl,
            deref_val, hq2v']]
        rw [show q.val + 2 = pos.val + 5 by omega, h5]
      have hs6 : Slice.index_usize (alloc.vec.Vec.deref mf.ops) q3 = ok (.Jcc .Eq target) := by
        unfold Slice.index_usize
        rw [show (alloc.vec.Vec.deref mf.ops)[q3]? = mf.ops.val[q.val + 3]? by
          rw [show (alloc.vec.Vec.deref mf.ops)[q3]? =
            (alloc.vec.Vec.deref mf.ops).val[q3.val]? from rfl,
            deref_val, hq3v']]
        rw [show q.val + 3 = pos.val + 6 by omega, h6]
      simp only [hs5, hs6, bind_ok]
      -- `r0 = cret = 0#u8`: on x86-64 both are 0
      have hr0_eq : r0 = cret := by
        have h1 := hr0_of ri hri
        have h2 := r0_eq_cret_x86 hri
        rw [h2] at h1
        exact (Option.some.inj h1).symm.trans hcret_eq
      rw [← hr0_eq, hcmp]
      simp only [bind_ok, ↓reduceIte]
      have hne_tgt : target ≠ opt_verify.seg.NONE := by
        intro hnone
        have hsm := BeamcProofs.RouteB.Checker.LabelTables.labelTable_small hlab
        unfold mach_verify.segprod.not_prop at hnp
        rw [hnone] at hnp
        obtain ⟨j, hj, hnp⟩ := (bind_eq_ok _ _ _).mp hnp
        have ej : j.val = opt_verify.seg.NONE.val := by
          have e := Result.ok_injective (show lift (UScalar.cast .Usize opt_verify.seg.NONE) = ok j from hj)
          rw [← e, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)]
        rw [if_pos (by change (alloc.vec.Vec.deref labels).val.length ≤ j.val; rw [deref_val, ej]; exact hsm)] at hnp
        cases Result.ok_injective hnp
      have hcond_eq : mach.Cond.Insts.CoreCmpPartialEqCond.eq beamc_core.mach.Cond.Eq beamc_core.mach.Cond.Eq = ok true := by
        simp [mach.Cond.Insts.CoreCmpPartialEqCond.eq]
      simp [mach_verify.segprod.eq_target, hcond_eq, bind_ok]
      simpa [opt_verify.seg.NONE] using hne_tgt
    · change mach_verify.segprod.prop_block (W g).p0 (W g).mf target ≠ ok true
      rw [em]
      exact propBlock_ne_of_notProp (by rwa [hcret_val]) hpos_tbl

/-- **A dynamic apply's resolver has the producer's check**, where a `CallInd` follows (`up`). -/
theorem applyMfa_checked (h : certcheck_mach.path_check.check_program_cut low .LinuxX86_64 mach' certs =
      ok (k, opt_verify.VALID)) (A : ProgData low mach' certs sigs E p t D W)
    (C : CallProp low .LinuxX86_64 mach' nt cret) {g : Nat} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (hmf : mach'.functions.val[g]? = some mf) {j : Nat} {op : beamc_core.mach.MachOp} (hop : mf.ops.val[j]? = some op)
    (hres : (∃ n, op = .CallRt .ApplyMfa n) ∨ ∃ n, op = .CallRt .ApplyFun n)
    (up : ∃ (j : Nat) (op : beamc_core.mach.MachOp), mf.ops.val[j]? = some op ∧ FrameScan.UpOp op) :
    (W g).mf = mf ∧ ∃ (q : Usize) (l : U32), q.val = j ∧ CheckAt (W g).p0 (W g).mf q l := by
  obtain ⟨lf, mf', labels, _, _, r0, hr0_of, hlf, hmf', hlab, hall⟩ := C.checked g (List.getElem?_eq_some_iff.mp hmf).1
  obtain rfl : mf = mf' := Option.some.inj (hmf.symm.trans hmf')
  obtain ⟨q, rfl, hq⟩ := hall j (List.getElem?_eq_some_iff.mp hop).1
  rcases indirect_inv hq hop (.inr hres) with ⟨v, hv, h1⟩ | htr
  · obtain rfl : (0#u64 : U64) = v := by
      unfold mach_verify.segprod.exc_value at hv
      rcases hres with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact Option.some.inj (Result.ok_injective hv)
    obtain ⟨em, l, hck⟩ := checkAt_of (progStruct_of_cut h) A C hlf hmf hlab
      (fun _ _ => ResolverOp.exc_resolver hop (.inr hres)) h1
    exact ⟨em, q, l, rfl, hck⟩
  · exfalso
    unfold mach_verify.segprod.tramp_checked at htr
    obtain ⟨b, hb, htr⟩ := (bind_eq_ok _ _ _).mp htr
    cases b with
    | true =>
      obtain ⟨_, _, _, _, _, _, -, h0, -⟩ := trampShapeAt_inv hb
      rw [deref_val, hop] at h0
      rcases hres with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases h0
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at htr
      split at htr
      · obtain ⟨i, hi, htr⟩ := (bind_eq_ok _ _ _).mp htr
        obtain ⟨_, _, _, _, _, _, -, -, -, -, h3, -⟩ := trampShapeAt_inv htr
        have hi3 : i.val + 3 = q.val := by
          have e := UScalar.sub_equiv q 3#usize; rw [hi] at e; exact e.2.1.symm
        rw [hi3, deref_val, hop] at h3
        rcases hres with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases h3
      · simp at htr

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
        BeamcProofs.RouteB.Checker.CutUnwind.LocalCheck (wprog E p t mach'.functions.val.length D W rd) g pc ∨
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
      (fun f hf => by
        rw [thunk]
        have := BeamcProofs.RouteB.Checker.EventAt.packed_val hf
        unfold reservedThunk
        have : f.val = 2 ^ 32 - 4 := by omega
        simp [this])
      (fun g lf mf labels q f n v hlf hmf hl ho hv hc => by
        obtain ⟨-, l, hck⟩ := checkAt_of st A C hlf hmf hl (fun _ _ => excValue_call ho hv) hc
        exact ⟨q, l, rfl, hck⟩)
      g pc f sf hop ht with h1 | h1 | ⟨mf, labels, q, hmf, hl, hq, ho⟩
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr ⟨mf, labels, q, hmf, hl, hq, cret, ho⟩)
  · obtain ⟨mf, hmf, ho⟩ := codeOf L g pc _ hop
    obtain ⟨em_ind, hind⟩ := ind_checked (rd := rd) h A C hmf ho
    rcases hind with ⟨hlc, -⟩ | ⟨q_ind, l_ind, hq_ind, hck_ind⟩
    · exact .inl hlc
    right
    obtain ⟨hr, j, rfl, R⟩ := st.callInd (progIn_of L) g mf.ops.val pc r sf (ops_of L hmf) ho
    obtain ⟨op, o0, hres, em, q, l, rfl, hb, o2, -⟩ : ∃ op, mf.ops.val[j]? = some op ∧
        BeamcProofs.RouteB.E2.ResOp op ∧ (W g).mf = mf ∧
        ∃ (q : Usize) (l : U32), q.val = j ∧ CheckAt (W g).p0 (W g).mf q l := by
      rcases R.call with ⟨f, n, o0, hf⟩ | ⟨n, o0⟩ | ⟨n, o0⟩
      · obtain ⟨hth, em', hK⟩ := resolver_checked h A C hmf o0 hf
        rcases hK with K | ⟨q0, labels, r0, hq0, hsh⟩
        · exact ⟨_, o0, .inl ⟨f, n, hth, rfl⟩, em', K⟩
        · obtain ⟨_, _, _, _, l_chk, -, -, -, -, -, h3, h4, -⟩ := trampShapeAt_inv hsh
          rw [deref_val] at h3 h4
          obtain ⟨_, -, o_cmp_ind, -⟩ := hck_ind.cmp
          have : q_ind.val + 1 = q0.val + 4 := by omega
          rw [this, em_ind, h4] at o_cmp_ind
          cases o_cmp_ind
      · exact ⟨_, o0, .inr (.inl ⟨n, rfl⟩),
          applyMfa_checked h A C hmf o0 (.inl ⟨n, rfl⟩) ⟨_, _, ho, .inr ⟨r, sf, rfl⟩⟩⟩
      · exact ⟨_, o0, .inr (.inr ⟨n, rfl⟩),
          applyMfa_checked h A C hmf o0 (.inr ⟨n, rfl⟩) ⟨_, _, ho, .inr ⟨r, sf, rfl⟩⟩⟩
    have hc : (W g).p0.ri.cret = 0#u8 := UScalar.eq_of_val_eq ((A.cret g).trans rfl)
    refine ⟨q, op, rfl, hres, ?_, ?_⟩
    · show E.prog.opAt g q.val = _
      simp [MachEv.Prog.opAt, ops_of L hmf, o0]
    · obtain ⟨_, _, o_cmp_ind, -⟩ := hck_ind.cmp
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
