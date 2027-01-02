import BeamcProofs.RouteB.Checker.CallChecks
import BeamcProofs.RouteB.Checker.RetSiteOf
import BeamcProofs.RouteB.Checker.CheckFollows
import BeamcProofs.RouteB.Checker.FrameScan
import BeamcProofs.RouteB.Checker.LabelTables
import BeamcProofs.Top.CutCallProp

/-!
# The premises `nt` and `site` of `CallChecks.stackOk_run`, from an accepted CUT build (P4)

`CutCallProp.CallProp` is what `cut_calls` accepting says of the program's calls. `NT` is the set of functions with
their bit in its `nt`:

* `ntSet_of`: `NT` is closed (`CallChecks.NtSet`), from `CallProp.closed`;
* `site_of`: a call of a compiled function goes to a function of `NT` or has the check after it, from
  `CallProp.checked`. The third way to pass, a builtin's answer returned as it is, is a thunk's;
* `checkAt_of_scan`: the check is one the producer folds (`RetSiteOf.CheckAt`); `resolver_call_of`: a resolver's
  ops with that check are the producer's resolver call.

`Top/CutCallNt.lean` has them of an accepted program.

Named premises: `code`, `P`'s machine code is the program's; `free`, a function's index is no thunk id; `hbif`,
`call_bif_direct`'s id is one; `chk`, an accepted `check_follows` is a `Ck` (`checkAt_of_follows`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Checker.NtOfCallProp

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.CallChecks
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CheckFollows (check_of_follows)
open BeamcProofs.RouteB.Checker.RetSiteOf (CheckAt)
open BeamcProofs.Top.CutCallProp

variable {World : Type} {P : WProg World} {low : BeamcCore.Mach.lower_rt.LowProgram} {target : BeamcCore.Opt.Target}
  {prog : BeamcCore.Mach.mach.PhysMachProgram} {nt : Slice Bool} {cret : Std.U8}

/-- The functions with their bit in `nt`. -/
def NtIn (nt : Slice Bool) (g : Nat) : Prop := nt.val[g]? = some true

/-- `P`'s machine code is `prog`'s. -/
def CodeOf (P : WProg World) (prog : BeamcCore.Mach.mach.PhysMachProgram) : Prop :=
  ∀ g pc op, P.prog.opAt g pc = some op →
    ∃ mf, prog.functions.val[g]? = some mf ∧ mf.ops.val[pc]? = some op

/-- **`NT` is closed on the machine code.** -/
theorem ntSet_of (C : CallProp low target prog nt cret) (code : CodeOf P prog)
    (free : ∀ f, f < prog.functions.val.length → P.tbl.thunkOf f = none) : NtSet P (NtIn nt) := by
  have callee : ∀ f : Std.U32, nt.val[f.val]? = some true → P.tbl.thunkOf f.val = none ∧ NtIn nt f.val :=
    fun f h => ⟨free _ (C.ntLen ▸ (List.getElem?_eq_some_iff.mp h).1), h⟩
  intro g hg pc op hop
  obtain ⟨mf, hmf, ho⟩ := code g pc op hop
  obtain ⟨h1, h2, h3, h4, h5⟩ := quietOp_inv (C.closed g mf hmf hg pc op ho)
  cases op with
  | CallFunc f n => exact callee f (h1 f n rfl)
  | TailJmpFunc f => exact callee f (h2 f rfl)
  | CallRt s n => rcases rtQuiet_inv (h3 s n rfl) with rfl | rfl | rfl | rfl | rfl <;> trivial
  | CallInd r n => exact absurd rfl (h4 r n)
  | TailJmpInd r => exact absurd rfl (h5 r)
  | _ => trivial

/-- **A call of a compiled function has its check, or its callee is in `NT`.** -/
theorem site_of {Ck : Nat → Nat → Prop} (C : CallProp low target prog nt cret) (code : CodeOf P prog)
    (hbif : ∀ f, mach_verify.segprod.THUNK_CALL_BIF_DIRECT = ok f → P.tbl.thunkOf f.val ≠ none)
    (hpacked : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val ≠ none)
    (chk : ∀ g lf mf labels (k : Std.Usize) f n v, low.functions.val[g]? = some lf →
      prog.functions.val[g]? = some mf →
      mach_verify.segprod.label_table (alloc.vec.Vec.deref mf.ops) (UScalar.cast .Usize mf.num_labels) = ok labels →
      mf.ops.val[k.val]? = some (.CallFunc f n) →
      mach_verify.segprod.exc_value (.CallFunc f n) = ok (some v) →
      mach_verify.segprod.check_follows (alloc.vec.Vec.deref mf.ops) (alloc.vec.Vec.deref labels)
        (alloc.vec.Vec.len lf.ssa.blocks) cret mf.frame_size v k = ok true → Ck g (k.val + 1)) :
    ∀ g pc f sf, P.prog.opAt g pc = some (.CallFunc f sf) → P.tbl.thunkOf f.val = none →
      Ck g (pc + 1) ∨ NtIn nt f.val ∨
        ∃ mf labels k, prog.functions.val[g]? = some mf ∧
          mach_verify.segprod.label_table (alloc.vec.Vec.deref mf.ops) (UScalar.cast .Usize mf.num_labels) = ok labels ∧
          k.val = pc ∧
          mach_verify.segprod.own_checked (alloc.vec.Vec.deref mf.ops) (alloc.vec.Vec.deref labels) cret k = ok true := by
  intro g pc f sf hop ht
  obtain ⟨mf, hmf, ho⟩ := code g pc _ hop
  obtain ⟨lf, mf', labels, arg1, arg2, r0, _, hlf, hmf', hlab, hall⟩ := C.checked g (List.getElem?_eq_some_iff.mp hmf).1
  rw [hmf] at hmf'
  cases hmf'
  obtain ⟨k, rfl, hk⟩ := hall pc (List.getElem?_eq_some_iff.mp ho).1
  rcases callFunc_inv hk ho with h | h | ⟨v, hv, h⟩ | h | h
  · exact .inr (.inl h)
  · obtain ⟨⟨f', n', ho', hb⟩, -⟩ := returnedAsIs_inv h
    rw [deref_val, ho] at ho'
    cases ho'
    exact absurd ht (hbif _ hb)
  · exact .inl (chk g lf mf labels k f sf v hlf hmf hlab ho hv h)
  · exact .inr (.inr ⟨mf, labels, k, hmf, hlab, rfl, h⟩)
  · exfalso
    unfold mach_verify.segprod.tramp_checked at h
    obtain ⟨b, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases b with
    | true =>
      obtain ⟨_, _, _, _, _, _, hf, h0, -⟩ := trampShapeAt_inv hb
      rw [deref_val, ho] at h0
      cases h0
      exact absurd ht (hpacked _ hf)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · obtain ⟨i, hi, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨_, _, _, _, _, _, -, -, -, -, h3, -⟩ := trampShapeAt_inv h
        have hi3 : i.val + 3 = k.val := by
          have e1 := UScalar.sub_equiv k 3#usize
          rw [hi] at e1
          exact e1.2.1.symm
        rw [hi3, deref_val, ho] at h3
        cases h3
      · simp at h

/-! ## An accepted `check_follows` is a `CheckAt` -/

/-- `exc`: `v` is what the producer takes as the call's exception. -/
theorem checkAt_of_follows {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {labels : Slice Usize} {nb : Usize} {frame : U32} {q : Usize} {v : U64}
    (exc : ∀ p' : mach_verify.segprod.Prod, (∀ r n, mf.ops.val[q.val]? = some (.CallInd r n) → p'.last_callind = q) →
      mach_verify.segprod.call_exc_value p' mf q v = ok true)
    (h : mach_verify.segprod.check_follows (alloc.vec.Vec.deref mf.ops) labels nb p.ri.cret frame v q = ok true)
    (small : labels.val.length ≤ opt_verify.seg.NONE.val)
    (cut : ∀ l : U32, nb.val ≤ l.val → mach_verify.segprod.cut_of p l = ok opt_verify.seg.NONE)
    (pos : ∀ (l : U32) (x : Usize), labels.val[l.val]? = some x → p.label_pos.val[l.val]? = some x)
    (fr : p.frame = if frame = 0#u32 then none else some frame) : ∃ l, CheckAt p mf q l := by
  obtain ⟨l, hp, hj, imm, hc, hi⟩ := check_of_follows h small cut pos fr
  exact ⟨l, hp, hj, imm, v, hc, hi, fun p' _ last => exc p' last⟩

/-- `cut_of` of a label past the blocks, from the producer's table (`produce_link_scan`). -/
theorem cutOf_high {p : mach_verify.segprod.Prod} {nb : Usize}
    (H : ∀ (l : Nat) (c : U32), nb.val ≤ l → p.cut_of.val[l]? = some c → c = opt_verify.seg.NONE) (l : U32)
    (hl : nb.val ≤ l.val) : mach_verify.segprod.cut_of p l = ok opt_verify.seg.NONE := by
  have hv : (UScalar.cast .Usize l : Usize).val = l.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  unfold mach_verify.segprod.cut_of
  simp only [lift, bind_ok]
  split
  · rename_i hlt
    have hlt' : (UScalar.cast .Usize l : Usize).val < p.cut_of.val.length := by
      simpa [alloc.vec.Vec.len] using hlt
    have hg := List.getElem?_eq_getElem hlt'
    rw [alloc.vec.Vec.index_slice_index]
    unfold alloc.vec.Vec.index_usize
    split
    · rename_i h0
      first
        | (simp [hg] at h0; done)
        | (simp at h0; omega)
    · rename_i y hy
      have hy' : p.cut_of.val[(UScalar.cast .Usize l : Usize).val]? = some y := by simpa using hy
      rw [H _ y (by rw [hv]; exact hl) hy']
  · rfl

/-- **`checkAt_of_follows` on what `produce` accepting gives** (`SegprodTrace.produce_link_scan`): the label table is
the scan's and the frame the first `FrameEnter`'s, no label past the blocks has a cut, and
labels are fewer than `NONE`; `up`: a call the frame is up at. So all four premises hold in a function
`check_func_struct` accepts. -/
theorem checkAt_of_scan {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {x : BeamcCore.MachVerify.mach_verify.cert.Fx} {labels : alloc.vec.Vec Usize} {nb q : Usize} {v : U64}
    (A : BeamcProofs.CertCheck.StructFacts.StructAcc target mf x)
    (hl : mach_verify.segprod.label_table (alloc.vec.Vec.deref mf.ops) (UScalar.cast .Usize mf.num_labels) = ok labels)
    (S : BeamcProofs.CertCheck.SegprodTrace.ScanTab mf p.label_pos.val)
    (F : mach_verify.segprod.produce_loop2 mf.ops none 0#usize = ok p.frame)
    (exc : ∀ p' : mach_verify.segprod.Prod, (∀ r n, mf.ops.val[q.val]? = some (.CallInd r n) → p'.last_callind = q) →
      mach_verify.segprod.call_exc_value p' mf q v = ok true)
    (h : mach_verify.segprod.check_follows (alloc.vec.Vec.deref mf.ops) (alloc.vec.Vec.deref labels) nb p.ri.cret
      mf.frame_size v q = ok true)
    (H : ∀ (l : Nat) (c : U32), nb.val ≤ l → p.cut_of.val[l]? = some c → c = opt_verify.seg.NONE) :
    ∃ l, CheckAt p mf q l := by
  obtain ⟨_, _, l, -, -, -, -, hb⟩ := checkFollows_inv h
  exact checkAt_of_follows exc h (by rw [deref_val]; exact LabelTables.labelTable_small hl) (cutOf_high H)
    (fun l y hy => LabelTables.labelPos_of_scan hl S l y (by rwa [deref_val] at hy))
    (FrameScan.frame_of_exit A F fun h0 => (PropAtBlock.exit_of_propAt hb h0).imp fun _ h => ⟨_, h⟩)

/-! ## A resolver's `CallInd` -/

private theorem add_ex {a b : Usize} (h : a.val + b.val ≤ Usize.max) :
    ∃ c : Usize, a + b = ok c ∧ c.val = a.val + b.val := by
  obtain ⟨c, hc, hv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1 (Usize.add_spec h)
  exact ⟨c, hc, by simpa using hv⟩

/-- `resolver_call_at` from its ops (the converse of `MacroWindow.resolver_ops`). -/
theorem resolver_call_of {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction} {q : Usize}
    {l n : U32} (hb : mach_verify.segprod.prop_block p mf l = ok true)
    (o1 : mf.ops.val[q.val + 1]? = some (.CmpRI p.ri.cret 0#i32)) (o2 : mf.ops.val[q.val + 2]? = some (.Jcc .Eq l))
    (o3 : mf.ops.val[q.val + 3]? = some (.CallInd p.ri.cret n))
    (h6 : q.val + 6 ≤ Usize.max) (hrets : ∃ r0, p.ri.rets.val[0]? = some r0)
    (hno_lbl : ∀ l', mf.ops.val[q.val + 4]? ≠ some (.Label l'))
    (hq0 : ∃ op0, mf.ops.val[q.val]? = some op0) :
    mach_verify.segprod.resolver_call_at p mf q = ok true := by
  have hlt := (List.getElem?_eq_some_iff.mp o3).1
  have hmax : mf.ops.val.length ≤ Usize.max := mf.ops.property
  obtain ⟨i3, h3, v3⟩ := add_ex (a := q) (b := 3#usize) (by have : (3#usize : Usize).val = 3 := rfl; omega)
  obtain ⟨i1, h1, v1⟩ := add_ex (a := q) (b := 1#usize) (by have : (1#usize : Usize).val = 1 := rfl; omega)
  obtain ⟨i2, h2, v2⟩ := add_ex (a := q) (b := 2#usize) (by have : (2#usize : Usize).val = 2 := rfl; omega)
  have v3 : i3.val = q.val + 3 := v3
  have v1 : i1.val = q.val + 1 := v1
  have v2 : i2.val = q.val + 2 := v2
  have hge : ¬ i3 ≥ alloc.vec.Vec.len mf.ops := by
    have hl : (alloc.vec.Vec.len mf.ops).val = mf.ops.val.length := by simp [alloc.vec.Vec.len]
    intro h
    have h' : (alloc.vec.Vec.len mf.ops).val ≤ i3.val := h
    omega
  have e1 := ResolverTgt.index_of (v := mf.ops) (i := i1) (by rw [v1]; exact o1)
  have e2 := ResolverTgt.index_of (v := mf.ops) (i := i2) (by rw [v2]; exact o2)
  have e3 := ResolverTgt.index_of (v := mf.ops) (i := i3) (by rw [v3]; exact o3)
  have htr : mach_verify.segprod.resolver_tramp_at p mf q = ok false := by
    obtain ⟨i6, h6_ok, v6⟩ := add_ex (a := q) (b := 6#usize) (by have : (6#usize : Usize).val = 6 := rfl; omega)
    unfold mach_verify.segprod.resolver_tramp_at
    rw [h6_ok, bind_ok]
    dsimp only
    by_cases hge6 : i6 ≥ alloc.vec.Vec.len mf.ops
    · rw [ite_eq_left hge6]
    rw [ite_eq_right hge6]
    have hlt6 : q.val + 6 < mf.ops.val.length := by
      have hl : (alloc.vec.Vec.len mf.ops).val = mf.ops.val.length := by simp [alloc.vec.Vec.len]
      have : ¬ (alloc.vec.Vec.len mf.ops).val ≤ i6.val := hge6
      have v6' : i6.val = q.val + 6 := v6
      omega
    obtain ⟨r0, hr0⟩ := hrets
    have er0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.rets 0#usize = ok r0 := by
      simpa using ResolverTgt.index_of (v := p.ri.rets) (i := 0#usize) (by simpa using hr0)
    obtain ⟨op0, hop0⟩ := hq0
    have e0 := ResolverTgt.index_of (v := mf.ops) (i := q) hop0
    obtain ⟨i4, h4, v4⟩ := add_ex (a := q) (b := 4#usize) (by have : (4#usize : Usize).val = 4 := rfl; omega)
    have h4_lt : q.val + 4 < mf.ops.val.length := by omega
    have hop4 : mf.ops.val[q.val + 4]? = some mf.ops.val[q.val + 4] := List.getElem?_eq_getElem h4_lt
    have e4 := ResolverTgt.index_of (v := mf.ops) (i := i4) (by rw [v4]; exact hop4)
    have hth : ∃ f0, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f0 := by
      unfold mach_verify.segprod.THUNK_APPLY_MFA_PACKED
      have hle : (3#u32 : U32).val ≤ core.num.U32.MAX.val := by
        change 3 ≤ 4294967295; omega
      obtain ⟨v, hv, -⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
        (U32.sub_spec (x := core.num.U32.MAX) (y := 3#u32) hle)
      exact ⟨v, hv⟩
    obtain ⟨f0, hf0⟩ := hth
    rw [er0, bind_ok, e0, bind_ok]
    clear hop0 e0
    have hstep : ∀ (r : Result Bool) (k : Bool → Result Bool),
        (∃ b, r = ok b) → (∀ b, k b = ok false) → (do let x ← r; k x) = ok false := by
      rintro _ k ⟨b, rfl⟩ hk
      rw [bind_ok]
      exact hk b
    refine hstep _ _ ?_ ?_
    · cases op0 <;> (try simp only [hf0, bind_ok]) <;> exact ⟨_, rfl⟩
    · intro bpk
      rw [h1, bind_ok, e1, bind_ok]
      dsimp only
      rw [if_pos rfl, bind_ok]
      rw [h2, bind_ok, e2, bind_ok]
      dsimp only
      rw [h3, bind_ok, e3, bind_ok]
      dsimp only
      rw [bind_ok]
      rw [h4, bind_ok, e4, bind_ok]
      cases hop4_eq : mf.ops.val[q.val + 4] with
      | Label l' => exact absurd (hop4_eq ▸ hop4) (hno_lbl l')
      | _ => rfl
  unfold mach_verify.segprod.resolver_call_at
  rw [htr, bind_ok]
  rw [ite_eq_right Bool.false_ne_true, h3, bind_ok]
  dsimp only
  rw [ite_eq_right hge, h1, bind_ok, e1, bind_ok]
  rw [alloc.vec.Vec.index_slice_index] at e2
  simp [h2, e2, e3, hb]

end BeamcProofs.RouteB.Checker.NtOfCallProp
