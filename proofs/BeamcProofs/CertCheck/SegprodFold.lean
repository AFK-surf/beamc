import BeamcProofs.CertCheck.SegprodLinkWalk
import BeamcProofs.CertCheck.SegprodSound
import BeamcProofs.RouteB.E2.RtStub

/-!
# Two calls at one `Jcc` fold alike (MACRO-FACTS `absorbed`, P2)

`segprod::jcc` folds an exception check (T11: `Goto (pos + 1)`, no step pushed) when `stub_at` finds
no cold stub at the label, the op before is `CmpRI cret imm`, the condition is `Eq`, and `p_prop`
holds: the call two ops before signals by `imm` and the label is the propagation block. All of it
reads `produce`'s tables (`Rest`) and, after a `CallInd`, `last_callind`, which `CallIndAt` fixes at
the position. So the fold is a fact of the position: where one call folds, every call does
(`Call.fold_congr`), and the walk's absorbed `Jcc` has no step in any segment's table.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SegprodTrace

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)

variable {p p' p0 : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
  {sigs : Slice (U32 × U32)} {atoms : Slice String}

/-! ## The readers -/

theorem cutOf_congr (h : p'.cut_of = p.cut_of) (l : U32) :
    mach_verify.segprod.cut_of p' l = mach_verify.segprod.cut_of p l := by
  unfold mach_verify.segprod.cut_of
  simp only [h]

theorem label_at_congr (h : p'.label_pos = p.label_pos) (l : U32) :
    mach_verify.segprod.label_at p' l = mach_verify.segprod.label_at p l := by
  unfold mach_verify.segprod.label_at
  simp only [h]

theorem is_arg_reg_loop_congr (h : p'.ri = p.ri) (r : U8) (f : Bool) (j : Usize) :
    mach_verify.segprod.is_arg_reg_loop p' r f j = mach_verify.segprod.is_arg_reg_loop p r f j := by
  have b : ∀ f1 j1, mach_verify.segprod.is_arg_reg_loop.body p' r f1 j1 =
      mach_verify.segprod.is_arg_reg_loop.body p r f1 j1 := by
    intro f1 j1
    unfold mach_verify.segprod.is_arg_reg_loop.body
    simp only [h]
  unfold mach_verify.segprod.is_arg_reg_loop
  simp only [b]

set_option maxHeartbeats 3000000 in
theorem stub_scan_op_congr (r : Rest p p') (frame : I64) (sc : mach_verify.segprod.StubScan) :
    mach_verify.segprod.stub_scan_op p' mf frame sc = mach_verify.segprod.stub_scan_op p mf frame sc := by
  unfold mach_verify.segprod.stub_scan_op
  simp only [mach_verify.segprod.is_arg_reg, cutOf_congr r.isCut, label_at_congr r.labelPos,
    is_arg_reg_loop_congr r.ri, r.ri]

/-- The stub scan does not read the steps, the ends or the resolver record. -/
theorem stub_loop_congr {ri : mach_verify.segprod.Regs} {lp : alloc.vec.Vec Usize}
    {co : alloc.vec.Vec U32} {st st' : alloc.vec.Vec opt_verify.seg.SymStep}
    {en en' : alloc.vec.Vec (U32 × opt_verify.seg.SegEnd)} {re re' : Option (U32 × U32 × U32)}
    {rp rp' lc lc' : Usize} {eb eb' : alloc.vec.Vec U32} (fr : Option U32) (frame : I64)
    (sc : mach_verify.segprod.StubScan) :
    mach_verify.segprod.stub_at_loop0 ri lp co fr st' en' re' rp' lc' eb' mf frame sc =
      mach_verify.segprod.stub_at_loop0 ri lp co fr st en re rp lc eb mf frame sc := by
  have b : ∀ sc1, mach_verify.segprod.stub_at_loop0.body ri lp co fr st' en' re' rp' lc' eb' mf frame sc1 =
      mach_verify.segprod.stub_at_loop0.body ri lp co fr st en re rp lc eb mf frame sc1 := by
    intro sc1
    have e := stub_scan_op_congr (mf := mf) (p := ⟨ri, lp, co, fr, st, en, re, rp, lc, eb⟩)
      (p' := ⟨ri, lp, co, fr, st', en', re', rp', lc', eb'⟩) ⟨rfl, rfl, rfl, rfl⟩ frame sc1
    unfold mach_verify.segprod.stub_at_loop0.body
    rw [e]
  unfold mach_verify.segprod.stub_at_loop0
  simp only [b]

set_option maxHeartbeats 3000000 in
theorem stub_at_mk (ri : mach_verify.segprod.Regs) (lp : alloc.vec.Vec Usize)
    (co : alloc.vec.Vec U32) (fr : Option U32) (st st' : alloc.vec.Vec opt_verify.seg.SymStep)
    (en en' : alloc.vec.Vec (U32 × opt_verify.seg.SegEnd)) (re re' : Option (U32 × U32 × U32))
    (rp rp' lc lc' : Usize) (eb eb' : alloc.vec.Vec U32) (l : U32) :
    mach_verify.segprod.stub_at ⟨ri, lp, co, fr, st', en', re', rp', lc', eb'⟩ mf l =
      mach_verify.segprod.stub_at ⟨ri, lp, co, fr, st, en, re, rp, lc, eb⟩ mf l := by
  have e := fun (o : Option U32) (frame : I64) (sc : mach_verify.segprod.StubScan) =>
    stub_loop_congr (mf := mf) (ri := ri) (lp := lp) (co := co) (st := st) (st' := st') (en := en)
      (en' := en') (re := re) (re' := re') (rp := rp) (rp' := rp') (lc := lc) (lc' := lc') (eb := eb)
      (eb' := eb') o frame sc
  unfold mach_verify.segprod.stub_at
  simp only [e]

/-- `stub_at` reads `produce`'s tables only. -/
theorem stub_at_congr (r : Rest p p') (l : U32) :
    mach_verify.segprod.stub_at p' mf l = mach_verify.segprod.stub_at p mf l := by
  obtain ⟨ri, lp, co, fr, st, en, re, rp, lc, eb⟩ := p
  obtain ⟨ri', lp', co', fr', st', en', re', rp', lc', eb'⟩ := p'
  obtain ⟨h1, h2, h3, h4⟩ := r
  dsimp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  exact stub_at_mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l

set_option maxHeartbeats 3000000 in
theorem propBlock_mk (a0 a1 a2 a3 : alloc.vec.Vec U8) (a4 a5 a6 a7 a8 a9 a10 a11 a12 : U8)
    (lp : alloc.vec.Vec Usize) (co : alloc.vec.Vec U32) (fr : Option U32)
    (st st' : alloc.vec.Vec opt_verify.seg.SymStep)
    (en en' : alloc.vec.Vec (U32 × opt_verify.seg.SegEnd)) (re re' : Option (U32 × U32 × U32))
    (rp rp' lc lc' : Usize) (eb eb' : alloc.vec.Vec U32) (l : U32) :
    mach_verify.segprod.prop_block
        ⟨⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩, lp, co, fr, st', en', re', rp', lc', eb'⟩
        mf l =
      mach_verify.segprod.prop_block
        ⟨⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩, lp, co, fr, st, en, re, rp, lc, eb⟩
        mf l := by
  have b : ∀ c1 s i hp, mach_verify.segprod.prop_from_loop.body a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
      lp co fr st' en' re' rp' lc' eb' mf c1 s i hp =
      mach_verify.segprod.prop_from_loop.body a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
        lp co fr st en re rp lc eb mf c1 s i hp := by
    intro c1 s i hp
    have e := fun (x : U32) => cutOf_congr
      (p := ⟨⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩, lp, co, fr, st, en, re, rp, lc, eb⟩)
      (p' := ⟨⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩, lp, co, fr, st', en', re', rp',
        lc', eb'⟩) rfl x
    unfold mach_verify.segprod.prop_from_loop.body
    simp only [e]
  unfold mach_verify.segprod.prop_block mach_verify.segprod.prop_from mach_verify.segprod.prop_from_loop
  simp only [b]

/-- `prop_block` reads `produce`'s tables only. -/
theorem propBlock_congr (r : Rest p p') (l : U32) :
    mach_verify.segprod.prop_block p' mf l = mach_verify.segprod.prop_block p mf l := by
  obtain ⟨ri, lp, co, fr, st, en, re, rp, lc, eb⟩ := p
  obtain ⟨ri', lp', co', fr', st', en', re', rp', lc', eb'⟩ := p'
  obtain ⟨h1, h2, h3, h4⟩ := r
  dsimp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  exact propBlock_mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l

theorem prim_exc_value_congr (h : p'.ri = p.ri) (at_ : Usize) (k : U64) :
    mach_verify.segprod.prim_exc_value p' mf at_ k = mach_verify.segprod.prim_exc_value p mf at_ k := by
  unfold mach_verify.segprod.prim_exc_value
  simp only [h]

theorem rt_exc_value_congr (h : p'.ri = p.ri) (at_ : Usize) (sym : beamc_core.mach.RtSym) (k : U64) :
    mach_verify.segprod.rt_exc_value p' mf at_ sym k = mach_verify.segprod.rt_exc_value p mf at_ sym k := by
  unfold mach_verify.segprod.rt_exc_value
  simp only [prim_exc_value_congr h]

set_option maxHeartbeats 1000000 in
/-- `call_exc_value` reads the register roles and, at a `CallInd`, `last_callind`. -/
theorem call_exc_value_congr (h : p'.ri = p.ri) {at_ : Usize} {k : U64} {b : Bool}
    (hl : ∀ r n, mf.ops.val[at_.val]? = some (.CallInd r n) → p'.last_callind = p.last_callind)
    (e : mach_verify.segprod.call_exc_value p mf at_ k = ok b) :
    mach_verify.segprod.call_exc_value p' mf at_ k = ok b := by
  unfold mach_verify.segprod.call_exc_value at e ⊢
  obtain ⟨mo, hmo, e⟩ := (bind_eq_ok _ _ _).mp e
  refine (bind_eq_ok _ _ _).mpr ⟨mo, hmo, ?_⟩
  obtain ⟨hlt, hmoe⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hmo
  have hget : mf.ops.val[at_.val]? = some mo := by rw [hmoe]; simp
  cases mo with
  | CallInd r n =>
    have e1 := hl r n hget
    dsimp only at e ⊢
    rw [e1]
    exact e
  | CallRt rs n =>
    cases rs <;> dsimp only at e ⊢ <;> first
      | exact e
      | (rw [rt_exc_value_congr h]; exact e)
  | _ => exact e

/-- **`p_prop` at a position**: two states with one set of tables and, after a `CallInd`, one
`last_callind`, give one answer. -/
theorem p_prop_congr (r : Rest p p') {pos : Usize} {k : U64} {l : U32}
    (hl : ∀ q r n, pos.val = q + 2 → mf.ops.val[q]? = some (.CallInd r n) →
      p'.last_callind = p.last_callind)
    (h : mach_verify.segprod.p_prop p mf pos k l = ok true) :
    mach_verify.segprod.p_prop p' mf pos k l = ok true := by
  unfold mach_verify.segprod.p_prop at h ⊢
  by_cases hlt : pos < 2#usize
  · rw [if_pos hlt] at h
    cases Result.ok_injective h
  rw [if_neg hlt] at h ⊢
  have h2 : 2 ≤ pos.val := by
    scalar_tac
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  have hiv : i.val = pos.val - 2 := by
    have := UScalar.sub_equiv pos 2#usize; rw [hi] at this; simp at this; omega
  refine (bind_eq_ok _ _ _).mpr ⟨i, hi, (bind_eq_ok _ _ _).mpr ⟨b, ?_, ?_⟩⟩
  · exact call_exc_value_congr r.ri (fun x n hx => hl i.val x n (by omega) hx) hb
  · cases b with
    | true => rw [if_pos rfl] at h ⊢; rw [propBlock_congr r]; exact h
    | false => rw [if_neg (by simp)] at h; cases Result.ok_injective h

/-! ## `jcc` -/

/-- A `jcc` with no stub that goes on found its label. -/
theorem jcc_goto_label {ar ar' : XA} {pos : Usize} {s : I64} {cond : beamc_core.mach.Cond} {label : U32}
    {onPath : alloc.vec.Vec U32} {first prev first' prev' : U32}
    {sub sub' : alloc.vec.Vec mach_verify.segprod.Task} {o : mach_verify.segprod.Op}
    (h : mach_verify.segprod.jcc p mf ar pos s cond label onPath first prev sub =
      ok (.Ok o, p', ar', first', prev', sub'))
    (hs : mach_verify.segprod.stub_at p mf label = ok none) :
    ∃ tp, mach_verify.segprod.label_at p label = ok tp ∧ tp ≠ mach_verify.segprod.NOPOS := by
  unfold mach_verify.segprod.jcc at h
  obtain ⟨o1, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hs] at ho
  cases Result.ok_injective ho
  dsimp only at h
  obtain ⟨tp, htp, h⟩ := (bind_eq_ok _ _ _).mp h
  refine ⟨tp, htp, fun e => ?_⟩
  rw [if_pos e] at h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  cases e.1

set_option maxHeartbeats 3000000 in
/-- **`jcc` folds where the fold's conditions hold** (the converse of `SegprodSound.jcc_goto`). -/
theorem jcc_fold {ar ar' : XA} {pos : Usize} {s : I64} {label : U32}
    {onPath : alloc.vec.Vec U32} {first prev first' prev' : U32}
    {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.jcc p mf ar pos s .Eq label onPath first prev sub =
      ok (r, p', ar', first', prev', sub'))
    (hs : mach_verify.segprod.stub_at p mf label = ok none)
    {tp : Usize} (htp : mach_verify.segprod.label_at p label = ok tp)
    (hne : tp ≠ mach_verify.segprod.NOPOS) (hp0 : 0 < pos.val) {imm : I32} {k : U64}
    (hget : mf.ops.val[pos.val - 1]? = some (.CmpRI p.ri.cret imm))
    (hk : ∃ i1, lift (IScalar.cast .I64 imm) = ok i1 ∧ lift (IScalar.hcast .U64 i1) = ok k)
    (hprop : mach_verify.segprod.p_prop p mf pos k label = ok true) :
    (∃ g, r = .Ok (.Goto g)) ∧ p' = p := by
  unfold mach_verify.segprod.jcc at h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hs] at ho
  cases Result.ok_injective ho
  dsimp only at h
  obtain ⟨tp1, htp1, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [htp] at htp1
  cases Result.ok_injective htp1
  rw [if_neg hne] at h
  obtain ⟨⟨p1, mf1, fold⟩, hf, h⟩ := (bind_eq_ok _ _ _).mp h
  have hfold : p1 = p ∧ fold = true := by
    have hpu : pos > 0#usize := hp0
    rw [if_pos hpu] at hf
    obtain ⟨b, hb, hf⟩ := (bind_eq_ok _ _ _).mp hf
    have hbt : b = true := by
      have t : mach.Cond.Insts.CoreCmpPartialEqCond.eq .Eq .Eq = ok true := by
        unfold mach.Cond.Insts.CoreCmpPartialEqCond.eq
        simp
      rw [t] at hb
      exact (Result.ok_injective hb).symm
    subst hbt
    rw [if_pos rfl] at hf
    obtain ⟨i, hi, hf⟩ := (bind_eq_ok _ _ _).mp hf
    obtain ⟨mo, hmo, hf⟩ := (bind_eq_ok _ _ _).mp hf
    obtain ⟨⟨p2, b1⟩, hpb, hf⟩ := (bind_eq_ok _ _ _).mp hf
    have e := Result.ok_injective hf
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, -, rfl⟩ := e
    have hiv : i.val = pos.val - 1 := by
      have := UScalar.sub_equiv pos 1#usize; rw [hi] at this; simp at this; omega
    obtain ⟨hl, hmoe⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hmo
    have hmo' : mo = .CmpRI p.ri.cret imm := by
      have g : mf.ops.val[pos.val - 1]? = some mo := by rw [hmoe, ← hiv]; simp
      rw [hget] at g
      exact (Option.some.inj g).symm
    subst hmo'
    dsimp only at hpb
    obtain ⟨b2, hb2, hpb⟩ := (bind_eq_ok _ _ _).mp hpb
    have e := Result.ok_injective hpb
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [if_pos rfl] at hb2
    obtain ⟨i1, hi1, hb2⟩ := (bind_eq_ok _ _ _).mp hb2
    obtain ⟨i2, hi2, hb2⟩ := (bind_eq_ok _ _ _).mp hb2
    obtain ⟨j1, hj1, hj2⟩ := hk
    rw [hj1] at hi1
    cases Result.ok_injective hi1
    rw [hj2] at hi2
    cases Result.ok_injective hi2
    rw [hprop] at hb2
    exact ⟨rfl, (Result.ok_injective hb2).symm⟩
  obtain ⟨rfl, rfl⟩ := hfold
  simp only [uncurry_eq, ↓reduceIte] at h
  obtain ⟨g, -, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  exact ⟨⟨g, e.1.symm⟩, e.2.1.symm⟩

/-- **Where one call folds a `Jcc`, every call does**: `c` is an absorbed `Jcc` (it goes on with no
step pushed), `c'` another call at its position; then `c'` goes on with no step pushed too. -/
theorem Call.fold_congr {c c' : Call mf sigs atoms} (k : CallOk p0 c) (k' : CallOk p0 c')
    (hpos : c'.pos = c.pos) {cond : beamc_core.mach.Cond} {l : U32} (hop : c.op = .Jcc cond l)
    {q : Usize} (hr : c.r = .Ok (.Goto q)) (np : c.pA.steps.val.length = c.pB.steps.val.length) :
    (∃ g, c'.r = .Ok (.Goto g)) ∧ c'.pA.steps.val.length = c'.pB.steps.val.length := by
  have rr : Rest c.pB c'.pB :=
    ⟨k'.pb.2.ri.trans k.pb.2.ri.symm, k'.pb.2.labelPos.trans k.pb.2.labelPos.symm,
      k'.pb.2.isCut.trans k.pb.2.isCut.symm, k'.pb.2.frame.trans k.pb.2.frame.symm⟩
  have hat : mf.ops.val[c.pos.val]? = some (.Jcc cond l) := by rw [c.atOp, hop]
  have hop' : c'.op = .Jcc cond l := by
    have h1 := c'.atOp
    rw [hpos, hat] at h1
    exact (Option.some.inj h1).symm
  have e := c.eq
  rw [hr, hop] at e
  have e' := c'.eq
  rw [hop', hpos] at e'
  by_cases hc : mach_verify.segprod.arith_check (alloc.vec.Vec.deref mf.ops) c.pB.ri.cret c.pos = ok true
  · -- the folded check of an arithmetic call
    obtain ⟨-, -, hp⟩ := one_op_jcc_arith e hc
    obtain ⟨hpA, -, hp'⟩ := one_op_jcc_arith e' (by rw [rr.ri]; exact hc)
    refine ⟨?_, by rw [hpA]⟩
    rcases past_check_cases hp' with ⟨-, g, h, -⟩ | ⟨hb', -⟩
    · exact ⟨g, h⟩
    · rw [propBlock_congr rr] at hb'
      rcases past_check_cases hp with ⟨hb, -⟩ | ⟨-, h⟩
      · rw [hb] at hb'
        cases Result.ok_injective hb'
      · cases h
  have resolver_tramp_at_congr : ∀ {p1 p2 : mach_verify.segprod.Prod} (_ : Rest p1 p2) {pos : Usize},
      mach_verify.segprod.resolver_tramp_at p2 mf pos =
        mach_verify.segprod.resolver_tramp_at p1 mf pos := by
    intro p1 p2 r pos
    obtain ⟨ri, lp, co, fr, st, en, re, rp, lc, eb⟩ := p1
    obtain ⟨ri', lp', co', fr', st', en', re', rp', lc', eb'⟩ := p2
    obtain ⟨h1, h2, h3, h4⟩ := r
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    rfl
  by_cases htr : ∃ i1 i2, c.pos ≥ 2#usize ∧ c.pos - 1#usize = ok i1 ∧
      mach_verify.segprod.after_packed_resolver mf i1 = ok true ∧
      c.pos - 2#usize = ok i2 ∧ mach_verify.segprod.resolver_tramp_at c.pB mf i2 = ok true
  · obtain ⟨i1, i2, hge, hi1, hb1, hi2, hb2⟩ := htr
    have htr' : mach_verify.segprod.resolver_tramp_at c'.pB mf i2 = ok true := by
      rw [resolver_tramp_at_congr rr]
      exact hb2
    rcases one_op_jcc_split e with ⟨-, -, -, -, -, -, -, ⟨h1, -⟩ | ⟨_, _, i3, -, hi1', -, hi2', -, hi3, hr1⟩⟩ | ⟨hj1, -⟩
    · exact absurd h1 hc
    · rcases one_op_jcc_split e' with ⟨hpA, -, -, -, -, -, -, ⟨h1', -⟩ | ⟨_, _, i3', -, -, -, -, -, hi3', hr1'⟩⟩ | ⟨hj1', -⟩
      · exact absurd h1' (by rw [rr.ri]; exact hc)
      · exact ⟨⟨_, hr1'⟩, by rw [hpA]⟩
      · unfold mach_verify.segprod.one_op at e'
        dsimp only at e'
        have hc' : mach_verify.segprod.arith_check (alloc.vec.Vec.deref mf.ops) c'.pB.ri.cret c.pos ≠ ok true := by
          rw [rr.ri]; exact hc
        obtain ⟨b, hb, e'⟩ := (bind_eq_ok _ _ _).mp e'
        cases b with
        | true => exact absurd hb hc'
        | false =>
          rw [if_neg Bool.false_ne_true, if_pos hge, hi1, Std.bind_ok, hb1, Std.bind_ok, if_pos rfl, hi2,
            Std.bind_ok, htr', Std.bind_ok, if_pos rfl, hi3, Std.bind_ok] at e'
          have h := Prod.mk.inj (Result.ok_injective e')
          have h2 := Prod.mk.inj h.2
          exact ⟨⟨i3, h.1.symm⟩, by rw [h2.1.symm]⟩
    · unfold mach_verify.segprod.one_op at e'
      dsimp only at e'
      have hc' : mach_verify.segprod.arith_check (alloc.vec.Vec.deref mf.ops) c'.pB.ri.cret c.pos ≠ ok true := by
        rw [rr.ri]; exact hc
      obtain ⟨b, hb, e'⟩ := (bind_eq_ok _ _ _).mp e'
      cases b with
      | true => exact absurd hb hc'
      | false =>
        rw [if_neg Bool.false_ne_true, if_pos hge, hi1, Std.bind_ok, hb1, Std.bind_ok, if_pos rfl, hi2,
          Std.bind_ok, htr', Std.bind_ok, if_pos rfl] at e'
        obtain ⟨i3, -, e'⟩ := (bind_eq_ok _ _ _).mp e'
        have h := Prod.mk.inj (Result.ok_injective e')
        have h2 := Prod.mk.inj h.2
        exact ⟨⟨i3, h.1.symm⟩, by rw [h2.1.symm]⟩
  have htr' : ¬ ∃ i1 i2, c.pos ≥ 2#usize ∧ c.pos - 1#usize = ok i1 ∧
      mach_verify.segprod.after_packed_resolver mf i1 = ok true ∧
      c.pos - 2#usize = ok i2 ∧ mach_verify.segprod.resolver_tramp_at c'.pB mf i2 = ok true := by
    rintro ⟨i1, i2, hge, hi1, hb1, hi2, hb2⟩
    apply htr
    refine ⟨i1, i2, hge, hi1, hb1, hi2, ?_⟩
    rw [resolver_tramp_at_congr rr] at hb2
    exact hb2
  have hj := (one_op_jcc_plain e hc htr).1
  have hj' := (one_op_jcc_plain e' (by rw [rr.ri]; exact hc) htr').1
  have hst : mach_verify.segprod.stub_at c.pB mf l = ok none := by
    have hj1 := hj
    unfold mach_verify.segprod.jcc at hj1
    obtain ⟨o, ho, -⟩ := (bind_eq_ok _ _ _).mp hj1
    cases o with
    | none => exact ho
    | some stub =>
      exfalso
      obtain ⟨j, hj2, ⟨st, hst, -, -⟩, -⟩ := BeamcProofs.RouteB.E2.jcc_stub_float_gc ho hj
      have := (List.getElem?_eq_some_iff.mp hst).1
      omega
  obtain ⟨-, -, -, -, -, -, rfl, hp0, imm, v, hget, hv, hprop⟩ := SegprodSound.jcc_goto hj hst
  obtain ⟨tp, htp, hne⟩ := jcc_goto_label hj hst
  have hprop' : mach_verify.segprod.p_prop c'.pB mf c.pos v l = ok true := by
    refine p_prop_congr rr (fun q r n hq hci => ?_) hprop
    have hcmp : mf.ops.val[q + 1]? = some (.CmpRI c.pB.ri.cret imm) := by
      rw [← hget]; congr 1; omega
    have a := k.ci.2 _ _ q r n _ _ hat hq hci hcmp
    have b := k'.ci.2 _ _ q r n _ _ (by rw [hpos]; exact hat) (by rw [hpos]; exact hq) hci hcmp
    exact UScalar.eq_of_val_eq (b.trans a.symm)
  obtain ⟨hg, hp⟩ := jcc_fold hj' (by rw [stub_at_congr rr]; exact hst)
    (by rw [label_at_congr rr.labelPos]; exact htp) hne hp0 (by rw [rr.ri]; exact hget) hv hprop'
  exact ⟨hg, by rw [hp]⟩

end BeamcProofs.CertCheck.SegprodTrace
