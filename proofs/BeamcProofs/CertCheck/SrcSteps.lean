import BeamcProofs.CertCheck.SrcBarRow
import BeamcProofs.CertCheck.RegRoles

/-!
# The src walk's step counter, and what the pairing entries name (SRC-ROW-AT-DST; LV)

`paired_results` finds the row a pairing entry's src step names by counting (`src_row_at`: a block takes one step
per row it runs and one for its terminator), and the src walk checks the entry against its own counter
(`pair_barrier`: the entry's src step is `ps.step`). `Cnt f pc bi s` is that count: `s` steps before the path's block
`bi`. The walk's counter is it (`walk_count`), so at a block's terminator the step names no row
(`rowAt_term_none`), and an entry paired there gives no value (`paired_results_from`): the results of a
`TailCallBif`'s barrier are the target's `Fresh` nodes (`SrcTail.tail_fresh`).

`Paired`: the pairs the walk has consumed name the barriers they were matched with, in order.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.WalkRecord
open BeamcProofs.CertCheck.RegRoles (add1 sub32)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.SsaSym.Ext (iteB_f iteB_t iteP_f iteP_t cast_usize_val src_row_pair src_row_taken_ne_next
  src_row_not_left src_row_taken src_term_pair next_dec_shape pair_barrier_next pair_barrier_next_bar exc_decide_shape)

variable {World : Type}

/-! ## Machine integers -/

theorem succ32 {a c : Std.U32} (h : a + 1#u32 = ok c) : c.val = a.val + 1 := by
  have e := UScalar.add_equiv a 1#u32; rw [h] at e; simpa using e.2.1

theorem sat_val (x y : Std.U32) :
    (core.num.U32.saturating_add x y).val = min 4294967295 (x.val + y.val) := by
  have hm : UScalar.max UScalarTy.U32 = U32.max := by
    first | exact UScalar.max_UScalarTy_U32_eq | rfl | simp [U32.max]
  have bound : min U32.max (x.val + y.val) < 2 ^ 32 := by rw [U32.max_eq]; omega
  have e : (core.num.U32.saturating_add x y).val = min U32.max (x.val + y.val) := by
    simp only [core.num.U32.saturating_add, UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat, hm]
    rw [Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using bound)]
  rw [e, U32.max_eq]

theorem usize_u32 {a : Std.Usize} {b : Std.U32} (h : lift (UScalar.cast .U32 a) = ok b)
    (ha : a.val < 4294967296) : b.val = a.val := by
  simp only [lift] at h
  rw [← Result.ok_injective h]
  exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simpa [UScalarTy.numBits] using ha)

/-! ## The count -/

/-- The steps block `sb` takes on a path whose taken failure row there is `fr`: its rows up to that one, or all of
them and its terminator. -/
def width (sb : BeamcCore.Opt.ssa.SsaBlock) (fr : Std.U32) : Nat :=
  if fr = ssa_sym.sym.NONE then sb.instrs.val.length + 1 else fr.val + 1

/-- **`s` steps are taken before the path's block `bi`** (`src_row_at`'s count, without its saturation). -/
inductive Cnt (f : BeamcCore.Opt.ssa.SsaFunction) (pc : BeamcCore.Opt.opt_verify.cut.PathCert) : Nat → Nat → Prop
  | zero : Cnt f pc 0 0
  | next {bi s : Nat} {i arm fr : Std.U32} {sb : BeamcCore.Opt.ssa.SsaBlock} : Cnt f pc bi s →
      pc.f_blocks.val[bi]? = some i → f.blocks.val[i.val]? = some sb → pc.f_arms.val[bi]? = some arm →
      opt_verify.cut.failure_row sb arm = ok fr → Cnt f pc (bi + 1) (s + width sb fr)

section count
variable {f : BeamcCore.Opt.ssa.SsaFunction} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}

theorem Cnt.det {bi s : Nat} (h : Cnt f pc bi s) : ∀ {s' : Nat}, Cnt f pc bi s' → s = s' := by
  induction h with
  | zero => intro s' h'; cases h'; rfl
  | next _ h1 h2 h3 h4 ih =>
    intro s' h'
    cases h' with
    | next c k1 k2 k3 k4 =>
      obtain rfl := Option.some.inj (h1.symm.trans k1)
      obtain rfl := Option.some.inj (h2.symm.trans k2)
      obtain rfl := Option.some.inj (h3.symm.trans k3)
      obtain rfl := Result.ok_injective (h4.symm.trans k4)
      rw [ih c]

theorem Cnt.mono {bj s' : Nat} (h' : Cnt f pc bj s') :
    ∀ {bi s : Nat}, Cnt f pc bi s → bi ≤ bj → s ≤ s' := by
  induction h' with
  | zero =>
    intro bi s h le
    obtain rfl : bi = 0 := by omega
    exact Nat.le_of_eq (h.det .zero)
  | @next bj t i arm fr sb c h1 h2 h3 h4 ih =>
    intro bi s h le
    rcases Nat.lt_or_ge bi (bj + 1) with lt | ge
    · exact Nat.le_trans (ih h (by omega)) (Nat.le_add_right _ _)
    · obtain rfl : bi = bj + 1 := by omega
      exact Nat.le_of_eq (h.det (.next c h1 h2 h3 h4))

theorem cut_none : opt_verify.cut.NONE = ssa_sym.sym.NONE := by
  unfold opt_verify.cut.NONE ssa_sym.sym.NONE; rfl

/-- A taken failure row is one of the block's rows. -/
theorem failure_row_lt {sb : BeamcCore.Opt.ssa.SsaBlock} {arm fr : Std.U32}
    (h : opt_verify.cut.failure_row sb arm = ok fr) :
    fr = ssa_sym.sym.NONE ∨ fr.val < sb.instrs.val.length := by
  rw [← cut_none]
  unfold opt_verify.cut.failure_row opt_verify.cut.failure_row_loop at h
  refine loop_success _
    (fun x => x.2.1 = opt_verify.cut.NONE ∨ x.2.1.val < sb.instrs.val.length)
    (fun r => r = opt_verify.cut.NONE ∨ r.val < sb.instrs.val.length) ?_ ?_ _ _ (.inl rfl) h
  · rintro ⟨seen, row, k⟩ ⟨seen', row', k'⟩ inv step
    unfold opt_verify.cut.failure_row_loop.body at step
    dsimp only at step inv ⊢
    rw [ite_eq_iff] at step
    rcases step with ⟨hk, step⟩ | ⟨-, step⟩
    swap
    · simp at step
    rw [ite_eq_iff] at step
    rcases step with ⟨-, step⟩ | ⟨-, step⟩
    swap
    · simp at step
    peel_bind step as si
    peel_bind step as o
    peel_bind step as ⟨s1, r1⟩ with hm
    peel_bind step as k1
    ok_inj step
    obtain ⟨-, e, -⟩ := step
    rw [← e]
    cases o with
    | none =>
      ok_inj hm
      rw [← hm.2]; exact inv
    | some x =>
      change (Std.bind _ _) = _ at hm
      peel_bind hm as r2 with hr
      peel_bind hm as s2
      ok_inj hm
      rw [← hm.2]
      rw [ite_eq_iff] at hr
      rcases hr with ⟨-, hr⟩ | ⟨-, hr⟩
      · right
        have e2 := Result.ok_injective hr
        have hk' : k.val < sb.instrs.val.length := hk
        have le : (UScalar.cast .U32 k : Std.U32).val ≤ k.val := by
          rw [UScalar.cast_val_eq]; exact Nat.mod_le _ _
        rw [← e2]
        exact Nat.lt_of_le_of_lt le hk'
      · rw [← Result.ok_injective hr]; exact inv
  · rintro ⟨seen, row, k⟩ r inv step
    unfold opt_verify.cut.failure_row_loop.body at step
    dsimp only at step inv
    rw [ite_eq_iff] at step
    rcases step with ⟨-, step⟩ | ⟨-, step⟩
    · rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · peel_bind step as si
        peel_bind step as o
        peel_bind step as ⟨s1, r1⟩
        peel_bind step as k1
        simp at step
      · ok_inj step; rw [← step]; exact inv
    · ok_inj step; rw [← step]; exact inv

set_option maxHeartbeats 2000000 in
/-- **`src_row_at` at a block's terminator names no row.** -/
theorem src_row_at_term {ss : Std.U32} {BI S : Nat} (cS : Cnt f pc BI S) {i arm : Std.U32}
    {sb : BeamcCore.Opt.ssa.SsaBlock} (h1 : pc.f_blocks.val[BI]? = some i) (h2 : f.blocks.val[i.val]? = some sb)
    (h3 : pc.f_arms.val[BI]? = some arm) (h4 : opt_verify.cut.failure_row sb arm = ok ssa_sym.sym.NONE)
    (hss : ss.val = S + sb.instrs.val.length) (fit : ss.val + 1 < 4294967296)
    {o : Option (Std.Usize × Std.Usize × Bool)} (h : certcheck_mach.path_check.src_row_at f pc ss = ok o) :
    o = none := by
  unfold certcheck_mach.path_check.src_row_at at h
  peel_bind h as ⟨out, bad⟩ with hl
  have post : bad = true ∨ out = none := by
    unfold certcheck_mach.path_check.src_row_at_loop at hl
    refine loop_success _
      (fun x => x.2.2.1 = true ∨ (x.2.1 = none ∧
        ((x.2.2.2.val ≤ BI ∧ Cnt f pc x.2.2.2.val x.1.val) ∨ ss.val < x.1.val)))
      (fun y => y.2 = true ∨ y.1 = none) ?_ ?_ _ _
      (.inr ⟨rfl, .inl ⟨by simp, by first | exact Cnt.zero | simpa using (Cnt.zero (f := f) (pc := pc))⟩⟩) hl
    · rintro ⟨st, ou, bd, bi⟩ ⟨st', ou', bd', bi'⟩ inv step
      unfold certcheck_mach.path_check.src_row_at_loop.body at step
      dsimp only at step inv ⊢
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      swap
      · simp at step
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      swap
      · simp at step
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨hbad, step⟩
      · simp at step
      obtain ⟨hou, inv'⟩ := inv.resolve_left hbad
      subst hou
      peel_bind step as i1 with hi1
      obtain ⟨l1, e1⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi1
      peel_bind step as b1 with hb1
      have hb1v := cast_usize_val hb1
      peel_bind step as ⟨s1, o1, d1⟩ with hm
      peel_bind step as bi1 with hbi1
      have hbi1v := add1 hbi1
      ok_inj step
      obtain ⟨es, eo, ed, eb⟩ := step
      rw [← es, ← eo, ← ed, ← eb]
      clear es eo ed eb
      rw [ite_eq_iff] at hm
      rcases hm with ⟨-, hm⟩ | ⟨-, hm⟩
      · have e := Result.ok_injective hm
        simp only [Prod.mk.injEq] at e
        exact .inl e.2.2.symm
      rw [ite_eq_iff] at hm
      rcases hm with ⟨-, hm⟩ | ⟨-, hm⟩
      · have e := Result.ok_injective hm
        simp only [Prod.mk.injEq] at e
        exact .inl e.2.2.symm
      peel_bind hm as sb' with hsb'
      obtain ⟨l2, e2⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb'
      peel_bind hm as arm' with harm'
      obtain ⟨l3, e3⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ harm'
      peel_bind hm as fr with hfr
      peel_bind hm as n with hn
      peel_bind hm as out2 with ho
      peel_bind hm as i5 with hi5
      peel_bind hm as st2 with hst2
      peel_bind hm as st3 with hst3
      have e := Result.ok_injective hm
      simp only [Prod.mk.injEq] at e
      rw [← e.1, ← e.2.1]
      clear e hm
      have q1 : pc.f_blocks.val[bi.val]? = some i1 := by rw [List.getElem?_eq_getElem l1, ← e1]
      have q2 : f.blocks.val[i1.val]? = some sb' := by
        rw [← hb1v, List.getElem?_eq_getElem l2, ← e2]
      have q3 : pc.f_arms.val[bi.val]? = some arm' := by rw [List.getElem?_eq_getElem l3, ← e3]
      -- the rows the block runs
      have hnv : (fr = ssa_sym.sym.NONE ∧ n.val = sb'.instrs.val.length ∧
            width sb' fr = sb'.instrs.val.length + 1) ∨
          (fr ≠ ssa_sym.sym.NONE ∧ n.val = fr.val + 1 ∧ width sb' fr = fr.val + 1) := by
        rw [ite_eq_iff] at hn
        rcases hn with ⟨c, hn⟩ | ⟨c, hn⟩
        · have c' : fr ≠ ssa_sym.sym.NONE := by simpa using c
          peel_bind hn as j with hj
          exact .inr ⟨c', by rw [add1 hn, cast_usize_val hj], if_neg c'⟩
        · have c' : fr = ssa_sym.sym.NONE := Classical.byContradiction fun g => c (by simpa using g)
          exact .inl ⟨c', congrArg UScalar.val (Result.ok_injective hn).symm, if_pos c'⟩
      -- the step names none of them
      have ho' : ¬ (st.val ≤ ss.val ∧ ss.val - st.val < n.val) → out2 = none := by
        intro hc
        rw [ite_eq_iff] at ho
        rcases ho with ⟨c1, ho⟩ | ⟨-, ho⟩
        · peel_bind ho as j with hj
          peel_bind ho as j1 with hj1
          rw [ite_eq_iff] at ho
          rcases ho with ⟨c2, ho⟩ | ⟨-, ho⟩
          · exfalso
            have a := cast_usize_val hj1
            have b := sub32 hj
            have c2' : j1.val < n.val := c2
            have c1' : st.val ≤ ss.val := c1
            exact hc ⟨c1', by omega⟩
          · exact (Result.ok_injective ho).symm
        · exact (Result.ok_injective ho).symm
      -- the next block's count
      have s2 : st2.val = min 4294967295 (st.val + i5.val) := by
        rw [← Result.ok_injective hst2]; exact sat_val _ _
      have s3 : (fr = ssa_sym.sym.NONE ∧ st3.val = min 4294967295 (st2.val + 1)) ∨
          (fr ≠ ssa_sym.sym.NONE ∧ st3.val = st2.val) := by
        rw [ite_eq_iff] at hst3
        rcases hst3 with ⟨c, h⟩ | ⟨c, h⟩
        · exact .inr ⟨by simpa using c, congrArg UScalar.val (Result.ok_injective h).symm⟩
        · refine .inl ⟨Classical.byContradiction fun g => c (by simpa using g), ?_⟩
          have one : (1#u32 : Std.U32).val = 1 := by first | rfl | simp
          have := sat_val st2 1#u32
          rw [one] at this
          rw [← Result.ok_injective h]; exact this
      have bst : st.val < 4294967296 := by scalar_tac
      rcases inv' with ⟨hle, c⟩ | hgt
      · have c' : Cnt f pc (bi.val + 1) (st.val + width sb' fr) := .next c q1 q2 q3 hfr
        by_cases hlt : bi.val < BI
        · have m := cS.mono c' (by omega)
          have n32 : n.val < 4294967296 := by
            rcases hnv with ⟨-, a, b⟩ | ⟨-, a, b⟩ <;> omega
          have i5v := usize_u32 hi5 n32
          have e3 : st3.val = st.val + width sb' fr := by
            rcases hnv with ⟨g, a, b⟩ | ⟨g, a, b⟩ <;> rcases s3 with ⟨g', s3⟩ | ⟨g', s3⟩
            · omega
            · exact absurd g g'
            · exact absurd g' g
            · omega
          refine .inr ⟨ho' (by rcases hnv with ⟨-, a, b⟩ | ⟨-, a, b⟩ <;> omega), .inl ⟨by omega, ?_⟩⟩
          rw [hbi1v, e3]
          exact c'
        · obtain rfl : BI = bi.val := by omega
          have es := cS.det c
          obtain rfl := Option.some.inj (h1.symm.trans q1)
          obtain rfl := Option.some.inj (h2.symm.trans q2)
          obtain rfl := Option.some.inj (h3.symm.trans q3)
          have hf := Result.ok_injective (h4.symm.trans hfr)
          rcases hnv with ⟨-, a, -⟩ | ⟨g, -, -⟩
          swap
          · exact absurd hf.symm g
          rcases s3 with ⟨-, s3⟩ | ⟨g, -⟩
          swap
          · exact absurd hf.symm g
          have i5v := usize_u32 hi5 (by omega)
          exact .inr ⟨ho' (by omega), .inr (by omega)⟩
      · refine .inr ⟨ho' (by omega), .inr ?_⟩
        rcases s3 with ⟨-, s3⟩ | ⟨-, s3⟩ <;> omega
    · rintro ⟨st, ou, bd, bi⟩ ⟨o1, b1⟩ inv step
      unfold certcheck_mach.path_check.src_row_at_loop.body at step
      dsimp only at step inv ⊢
      have fin : (ok (done (ou, bd)) : Result (ControlFlow (Std.U32 × Option (Std.Usize × Std.Usize × Bool) × Bool ×
          Std.Usize) (Option (Std.Usize × Std.Usize × Bool) × Bool))) = ok (done (o1, b1)) →
          b1 = true ∨ o1 = none := by
        intro e
        have e := ControlFlow.done.inj (Result.ok_injective e)
        simp only [Prod.mk.injEq] at e
        rw [← e.1, ← e.2]
        exact inv.imp_right (·.1)
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · rw [ite_eq_iff] at step
        rcases step with ⟨-, step⟩ | ⟨-, step⟩
        · rw [ite_eq_iff] at step
          rcases step with ⟨-, step⟩ | ⟨-, step⟩
          · exact fin step
          · peel_bind step as i1
            peel_bind step as b2
            peel_bind step as ⟨s1, o2, d1⟩
            peel_bind step as bi1
            simp at step
        · exact fin step
      · exact fin step
  change (ite _ _ _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨hb, h⟩
  · exact (Result.ok_injective h).symm
  · rw [← Result.ok_injective h]; exact post.resolve_left hb

end count

/-! ## The pairing entries -/

/-- `pair_results` gives results only for a step that names a row. -/
theorem pair_results_row {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ss : Std.U32} {seen : alloc.vec.Vec Std.U32} {r}
    (h : certcheck_mach.path_check.pair_results ar f pc ss seen = ok r) {vs : alloc.vec.Vec Std.U32}
    (hv : r.1 = core.result.Result.Ok (some vs)) :
    ∃ x, certcheck_mach.path_check.src_row_at f pc ss = ok (some x) := by
  unfold certcheck_mach.path_check.pair_results at h
  peel_bind h as o with ho
  rcases o with _ | x
  · ok_inj h; subst h; simp at hv
  · exact ⟨x, ho⟩

set_option maxHeartbeats 2000000 in
/-- **An entry with results comes from a pair whose src step names a row.** -/
theorem paired_results_from {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {px : BeamcCore.Opt.certfmt.PathExt}
    {rd : Slice Bool} {out : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32)}
    (h : certcheck_mach.path_check.paired_results ar f pc px rd = ok (some out, ar')) :
    ∀ e ∈ out.val, ∃ (i : Nat) (p : Std.U32 × Std.U32) (x : Std.Usize × Std.Usize × Bool),
      px.pairs.val[i]? = some p ∧ e.1 = p.1 ∧ certcheck_mach.path_check.src_row_at f pc p.2 = ok (some x) := by
  unfold certcheck_mach.path_check.paired_results at h
  peel_bind h as seen0 with hsn
  peel_bind h as ⟨ar1, out1, ok1⟩ with hl
  have inv : ∀ e ∈ out1.val, ∃ (i : Nat) (p : Std.U32 × Std.U32) (x : Std.Usize × Std.Usize × Bool),
      px.pairs.val[i]? = some p ∧ e.1 = p.1 ∧
        certcheck_mach.path_check.src_row_at f pc p.2 = ok (some x) := by
    unfold certcheck_mach.path_check.paired_results_loop at hl
    refine loop_success _
      (fun s => ∀ e ∈ s.2.1.val, ∃ (i : Nat) (p : Std.U32 × Std.U32) (x : Std.Usize × Std.Usize × Bool),
        px.pairs.val[i]? = some p ∧ e.1 = p.1 ∧
          certcheck_mach.path_check.src_row_at f pc p.2 = ok (some x))
      (fun s => ∀ e ∈ s.2.1.val, ∃ (i : Nat) (p : Std.U32 × Std.U32) (x : Std.Usize × Std.Usize × Bool),
        px.pairs.val[i]? = some p ∧ e.1 = p.1 ∧
          certcheck_mach.path_check.src_row_at f pc p.2 = ok (some x))
      ?_ ?_ _ _ (fun e he => by simp [alloc.vec.Vec.new] at he) hl
    · rintro ⟨a, ou, sn, k1, i⟩ x' hou step
      unfold certcheck_mach.path_check.paired_results_loop.body at step
      dsimp only at step
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · rw [ite_eq_iff] at step
        rcases step with ⟨-, step⟩ | ⟨-, step⟩
        · peel_bind step as ⟨ts, ss⟩ with hq
          obtain ⟨hlt, eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hq
          peel_bind step as ⟨r, a1, sn1⟩ with hp
          change (Std.bind _ _) = _ at step
          peel_bind step as ⟨a2, ou1, ok2, sn2⟩ with hm
          peel_bind step as i2
          ok_inj step; subst step
          have row := @pair_results_row _ _ _ _ _ _ hp
          simp only at row
          rcases r with o | _
          · change (Std.bind _ _) = _ at hm
            peel_bind hm as v with hpush
            ok_inj hm
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
            rcases o with _ | vs
            · ok_inj hpush; subst hpush
              exact hou
            · obtain ⟨x, hx⟩ := row (vs := vs) rfl
              rw [BeamcProofs.Ssa.push_ok _ _ _ hpush]
              intro e he
              rcases List.mem_append.mp he with he | he
              · exact hou e he
              · simp only [List.mem_singleton] at he
                subst he
                exact ⟨i.val, (ts, ss), x, by rw [List.getElem?_eq_getElem hlt, ← eq], rfl, hx⟩
          · ok_inj hm
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
            exact hou
        · simp at step
      · simp at step
    · rintro ⟨a, ou, sn, k1, i⟩ y hou step
      unfold certcheck_mach.path_check.paired_results_loop.body at step
      dsimp only at step
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · rw [ite_eq_iff] at step
        rcases step with ⟨-, step⟩ | ⟨-, step⟩
        · peel_bind step as ⟨ts, ss⟩
          peel_bind step as ⟨r, a1, sn1⟩
          change (Std.bind _ _) = _ at step
          peel_bind step as ⟨a2, ou1, ok2, sn2⟩
          peel_bind step as i2
          simp at step
        · ok_inj step; subst step; exact hou
      · ok_inj step; subst step; exact hou
  change (ite _ _ _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · ok_inj h
    simp only [Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact inv
  · ok_inj h; simp at h

/-- **A consumed pair names its barrier's step and the walk's own**, and has the barrier's operation. -/
theorem pair_barrier_pairs {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps ps1 : certcheck_mach.path_check.P} {key} {w w1 : Std.U64} {r : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.pair_barrier ar f px ps key w = ok (some r, ar1, ps1, w1)) :
    ∃ bar, ps.bars.val[ps.next_bar.val]? = some bar ∧
      px.pairs.val[ps.next_pair.val]? = some (bar.step, ps.step) ∧ bar.op = key.1 := by
  unfold certcheck_mach.path_check.pair_barrier at h
  have bad : ∀ {a a' : BeamcCore.Opt.ssa_sym.sym.Arena} {q q' : certcheck_mach.path_check.P} {d d' : Std.U64},
      ok (none, a, q, d) ≠ ok (some r, a', q', d') := fun e => by have e' := Result.ok_injective e; simp at e'
  by_cases c1 : ps.next_pair >= alloc.vec.Vec.len px.pairs
  · exact absurd (iteP_t c1 h) bad
  replace h := iteP_f c1 h
  by_cases c2 : ps.next_bar >= alloc.vec.Vec.len ps.bars
  · exact absurd (iteP_t c2 h) bad
  replace h := iteP_f c2 h
  obtain ⟨⟨ts, ss⟩, hp, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨bar, h2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases c3 : (ts != bar.step)
  case true => exact absurd (iteB_t c3 h) bad
  replace h := iteB_f c3 h
  cases c4 : (ss != ps.step)
  case true => exact absurd (iteB_t c4 h) bad
  replace h := iteB_f c4 h
  rcases key with ⟨i2, v, v1⟩
  cases c5 : (bar.op != i2)
  case true => exact absurd (iteB_t c5 h) bad
  obtain ⟨l1, e1⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hp
  obtain ⟨l2, e2⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ h2
  have t1 : ts = bar.step := by simpa using c3
  have t2 : ss = ps.step := by simpa using c4
  refine ⟨bar, by rw [List.getElem?_eq_getElem l2, ← e2], ?_, by simpa using c5⟩
  rw [List.getElem?_eq_getElem l1, ← e1, t1, t2]

/-- **A consumed pair also matches the barrier's immediate list.** -/
theorem pair_barrier_imm {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps ps1 : certcheck_mach.path_check.P} {key} {w w1 : Std.U64} {r : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.pair_barrier ar f px ps key w = ok (some r, ar1, ps1, w1)) :
    ∃ bar, ps.bars.val[ps.next_bar.val]? = some bar ∧
      px.pairs.val[ps.next_pair.val]? = some (bar.step, ps.step) ∧ bar.op = key.1 ∧ bar.imm.val = key.2.1.val := by
  unfold certcheck_mach.path_check.pair_barrier at h
  have bad : ∀ {a a' : BeamcCore.Opt.ssa_sym.sym.Arena} {q q' : certcheck_mach.path_check.P} {d d' : Std.U64},
      ok (none, a, q, d) ≠ ok (some r, a', q', d') := fun e => by have e' := Result.ok_injective e; simp at e'
  by_cases c1 : ps.next_pair >= alloc.vec.Vec.len px.pairs
  · exact absurd (iteP_t c1 h) bad
  replace h := iteP_f c1 h
  by_cases c2 : ps.next_bar >= alloc.vec.Vec.len ps.bars
  · exact absurd (iteP_t c2 h) bad
  replace h := iteP_f c2 h
  obtain ⟨⟨ts, ss⟩, hp, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨bar, h2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases c3 : (ts != bar.step)
  case true => exact absurd (iteB_t c3 h) bad
  replace h := iteB_f c3 h
  cases c4 : (ss != ps.step)
  case true => exact absurd (iteB_t c4 h) bad
  replace h := iteB_f c4 h
  rcases key with ⟨i2, v, v1⟩
  cases c5 : (bar.op != i2)
  case true => exact absurd (iteB_t c5 h) bad
  replace h := iteB_f c5 h
  obtain ⟨b6, hb6, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases c6 : b6
  case true => exact absurd (iteB_t c6 h) bad
  obtain ⟨l1, e1⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hp
  obtain ⟨l2, e2⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ h2
  have t1 : ts = bar.step := by simpa using c3
  have t2 : ss = ps.step := by simpa using c4
  have hi : bar.imm.val = v.val := by
    simp only [alloc.vec.partial_eq.PartialEqVec.ne] at hb6
    split at hb6
    · rename_i lengths
      rw [c6] at hb6
      apply List.ext_getElem lengths
      intro i left right
      have member : (bar.imm.val[i], v.val[i]) ∈ bar.imm.val.zip v.val := by
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp [List.length_zip]; omega, by simp⟩
      have hfalse : ∀ {α : Type} {p : α → Result Bool} {items : List α},
          List.anyM p items = ok false → ∀ x ∈ items, p x = ok false := by
        intro α p items
        induction items with
        | nil => intro _ _ m; cases m
        | cons head rest ih =>
          intro run x m
          simp only [List.anyM] at run
          obtain ⟨fst, hfst, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
          cases fst
          · simp only [Bool.false_eq_true, ↓reduceIte] at run
            rcases List.mem_cons.mp m with rfl | mr
            · exact hfst
            · exact ih run x mr
          · simp only [↓reduceIte] at run; cases Result.ok_injective run
      have entry := hfalse hb6 _ member
      generalize bar.imm.val[i] = x at entry
      generalize v.val[i] = y at entry
      simp_all [liftFun2]
      exact UScalar.eq_of_val_eq entry
    · rw [c6] at hb6; cases Result.ok_injective hb6
  refine ⟨bar, by rw [List.getElem?_eq_getElem l2, ← e2], ?_, by simpa using c5, hi⟩
  rw [List.getElem?_eq_getElem l1, ← e1, t1, t2]

/-- No row's code is a tail apply's. -/
theorem key_ne_tail : certcheck_mach.path_check.B_CALL_DIRECT ≠ certcheck_mach.path_check.B_TAIL_APPLY ∧
    certcheck_mach.path_check.B_CALL_BIF ≠ certcheck_mach.path_check.B_TAIL_APPLY ∧
    certcheck_mach.path_check.B_CALL_APPLY ≠ certcheck_mach.path_check.B_TAIL_APPLY ∧
    certcheck_mach.path_check.B_SEND ≠ certcheck_mach.path_check.B_TAIL_APPLY ∧
    certcheck_mach.path_check.B_CALL_FUN ≠ certcheck_mach.path_check.B_TAIL_APPLY ∧
    certcheck_mach.path_check.B_MAKE_FUN ≠ certcheck_mach.path_check.B_TAIL_APPLY ∧
    certcheck_mach.path_check.B_PRIM ≠ certcheck_mach.path_check.B_TAIL_APPLY ∧
    certcheck_mach.path_check.B_ADD ≠ certcheck_mach.path_check.B_TAIL_APPLY ∧
    certcheck_mach.path_check.B_SUB ≠ certcheck_mach.path_check.B_TAIL_APPLY ∧
    certcheck_mach.path_check.B_MUL ≠ certcheck_mach.path_check.B_TAIL_APPLY := by
  unfold certcheck_mach.path_check.B_CALL_DIRECT certcheck_mach.path_check.B_CALL_BIF
    certcheck_mach.path_check.B_CALL_APPLY certcheck_mach.path_check.B_SEND certcheck_mach.path_check.B_CALL_FUN
    certcheck_mach.path_check.B_MAKE_FUN certcheck_mach.path_check.B_PRIM certcheck_mach.path_check.B_ADD
    certcheck_mach.path_check.B_SUB certcheck_mach.path_check.B_MUL certcheck_mach.path_check.B_TAIL_APPLY
  decide

/-- No row's code is a tail fun call's. -/
theorem key_ne_tailFun : certcheck_mach.path_check.B_CALL_DIRECT ≠ certcheck_mach.path_check.B_TAIL_FUN ∧
    certcheck_mach.path_check.B_CALL_BIF ≠ certcheck_mach.path_check.B_TAIL_FUN ∧
    certcheck_mach.path_check.B_CALL_APPLY ≠ certcheck_mach.path_check.B_TAIL_FUN ∧
    certcheck_mach.path_check.B_SEND ≠ certcheck_mach.path_check.B_TAIL_FUN ∧
    certcheck_mach.path_check.B_CALL_FUN ≠ certcheck_mach.path_check.B_TAIL_FUN ∧
    certcheck_mach.path_check.B_MAKE_FUN ≠ certcheck_mach.path_check.B_TAIL_FUN ∧
    certcheck_mach.path_check.B_PRIM ≠ certcheck_mach.path_check.B_TAIL_FUN ∧
    certcheck_mach.path_check.B_ADD ≠ certcheck_mach.path_check.B_TAIL_FUN ∧
    certcheck_mach.path_check.B_SUB ≠ certcheck_mach.path_check.B_TAIL_FUN ∧
    certcheck_mach.path_check.B_MUL ≠ certcheck_mach.path_check.B_TAIL_FUN := by
  unfold certcheck_mach.path_check.B_CALL_DIRECT certcheck_mach.path_check.B_CALL_BIF
    certcheck_mach.path_check.B_CALL_APPLY certcheck_mach.path_check.B_SEND certcheck_mach.path_check.B_CALL_FUN
    certcheck_mach.path_check.B_MAKE_FUN certcheck_mach.path_check.B_PRIM certcheck_mach.path_check.B_ADD
    certcheck_mach.path_check.B_SUB certcheck_mach.path_check.B_MUL certcheck_mach.path_check.B_TAIL_FUN
  decide

set_option maxHeartbeats 1000000 in
/-- **No row has a tail fun call's key**: only the terminator `TailCallFun` pairs its barrier. -/
theorem barrier_key_ne_tailFun {ins : BeamcCore.Opt.ssa.SsaInstr}
    {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (h : certcheck_mach.path_check.barrier_key ins = ok (some key)) :
    key.1 ≠ certcheck_mach.path_check.B_TAIL_FUN := by
  unfold certcheck_mach.path_check.barrier_key at h
  cases ins
  case Prim ds op args o =>
    dsimp only at h
    have hc : key.1 = certcheck_mach.path_check.B_BS_START ∨
        key.1 = certcheck_mach.path_check.B_BS_MATCH ∨
        key.1 = certcheck_mach.path_check.B_PRIM := by
      have step_b2 : ∀ {b2 : Bool}
          {h2 : (if b2 = true then _ else _) = ok (some key)}, True := fun _ => trivial
      obtain ⟨bs, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      have tail_code : ∀ {t : Result (Option (Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId))},
          t = (do
            let b ← certcheck_mach.path_check.prim_defs_ok (alloc.vec.Vec.deref ds) op (alloc.vec.Vec.deref args)
              (core.option.Option.is_some o)
            if b = true then do
              let o1 ← certcheck_mach.path_check.prim_query_key op
              match o1 with
              | none => ok none
              | some imm => do
                let v ← alloc.vec.CloneVec.clone BeamcCore.Opt.ssa.ValId.Insts.CoreCloneClone args
                ok (some (certcheck_mach.path_check.B_PRIM, imm, v))
            else ok none) →
          t = ok (some key) → key.1 = certcheck_mach.path_check.B_PRIM := by
        intro t ht hok; rw [ht] at hok
        obtain ⟨b, -, hok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hok
        split at hok
        swap; · exact absurd (Result.ok_injective hok) (by simp)
        obtain ⟨o1, -, hok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hok
        cases o1 with
        | none => exact absurd (Result.ok_injective hok) (by simp)
        | some imm =>
          obtain ⟨v, -, hok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hok
          have e := Option.some.inj (Result.ok_injective hok); subst e; rfl
      split at h
      · split at h
        · split at h
          · split at h
            · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
              have e := Option.some.inj (Result.ok_injective h); subst e; exact .inl rfl
            · obtain ⟨b2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
              split at h
              · split at h
                · repeat (obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h)
                  have e := Option.some.inj (Result.ok_injective h); subst e; exact .inr (.inl rfl)
                · exact .inr (.inr (tail_code rfl h))
              · exact .inr (.inr (tail_code rfl h))
          · obtain ⟨b2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
            split at h <;> exact .inr (.inr (tail_code rfl h))
        · obtain ⟨b2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          split at h <;> exact .inr (.inr (tail_code rfl h))
      · obtain ⟨b2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        split at h
        · split at h
          · split at h
            · split at h
              · repeat (obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h)
                have e := Option.some.inj (Result.ok_injective h); subst e; exact .inr (.inl rfl)
              · exact .inr (.inr (tail_code rfl h))
            · exact .inr (.inr (tail_code rfl h))
          · exact .inr (.inr (tail_code rfl h))
        · exact .inr (.inr (tail_code rfl h))
    rcases hc with hc | hc | hc
    · rw [hc]; unfold certcheck_mach.path_check.B_BS_START certcheck_mach.path_check.B_TAIL_FUN; decide
    · rw [hc]; unfold certcheck_mach.path_check.B_BS_MATCH certcheck_mach.path_check.B_TAIL_FUN; decide
    · rw [hc]; exact key_ne_tailFun.2.2.2.2.2.2.1
  all_goals try exact absurd (Result.ok_injective h) (by simp)
  all_goals
    iterate 6 (try (rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h))
    have e := Option.some.inj (Result.ok_injective h)
    subst e
    first
      | exact key_ne_tailFun.1
      | exact key_ne_tailFun.2.1
      | exact key_ne_tailFun.2.2.1
      | exact key_ne_tailFun.2.2.2.1
      | exact key_ne_tailFun.2.2.2.2.1
      | exact key_ne_tailFun.2.2.2.2.2.1
      | exact key_ne_tailFun.2.2.2.2.2.2.2.1
      | exact key_ne_tailFun.2.2.2.2.2.2.2.2.1
      | exact key_ne_tailFun.2.2.2.2.2.2.2.2.2

set_option maxHeartbeats 1000000 in
/-- **No row has a tail apply's key**: only the terminator `TailCallApply` pairs its barrier. -/
theorem barrier_key_ne_tail {ins : BeamcCore.Opt.ssa.SsaInstr}
    {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (h : certcheck_mach.path_check.barrier_key ins = ok (some key)) :
    key.1 ≠ certcheck_mach.path_check.B_TAIL_APPLY := by
  unfold certcheck_mach.path_check.barrier_key at h
  cases ins
  case Prim ds op args o =>
    dsimp only at h
    have hc : key.1 = certcheck_mach.path_check.B_BS_START ∨
        key.1 = certcheck_mach.path_check.B_BS_MATCH ∨
        key.1 = certcheck_mach.path_check.B_PRIM := by
      obtain ⟨bs, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      have tail_code : ∀ {t : Result (Option (Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId))},
          t = (do
            let b ← certcheck_mach.path_check.prim_defs_ok (alloc.vec.Vec.deref ds) op (alloc.vec.Vec.deref args)
              (core.option.Option.is_some o)
            if b = true then do
              let o1 ← certcheck_mach.path_check.prim_query_key op
              match o1 with
              | none => ok none
              | some imm => do
                let v ← alloc.vec.CloneVec.clone BeamcCore.Opt.ssa.ValId.Insts.CoreCloneClone args
                ok (some (certcheck_mach.path_check.B_PRIM, imm, v))
            else ok none) →
          t = ok (some key) → key.1 = certcheck_mach.path_check.B_PRIM := by
        intro t ht hok; rw [ht] at hok
        obtain ⟨b, -, hok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hok
        split at hok
        swap; · exact absurd (Result.ok_injective hok) (by simp)
        obtain ⟨o1, -, hok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hok
        cases o1 with
        | none => exact absurd (Result.ok_injective hok) (by simp)
        | some imm =>
          obtain ⟨v, -, hok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hok
          have e := Option.some.inj (Result.ok_injective hok); subst e; rfl
      split at h
      · split at h
        · split at h
          · split at h
            · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
              have e := Option.some.inj (Result.ok_injective h); subst e; exact .inl rfl
            · obtain ⟨b2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
              split at h
              · split at h
                · repeat (obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h)
                  have e := Option.some.inj (Result.ok_injective h); subst e; exact .inr (.inl rfl)
                · exact .inr (.inr (tail_code rfl h))
              · exact .inr (.inr (tail_code rfl h))
          · obtain ⟨b2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
            split at h <;> exact .inr (.inr (tail_code rfl h))
        · obtain ⟨b2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          split at h <;> exact .inr (.inr (tail_code rfl h))
      · obtain ⟨b2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        split at h
        · split at h
          · split at h
            · split at h
              · repeat (obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h)
                have e := Option.some.inj (Result.ok_injective h); subst e; exact .inr (.inl rfl)
              · exact .inr (.inr (tail_code rfl h))
            · exact .inr (.inr (tail_code rfl h))
          · exact .inr (.inr (tail_code rfl h))
        · exact .inr (.inr (tail_code rfl h))
    rcases hc with hc | hc | hc
    · rw [hc]; unfold certcheck_mach.path_check.B_BS_START certcheck_mach.path_check.B_TAIL_APPLY; decide
    · rw [hc]; unfold certcheck_mach.path_check.B_BS_MATCH certcheck_mach.path_check.B_TAIL_APPLY; decide
    · rw [hc]; exact key_ne_tail.2.2.2.2.2.2.1
  all_goals try exact absurd (Result.ok_injective h) (by simp)
  all_goals
    iterate 6 (try (rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h))
    have e := Option.some.inj (Result.ok_injective h)
    subst e
    first
      | exact key_ne_tail.1
      | exact key_ne_tail.2.1
      | exact key_ne_tail.2.2.1
      | exact key_ne_tail.2.2.2.1
      | exact key_ne_tail.2.2.2.2.1
      | exact key_ne_tail.2.2.2.2.2.1
      | exact key_ne_tail.2.2.2.2.2.2.2.1
      | exact key_ne_tail.2.2.2.2.2.2.2.2.1
      | exact key_ne_tail.2.2.2.2.2.2.2.2.2

/-- **The pairs consumed so far name the barriers consumed so far**, in order; none is a tail apply's (after which the
walk ends). -/
def Paired (px : BeamcCore.Opt.certfmt.PathExt) (p : certcheck_mach.path_check.P) : Prop :=
  p.next_bar.val = p.next_pair.val ∧ ∀ i < p.next_pair.val, ∃ q b,
    px.pairs.val[i]? = some q ∧ p.bars.val[i]? = some b ∧ q.1 = b.step ∧
      b.op ≠ certcheck_mach.path_check.B_TAIL_APPLY ∧ b.op ≠ certcheck_mach.path_check.B_TAIL_FUN

theorem Paired.keep {px : BeamcCore.Opt.certfmt.PathExt} {p q : certcheck_mach.path_check.P} (h : Paired px p)
    (hb : q.bars = p.bars) (h1 : q.next_pair = p.next_pair) (h2 : q.next_bar = p.next_bar) : Paired px q := by
  unfold Paired at h ⊢
  rw [hb, h1, h2]
  exact h

/-! ## The walk's counter -/

section walk
variable {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
  {pc : BeamcCore.Opt.opt_verify.cut.PathCert}

/-- A `Next` row keeps `Paired`. -/
theorem row_paired {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps ps' : certcheck_mach.path_check.P} {b k : Std.Usize}
    {w w' : Std.U64}
    (h : certcheck_mach.path_check.src_row ar f px ps b k false w = ok (.Next, ar', ps', w')) (hp : Paired px ps) :
    Paired px ps' := by
  obtain ⟨hh, ⟨c1, c2⟩ | ⟨c1, c2⟩⟩ := src_row_pair h
  · exact hp.keep (congrArg (·.1.1.1) hh) c1 c2
  obtain ⟨blk, ins, uses, argsv, ara, -, -, -, -, -, -, hbr⟩ :=
    BeamcProofs.SsaSym.Ext.src_row_barrier_or_bifApply h (fun e => by rw [e] at c1; omega)
  have eb : ps'.bars = ps.bars := congrArg (·.1.1.1) hh
  have e0 := hp.1
  rcases hbr with ⟨-, s3, arb, -, -, hbn⟩ |
    ⟨dst, m, fn, bargs, exc, b2, -, -, -, -, hcall⟩
  · obtain ⟨key, psp, arp, rr, w1p, hkey, hpb⟩ :
        ∃ key psp arp rr w1p,
          certcheck_mach.path_check.barrier_key ins = ok (some key) ∧
          certcheck_mach.path_check.pair_barrier arb f px ps key w = ok (some rr, arp, psp, w1p) := by
      rcases hbn with ⟨-, key, psp, arp, rr, w1p, -, -, hkey, hpb, -⟩ |
        ⟨-, key, psp, arp, rr, w1p, -, hkey, hpb, -⟩ <;>
        exact ⟨key, psp, arp, rr, w1p, hkey, hpb⟩
    obtain ⟨bar, hb, hq, hop⟩ := pair_barrier_pairs hpb
    refine ⟨by omega, fun i hi => ?_⟩
    rw [eb]
    by_cases hin : i = ps.next_pair.val
    · subst hin
      exact ⟨_, bar, hq, by rw [← e0]; exact hb, rfl,
        by rw [hop]; exact barrier_key_ne_tail hkey, by rw [hop]; exact barrier_key_ne_tailFun hkey⟩
    · exact hp.2 i (by omega)
  · obtain ⟨ts, ss, bar, hq, hb, hts, -, hop, -⟩ :=
      BeamcProofs.SsaSym.Ext.call_bif_apply_row_next_meta hcall
    refine ⟨by omega, fun i hi => ?_⟩
    rw [eb]
    by_cases hin : i = ps.next_pair.val
    · subst hin
      refine ⟨(ts, ss), bar, hq, by rw [← e0]; exact hb, hts, ?_, ?_⟩ <;>
        (rw [hop]; simp [certcheck_mach.path_check.B_CALL_APPLY, certcheck_mach.path_check.B_TAIL_APPLY,
          certcheck_mach.path_check.B_TAIL_FUN])
    · exact hp.2 i (by omega)

/-- **A row that leaves its block along an edge** keeps the counter, and `Paired`: a fallible row's edge consumes no
pair, a raised call's its own. -/
theorem taken_count {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps ps' : certcheck_mach.path_check.P} {b k : Std.Usize}
    {w w' : Std.U64} {t : Std.U32} {a : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.src_row ar f px ps b k true w = ok (.Left t a, ar', ps', w')) :
    ps'.step.val = ps.step.val ∧ (Paired px ps → Paired px ps') := by
  obtain ⟨blk, ins, uses, argsv, ara, -, -, -, -, -, -, -, s3, arb, -, -, tk, -⟩ := src_row_taken h
  rcases tk with tk | tk | tk
  · obtain ⟨-, vi, i1, d, ps2, -, hnd, -, -, -, _, -, rfl⟩ := tk
    obtain ⟨n', rfl⟩ := next_dec_shape hnd
    exact ⟨rfl, fun hp => hp.keep rfl rfl rfl⟩
  · obtain ⟨-, -, key, r, ar3, ps1, w1, ps2, hkey, hpb, -, -, -, hex, ⟨⟨env, rd, rfl⟩, -⟩⟩ := tk
    have c1 : ps1.next_pair.val = ps.next_pair.val + 1 := pair_barrier_next hpb
    obtain ⟨c2, hh⟩ := pair_barrier_next_bar hpb
    obtain ⟨n, rfl⟩ := exc_decide_shape hex
    refine ⟨congrArg (·.2.val) hh, fun hp => ?_⟩
    obtain ⟨bar, hb, hq, hop⟩ := pair_barrier_pairs hpb
    have eb : ps1.bars = ps.bars := congrArg (·.1.1.1) hh
    have e0 := hp.1
    refine ⟨show ps1.next_bar.val = ps1.next_pair.val by omega, fun i hi => ?_⟩
    have hi' : i < ps1.next_pair.val := hi
    show ∃ q b, px.pairs.val[i]? = some q ∧ ps1.bars.val[i]? = some b ∧ q.1 = b.step ∧
      b.op ≠ certcheck_mach.path_check.B_TAIL_APPLY ∧ b.op ≠ certcheck_mach.path_check.B_TAIL_FUN
    rw [eb]
    by_cases hin : i = ps.next_pair.val
    · subst hin
      exact ⟨_, bar, hq, by rw [← e0]; exact hb, rfl,
        by rw [hop]; exact barrier_key_ne_tail hkey, by rw [hop]; exact barrier_key_ne_tailFun hkey⟩
    · exact hp.2 i (by omega)
  · obtain ⟨-, -, key, r, ar3, ps1, w1, hkey, hpb, -, hbo⟩ := tk
    have c1 : ps1.next_pair.val = ps.next_pair.val + 1 := pair_barrier_next hpb
    obtain ⟨c2, hh⟩ := pair_barrier_next_bar hpb
    have hkept : ps'.next_pair = ps1.next_pair ∧ ps'.next_bar = ps1.next_bar ∧
        ps'.bars = ps1.bars ∧ ps'.step = ps1.step := by
      have hclr : ∀ (p0 p1 : certcheck_mach.path_check.P) (d0 : Std.Usize),
          certcheck_mach.path_check.clear_defs_loop p0 s3.defs.deref d0 = ok p1 →
          p1.next_pair = p0.next_pair ∧ p1.next_bar = p0.next_bar ∧
            p1.bars = p0.bars ∧ p1.step = p0.step := by
        intro p0 p1 d0 hl
        unfold certcheck_mach.path_check.clear_defs_loop at hl
        refine loop_success _
          (fun x : certcheck_mach.path_check.P × Std.Usize =>
            x.1.next_pair = p0.next_pair ∧ x.1.next_bar = p0.next_bar ∧
              x.1.bars = p0.bars ∧ x.1.step = p0.step)
          (fun y : certcheck_mach.path_check.P =>
            y.next_pair = p0.next_pair ∧ y.next_bar = p0.next_bar ∧
              y.bars = p0.bars ∧ y.step = p0.step)
          ?_ ?_ (p0, d0) p1 ⟨rfl, rfl, rfl, rfl⟩ hl
        · rintro ⟨p, d⟩ x' inv step
          unfold certcheck_mach.path_check.clear_defs_loop.body at step
          dsimp only at step inv
          split at step
          · obtain ⟨⟨vi, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨u, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨⟨_, back⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨⟨v, v1⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨d1, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            cases ControlFlow.cont.inj (Result.ok_injective step)
            exact inv
          · cases Result.ok_injective step
        · rintro ⟨p, d⟩ y inv step
          unfold certcheck_mach.path_check.clear_defs_loop.body at step
          dsimp only at step inv
          split at step
          · obtain ⟨⟨vi, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨u, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨⟨_, back⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨⟨v, v1⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨d1, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            cases Result.ok_injective step
          · cases ControlFlow.done.inj (Result.ok_injective step)
            exact inv
      rcases hbo with ⟨-, hbo⟩ | ⟨-, hbo⟩
      swap
      · unfold certcheck_mach.path_check.bs_start_bo_row at hbo
        dsimp only at hbo
        by_cases hlen : (r.deref.len != 1#usize) = true
        · rw [if_pos hlen] at hbo; exact absurd (Result.ok_injective hbo) (by simp)
        · rw [if_neg hlen] at hbo
          obtain ⟨i1, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
          obtain ⟨i2, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
          obtain ⟨⟨atom_true, ar1⟩, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
          obtain ⟨i3, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
          obtain ⟨i4, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
          obtain ⟨⟨failed, ar2⟩, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
          change (if ar2.overflow = true then _ else _) = _ at hbo
          split at hbo
          · exact absurd (Result.ok_injective hbo) (by simp)
          · obtain ⟨⟨o, ps2⟩, hnd, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
            obtain ⟨n1, hp2⟩ := next_dec_shape hnd
            have e2 : ps2.next_pair = ps1.next_pair ∧ ps2.next_bar = ps1.next_bar ∧
                ps2.bars = ps1.bars ∧ ps2.step = ps1.step := by
              rw [hp2]; exact ⟨rfl, rfl, rfl, rfl⟩
            cases o with
            | none => exact absurd (Result.ok_injective hbo) (by simp)
            | some x =>
              obtain ⟨b, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
              split at hbo
              · obtain ⟨⟨j, ar4, w2⟩, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
                change (if ar4.overflow = true then _ else _) = _ at hbo
                split at hbo
                · exact absurd (Result.ok_injective hbo) (by simp)
                · split at hbo
                  · simp only [↓reduceIte] at hbo
                    obtain ⟨ps3, hcl, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
                    have heq := Result.ok_injective hbo; simp only [Prod.mk.injEq] at heq
                    rw [← heq.2.2.1]
                    unfold certcheck_mach.path_check.clear_defs at hcl
                    have h3 := hclr ps2 ps3 0#usize hcl
                    exact ⟨h3.1.trans e2.1, h3.2.1.trans e2.2.1, h3.2.2.1.trans e2.2.2.1, h3.2.2.2.trans e2.2.2.2⟩
                  · exact absurd (Result.ok_injective hbo) (by simp)
              · exact absurd (Result.ok_injective hbo) (by simp)
      unfold certcheck_mach.path_check.prim_bo_row at hbo
      obtain ⟨i2, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
      split at hbo
      · exact absurd (Result.ok_injective hbo) (by simp)
      · obtain ⟨⟨zero, ar1⟩, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
        obtain ⟨i3, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
        obtain ⟨i4, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
        obtain ⟨⟨raised, ar2⟩, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
        change (if ar2.overflow = true then _ else _) = _ at hbo
        split at hbo
        · exact absurd (Result.ok_injective hbo) (by simp)
        · obtain ⟨⟨o, ps2⟩, hnd, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
          obtain ⟨n1, hp2⟩ := next_dec_shape hnd
          have e2 : ps2.next_pair = ps1.next_pair ∧ ps2.next_bar = ps1.next_bar ∧
              ps2.bars = ps1.bars ∧ ps2.step = ps1.step := by
            rw [hp2]; exact ⟨rfl, rfl, rfl, rfl⟩
          cases o with
          | none => exact absurd (Result.ok_injective hbo) (by simp)
          | some x =>
            obtain ⟨bb, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
            split at hbo
            · obtain ⟨⟨j, ar4, w2⟩, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
              change (if ar4.overflow = true then _ else _) = _ at hbo
              split at hbo
              · exact absurd (Result.ok_injective hbo) (by simp)
              · split at hbo
                · simp only [↓reduceIte] at hbo
                  obtain ⟨s, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
                  obtain ⟨b1, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
                  split at hbo
                  · obtain ⟨ps3, hcl, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
                    obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj (Result.ok_injective hbo)
                    unfold certcheck_mach.path_check.clear_defs at hcl
                    obtain ⟨h1, h2, h3, h4⟩ := hclr ps2 ps' 0#usize hcl
                    exact ⟨h1.trans e2.1, h2.trans e2.2.1, h3.trans e2.2.2.1, h4.trans e2.2.2.2⟩
                  · exact absurd (Result.ok_injective hbo) (by simp)
                · exact absurd (Result.ok_injective hbo) (by simp)
            · exact absurd (Result.ok_injective hbo) (by simp)
    refine ⟨by rw [hkept.2.2.2]; exact congrArg (·.2.val) hh, fun hp => ?_⟩
    obtain ⟨bar, hb, hq, hop⟩ := pair_barrier_pairs hpb
    have eb : ps'.bars = ps.bars := hkept.2.2.1.trans (congrArg (·.1.1.1) hh)
    have e0 := hp.1
    refine ⟨by rw [hkept.2.1, hkept.1]; omega, fun i hi => ?_⟩
    rw [hkept.1] at hi
    rw [eb]
    by_cases hin : i = ps.next_pair.val
    · subst hin
      exact ⟨_, bar, hq, by rw [← e0]; exact hb, rfl,
        by rw [hop]; exact barrier_key_ne_tail hkey, by rw [hop]; exact barrier_key_ne_tailFun hkey⟩
    · exact hp.2 i (by omega)

/-- **Along a block's rows** (none of them failed): the counter goes with the row index, a row that did not leave is
not the taken failure row, the one that left is, and the pairs consumed stay named. -/
theorem rows_count {b : Std.Usize} {fr : Std.U32} {n : Std.Usize} {x y : BState}
    (ch : Relation.ReflTransGen (ContStep (blkBody f px b fr n)) x y) (hx : x.2.2.2.2 = none) :
    (∀ e, y.2.2.2.2 ≠ some (.Bad e)) →
      y.2.1.step.val + x.2.2.2.1.val = x.2.1.step.val + y.2.2.2.1.val ∧
      (y.2.2.2.2 = none → ∀ j, x.2.2.2.1.val ≤ j → j < y.2.2.2.1.val →
        ¬ (fr ≠ ssa_sym.sym.NONE ∧ fr.val = j)) ∧
      (y.2.2.2.2 ≠ none → fr ≠ ssa_sym.sym.NONE ∧ fr.val + 1 = y.2.2.2.1.val) ∧
      (Paired px x.2.1 → Paired px y.2.1) := by
  induction ch with
  | refl => exact fun _ => ⟨rfl, fun _ j h1 h2 => by omega, fun h => absurd hx h, id⟩
  | @tail u v _ hs ih =>
    intro nb
    obtain ⟨ar, ps, w, k, left⟩ := u
    obtain ⟨-, hl, takes, r, ar1, ps1, w1, left1, st1, k1, htk, hrow, hleft, hst, hk1, rfl⟩ := blk_cont hs
    subst hl
    obtain ⟨i1, i2, -, i4⟩ := ih (by intro e; simp)
    simp only at i1 i2 i4 nb ⊢
    have kv := add1 hk1
    have sv := succ32 hst
    cases r with
    | Next =>
      cases takes with
      | true => exact absurd hrow src_row_taken_ne_next
      | false =>
        simp only [certcheck_mach.path_check.row_left, Result.ok.injEq] at hleft
        subst hleft
        have ks : ps1.step.val = ps.step.val := congrArg (·.2.val) (src_row_pair hrow).1
        refine ⟨by omega, fun _ j h1 h2 hj => ?_, fun h => absurd rfl h, fun hp => ?_⟩
        · by_cases hjk : j = k.val
          · have := htk.mpr ⟨hj.1, by rw [hj.2, hjk]⟩
            cases this
          · exact i2 trivial j h1 (by omega) hj
        · have hp1 := row_paired hrow (i4 hp)
          exact hp1.keep rfl rfl rfl
    | Left t a =>
      cases takes with
      | false => exact absurd hrow src_row_not_left
      | true =>
        simp only [certcheck_mach.path_check.row_left, Result.ok.injEq] at hleft
        subst hleft
        obtain ⟨ks, kp⟩ := taken_count hrow
        obtain ⟨h1, h2⟩ := htk.mp rfl
        refine ⟨by omega, fun h => by simp at h, fun _ => ⟨h1, by omega⟩, fun hp => ?_⟩
        exact (kp (i4 hp)).keep rfl rfl rfl
    | Bad e =>
      simp only [certcheck_mach.path_check.row_left, Result.ok.injEq] at hleft
      subst hleft
      exact absurd rfl (nb e)

/-- At a block's end with no row left, the path takes no failure row there. -/
theorem no_failure_row {sb : BeamcCore.Opt.ssa.SsaBlock} {arm fr : Std.U32}
    (hfr : opt_verify.cut.failure_row sb arm = ok fr)
    (h : ∀ j, j < sb.instrs.val.length → ¬ (fr ≠ ssa_sym.sym.NONE ∧ fr.val = j)) :
    fr = ssa_sym.sym.NONE := by
  by_contra hne
  rcases failure_row_lt hfr with h1 | h1
  · exact hne h1
  · exact h _ h1 ⟨hne, rfl⟩

/-- **One block of the walk that goes on** adds its steps to the count. -/
theorem cnt_step {x x1 : WSt} (hs : ContStep (walkBody f px pc) x x1) (nb : ∀ e, x1.2.2.2.1 ≠ .Bad e)
    (hg : x1.2.2.2.2.2 = true) (c : Cnt f pc x.2.2.2.2.1.val x.2.1.step.val) (hp : Paired px x.2.1) :
    Cnt f pc x1.2.2.2.2.1.val x1.2.1.step.val ∧ Paired px x1.2.1 := by
  obtain ⟨ar, ps, w, out, bi, going⟩ := x
  obtain ⟨-, -, o, more, ar1, ps1, w1, bi1, hblk, hbi1, rfl⟩ := walk_cont hs
  simp only at hg nb c hp ⊢
  subst hg
  obtain ⟨bu, ps2, ⟨hbi, arm, sb, fr, nfail, arR, psR, wR, left, k1, hbu, harm, hsb, hfr, -, chR, stop, tl⟩,
    after⟩ := src_block_spec hblk nb
  -- the parameters keep the counter and the pairs
  have e1 : ps1.step.val = ps2.step.val ∧ (Paired px ps2 → Paired px ps1) := by
    rcases after with ⟨t, a, -, ⟨-, -, -, hbp⟩ | ⟨h, -⟩⟩ | ⟨-, h, -⟩
    · have hh := BeamcProofs.SsaSym.Ext.bind_params_held hbp
      exact ⟨congrArg (·.2.val) hh, fun h =>
        h.keep (congrArg (·.1.1.1) hh) (bind_params_pair hbp) (bind_params_bar hbp)⟩
    · cases h
    · cases h
  have nbR : ∀ e, left ≠ some (.Bad e) := by
    intro e he
    rcases tl with ⟨hl, -⟩ | ⟨hl, -⟩
    · rw [he] at hl; exact nb e (Option.some.inj hl).symm
    · rw [he] at hl; cases hl
  obtain ⟨r1, r2, r3, r4⟩ := rows_count chR rfl nbR
  simp only at r1 r2 r3 r4
  have z0 : (0#usize : Std.Usize).val = 0 := by first | rfl | simp
  have cN : Cnt f pc (bi.val + 1) (ps.step.val + width sb fr) :=
    .next c (List.getElem?_eq_getElem hbi) (by rw [← hbu]; exact hsb) harm hfr
  have e2 : ps2.step.val = ps.step.val + width sb fr ∧ Paired px ps2 := by
    rcases tl with ⟨hl, -, rfl, -⟩ | ⟨hl, -, ps3, st3, ⟨i2, -, ht⟩, hst, rfl⟩
    · obtain ⟨h1, h2⟩ := r3 (by rw [hl]; simp)
      have wv : width sb fr = fr.val + 1 := if_neg h1
      exact ⟨by omega, r4 hp⟩
    · have hk : k1.val = sb.instrs.val.length := by
        have a1 : k1.val ≤ sb.instrs.val.length := rows_k_le chR (Nat.zero_le _)
        have a2 : sb.instrs.val.length ≤ k1.val := by
          rcases stop with h | h
          · exact h
          · exact absurd hl h
        omega
      have hN := no_failure_row hfr (fun j hj => r2 hl j (by omega) (by omega))
      have wv : width sb fr = sb.instrs.val.length + 1 := if_pos hN
      have sv := succ32 hst
      rcases src_term_pair ht hsb nb with kp | ⟨-, -, -, ⟨ts, rfl⟩, -⟩
      · have ks : ps3.step.val = psR.step.val := congrArg (·.2.2.2.val) kp
        refine ⟨by simp only; omega, ?_⟩
        exact (r4 hp).keep (congrArg (·.2.2.1.1.1) kp) (congrArg (·.1) kp) (congrArg (·.2.1) kp)
      · exfalso
        rcases after with ⟨t, a, h, -⟩ | ⟨-, h, -⟩
        · cases h
        · cases h
  rw [add1 hbi1, e1.1, e2.1]
  exact ⟨cN, e1.2 e2.2⟩

/-- **The walk's counter is the count** at every block it comes to. -/
theorem walk_count {x y xe : WSt} (ch : Relation.ReflTransGen (ContStep (walkBody f px pc)) x y)
    (nb : ∀ e, xe.2.2.2.1 ≠ .Bad e) (c : Cnt f pc x.2.2.2.2.1.val x.2.1.step.val) (hp : Paired px x.2.1) :
    Relation.ReflTransGen (ContStep (walkBody f px pc)) y xe → y.2.2.2.2.2 = true →
      Cnt f pc y.2.2.2.2.1.val y.2.1.step.val ∧ Paired px y.2.1 := by
  induction ch with
  | refl => exact fun _ _ => ⟨c, hp⟩
  | @tail u v _ hs ih =>
    intro rest hg
    have gu : u.2.2.2.2.2 = true := by
      obtain ⟨ar, ps, w, out, bi, going⟩ := u
      exact (walk_cont hs).1
    obtain ⟨c1, p1⟩ := ih (.head hs rest) gu
    exact cnt_step hs (step_nb hs rest nb) hg c1 p1

/-- **The walk's last block, left along an edge**, keeps the pairs consumed named. -/
theorem edge_paired {x x1 : WSt} (hs : ContStep (walkBody f px pc) x x1) (nb : ∀ e, x1.2.2.2.1 ≠ .Bad e)
    {t : Std.U32} {a : alloc.vec.Vec Std.U32} (ho : x1.2.2.2.1 = .Edge t a) (hp : Paired px x.2.1) :
    Paired px x1.2.1 := by
  obtain ⟨ar, ps, w, out, bi, going⟩ := x
  obtain ⟨-, -, o, more, ar1, ps1, w1, bi1, hblk, -, rfl⟩ := walk_cont hs
  simp only at ho nb hp ⊢
  obtain ⟨bu, ps2, ⟨hbi, arm, sb, fr, nfail, arR, psR, wR, left, k1, hbu, harm, hsb, hfr, -, chR, stop, tl⟩,
    after⟩ := src_block_spec hblk nb
  have e1 : Paired px ps2 → Paired px ps1 := by
    rcases after with ⟨_, _, -, ⟨-, -, -, hbp⟩ | ⟨-, -, e⟩⟩ | ⟨h, -⟩
    · have hh := BeamcProofs.SsaSym.Ext.bind_params_held hbp
      exact fun h => h.keep (congrArg (·.1.1.1) hh) (bind_params_pair hbp) (bind_params_bar hbp)
    · rw [e]; exact id
    · rw [ho] at h
      rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  have nbR : ∀ e, left ≠ some (.Bad e) := by
    intro e he
    rcases tl with ⟨hl, -⟩ | ⟨hl, -⟩
    · rw [he] at hl; exact nb e (Option.some.inj hl).symm
    · rw [he] at hl; cases hl
  obtain ⟨-, -, -, r4⟩ := rows_count chR rfl nbR
  simp only at r4
  refine e1 ?_
  rcases tl with ⟨hl, -, rfl, -⟩ | ⟨hl, -, ps3, st3, ⟨i2, -, ht⟩, hst, rfl⟩
  · exact r4 hp
  · rcases src_term_pair ht hsb nb with kp | ⟨-, -, -, ⟨ts, h⟩, -⟩
    · exact (r4 hp).keep (congrArg (·.2.2.1.1.1) kp) (congrArg (·.1) kp) (congrArg (·.2.1) kp)
    · rw [ho] at h
      cases h

/-- **At a block's terminator the walk's counter names no row**, and the pairs consumed name their barriers. -/
theorem rowAt_term_none {x0 x' xe : WSt} (h1 : Relation.ReflTransGen (ContStep (walkBody f px pc)) x0 x')
    (rest : Relation.ReflTransGen (ContStep (walkBody f px pc)) x' xe) (nb : ∀ e, xe.2.2.2.1 ≠ .Bad e)
    (c0 : Cnt f pc x0.2.2.2.2.1.val x0.2.1.step.val) (p0 : Paired px x0.2.1)
    {b : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock} {bu : Std.Usize} {fr : Std.U32} {z : BState}
    (h2 : RowAt f px pc x' b sb bu fr z) (hk : z.2.2.2.1.val = sb.instrs.val.length)
    (fit : z.2.1.step.val + 1 < 4294967296) :
    Paired px z.2.1 ∧ ∀ o, certcheck_mach.path_check.src_row_at f pc z.2.1.step = ok o → o = none := by
  obtain ⟨c, p⟩ := walk_count h1 nb c0 p0 rest h2.going
  obtain ⟨arm, harm, hfr⟩ := h2.harm
  obtain ⟨r1, r2, -, r4⟩ := rows_count h2.rows rfl (by intro e; rw [h2.left]; simp)
  simp only at r1 r2 r4
  have z0 : (0#usize : Std.Usize).val = 0 := by first | rfl | simp
  have hN := no_failure_row hfr (fun j hj => r2 h2.left j (by omega) (by omega))
  subst hN
  obtain ⟨i, hi, hb⟩ := Option.map_eq_some_iff.mp h2.blk
  exact ⟨r4 p, fun o h => src_row_at_term c hi (by rw [hb]; exact h2.hsb) harm hfr (by omega) fit h⟩

end walk

/-! ## Where the walk starts, and the target's bars -/

/-- The src walk starts at step `0` with no pair consumed. -/
theorem srcStart_zero {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) :
    psS0.step.val = 0 ∧ psS0.next_pair.val = 0 ∧ psS0.next_bar.val = 0 := by
  obtain ⟨hpc, hpx, hsg, w1, ar3, st, stM, env, rd, lits, ar4, br, bf, tr, sp, ar4s, st2s, ps0, ar5, st3, ps, cur, tend, mem, ar6, st4,
    heap, st5, heap0, st0, st6, room, al, -, -, -, -, -, -, -, hasp, hloop, -, -, -, -, -, -, rfl⟩ := hs
  obtain ⟨-, -, -, ⟨ws, hps0⟩⟩ := apply_src_projs_fields hasp
  obtain ⟨n, stp, e, -, hw⟩ := path_loop1_walk hloop
  have a := WalkRun.srcStep hw
  have b := (WalkRun.keep hw).2.2.1
  have c := WalkRun.nextBar hw
  refine ⟨?_, ?_, ?_⟩
  · show ps.step.val = 0
    rw [a, hps0]; rfl
  · show ps.next_pair.val = 0
    rw [b, hps0]; rfl
  · show ps.next_bar.val = 0
    rw [c, hps0]; rfl

/-- The src walk's record has the barriers the target walk has passed, in order. -/
theorem bars_before (R : BeamcProofs.SsaSym.W.Reads) {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) :
    ∀ j < psT.bars.val.length, psS0.bars.val[j]? = psT.bars.val[j]? := by
  obtain ⟨_, _, arE, stE, curE, stp, e, psE, run, hlog, -, -, -⟩ := tgt_rest R ht hy hs
  obtain ⟨C, hC⟩ := bars_grow R run
  simp only at hC
  intro j hj
  rw [show psS0.bars = psE.bars from congrArg (·.1) hlog, hC, List.getElem?_append_left hj]

end BeamcProofs.CertCheck.CutWalk
